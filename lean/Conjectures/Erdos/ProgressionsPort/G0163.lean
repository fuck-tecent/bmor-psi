import Conjectures.Erdos.ProgressionsPort.G0161
import Conjectures.Erdos.ProgressionsPort.G0162

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.ForecastNativeJointTestBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*}

theorem forecastInactiveFixedOutput_congr_selected
    (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x x' : G → IntegerScalarCubeBox Empty S.value)
    (y y' : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U basis S))
    (hy : ∀ a (b : B ⟨(selected a).1, Sum.inr (selected a).2⟩)
      (v : Fin ((selected a).1.val + 1)) (o : Option Empty),
      y ⟨⟨(selected a).1, Sum.inr (selected a).2⟩, b, v⟩ o =
        y' ⟨⟨(selected a).1, Sum.inr (selected a).2⟩, b, v⟩ o) :
    forecastInactiveFixedOutput B U basis S selected c x y =
      forecastInactiveFixedOutput B U basis S selected c x' y' := by
  funext a row
  have hmoderate := (hsmall a).trans (Nat.pow_le_pow_right S.positive
    ((layerDegree_le_tailDegree (selected a).1).trans (Nat.le_succ _)))
  unfold forecastInactiveFixedOutput
  rw [allocatedPhysicalGridJet_blocks B U basis hR hσ S (selected a).1 (selected a).2
    hmoderate (c a) (hc a) x y,
    allocatedPhysicalGridJet_blocks B U basis hR hσ S (selected a).1 (selected a).2
      hmoderate (c a) (hc a) x' y']
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply congrArg (fun f => integerBooleanBlockJet f (row : Finset Empty))
  funext v o
  exact congrArg Subtype.val (hy a b v o)

theorem forecastInactiveFixedOutput_congr_restrict
    (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (P : LayerSamplerAxis I n → Prop)
    (hselected : ∀ a, P ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (x x' : G → IntegerScalarCubeBox Empty S.value)
    (y y' : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U basis S))
    (hy : principalAxisRestrict P y = principalAxisRestrict P y') :
    forecastInactiveFixedOutput B U basis S selected c x y =
      forecastInactiveFixedOutput B U basis S selected c x' y' := by
  apply forecastInactiveFixedOutput_congr_selected B U basis S hR hσ
    selected hsmall c hc x x' y y'
  intro a b v o
  exact congrFun (congrFun hy ⟨⟨_, hselected a⟩, b, v⟩) o

theorem forecastInactiveFixedOutput_congr_short_restrict
    (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x x' : G → IntegerScalarCubeBox Empty S.value)
    (y y' : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U basis S))
    (hy : principalAxisRestrict (allocatedShortAxis U basis S.value) y =
      principalAxisRestrict (allocatedShortAxis U basis S.value) y') :
    forecastInactiveFixedOutput B U basis S selected c x y =
      forecastInactiveFixedOutput B U basis S selected c x' y' :=
  forecastInactiveFixedOutput_congr_restrict B U basis S hR hσ selected hsmall c hc
    (allocatedShortAxis U basis S.value) hsmall x x' y y' hy

theorem forecastInactiveFixedOutput_join_short_restrict
    (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U basis S))
    (v : PrincipalAxisTuples (α := Empty) (fun a => ¬allocatedShortAxis U basis S.value a)
      (allocatedPrincipalSides B U basis S)) :
    forecastInactiveFixedOutput B U basis S selected c x y =
      forecastInactiveFixedOutput B U basis S selected c x
        (principalAxisJoin (allocatedShortAxis U basis S.value)
          (principalAxisRestrict (allocatedShortAxis U basis S.value) y) v) := by
  apply forecastInactiveFixedOutput_congr_short_restrict B U basis S hR hσ
    selected hsmall c hc x x
  rw [principalAxisRestrict_join_left]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {A : Type*}

noncomputable def forecastInactiveShortGrid
    (selected : A → Σ j : Fin m, Fin (n j))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (u : PrincipalAxisTuples (α := Empty) (allocatedShortAxis U basis S.value)
      (allocatedPrincipalSides B U basis S)) :
    A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ :=
  forecastInactiveFixedOutput B U basis S selected c
    (fun _ => integerScalarCubeBoxZero Empty S.value S.positive)
    (principalAxisJoin (allocatedShortAxis U basis S.value) u
      (fun j => integerScalarCubeBoxZero Empty
        (allocatedPrincipalSides B U basis S ⟨j.1.val, j.2⟩)
        (allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩)))

theorem forecastInactiveFixedOutput_eq_shortGrid
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U basis S)) :
    forecastInactiveFixedOutput B U basis S selected c x y =
      forecastInactiveShortGrid B U basis S selected c
        (principalAxisRestrict (allocatedShortAxis U basis S.value) y) := by
  unfold forecastInactiveShortGrid
  apply forecastInactiveFixedOutput_congr_short_restrict B U basis S hR hσ
    selected hsmall c hc
  exact (principalAxisRestrict_join_left (allocatedShortAxis U basis S.value) _ _).symm

theorem forecastInactiveFixedOutput_eq_shortGrid_comp
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x : G → IntegerScalarCubeBox Empty S.value) :
    forecastInactiveFixedOutput B U basis S selected c x =
      forecastInactiveShortGrid B U basis S selected c ∘
        principalAxisRestrict (allocatedShortAxis U basis S.value) := by
  funext y
  exact forecastInactiveFixedOutput_eq_shortGrid B U basis S hR hσ selected hsmall c hc x y

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S))

theorem forecastInactiveSampleGrid_integer_eval (a : A)
    (row : ((Finset.univ : Finset (Finset Empty)) : Type)) :
    forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) x y a row =
    MvPolynomial.eval (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (∑ d, MvPolynomial.monomial d.val ((sample (selected a).1).2 (selected a).2 d)) := by
  change (integerJetMatrix
    (fun d : BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) => MvPolynomial.monomial d.val (1 : ℤ))
    (integerAffineCube (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y))
    (fun t : ((Finset.univ : Finset (Finset Empty)) : Type) => t.val) *ᵥ
    allocatedOriginalSampleInactiveCoefficients B selected sample a) row = _
  rw [integerJetMatrix_apply_coefficients]
  simp only [MvPolynomial.C_mul_monomial, mul_one,
    allocatedOriginalSampleInactiveCoefficients]
  rw [Subsingleton.elim (row.val : Finset Empty) ∅]
  have hv : integerAffineCube
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) (∅ : Finset Empty) =
      allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y := by
    funext v
    simp [integerAffineCube]
  simp only [booleanCoefficient, Finset.powerset_empty, Finset.sum_singleton,
    Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul, hv]

theorem forecastInactiveSampleGrid_real_eval (a : A)
    (row : ((Finset.univ : Finset (Finset Empty)) : Type)) :
    (forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) x y a row : ℝ) =
    MvPolynomial.eval (fun v =>
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y v : ℝ))
      (monomialArrayPolynomial Subtype.val
        (fun d => ((sample (selected a).1).2 (selected a).2 d : ℝ))) := by
  rw [forecastInactiveSampleGrid_integer_eval B U basis S selected sample x y a row]
  simp only [monomialArrayPolynomial, map_sum, MvPolynomial.eval_monomial,
    Finsupp.prod, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow]

theorem forecastInactiveSampleGrid_eq_physicalMixedValue :
    forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) x y =
      fun a _ =>
        (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x y (selected a).1).2
          (selected a).2 := by
  funext a row
  rw [forecastInactiveSampleGrid_integer_eval B U basis S selected sample x y a row,
    allocatedOriginalSamplePhysicalMixedValue_integer]

theorem forecastInactiveSampleShortGrid_eq_physicalMixedValue
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j) (allocatedLayerIntegerPMFs B U basis hR hσ S j)
      (sample j)) :
    forecastInactiveShortGrid B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample)
      (principalAxisRestrict (allocatedShortAxis U basis S.value) y) =
      fun a _ =>
        (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x y (selected a).1).2
          (selected a).2 := by
  rw [← forecastInactiveFixedOutput_eq_shortGrid B U basis S hR hσ selected hsmall
    (allocatedOriginalSampleInactiveCoefficients B selected sample)
    (allocatedOriginalSampleInactiveCoefficients_supported B selected U basis hR hσ S sample hs) x y]
  exact forecastInactiveSampleGrid_eq_physicalMixedValue B U basis S selected sample x y

theorem forecastInactiveSampleShortGrid_real_eval
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j) (allocatedLayerIntegerPMFs B U basis hR hσ S j)
      (sample j))
    (a : A) (row : ((Finset.univ : Finset (Finset Empty)) : Type)) :
    (forecastInactiveShortGrid B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample)
      (principalAxisRestrict (allocatedShortAxis U basis S.value) y) a row : ℝ) =
    MvPolynomial.eval (fun v =>
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y v : ℝ))
      (monomialArrayPolynomial Subtype.val
        (fun d => ((sample (selected a).1).2 (selected a).2 d : ℝ))) := by
  rw [← forecastInactiveFixedOutput_eq_shortGrid B U basis S hR hσ selected hsmall
    (allocatedOriginalSampleInactiveCoefficients B selected sample)
    (allocatedOriginalSampleInactiveCoefficients_supported B selected U basis hR hσ S sample hs) x y]
  exact forecastInactiveSampleGrid_real_eval B U basis S selected sample x y a row

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module
open scoped Classical NNReal
variable {m : ℕ} {X : Type*} [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (Lsize : ℕ)
local notation "short" => allocatedShortAxis (I := I) U b Lsize
local notation "Grid" => AllocatedShortIntegerAxis U b Lsize →
  ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ

def forecastShortGridSheet (grid : Grid) :
    ∀ j, {i : Fin (n j) // short ⟨j, .inr i⟩} → ℤ :=
  fun j i => grid ⟨⟨j, i.val⟩, i.property⟩ ⟨∅, Finset.mem_univ _⟩

noncomputable def forecastShortGridNormalized (R : Fin m → ℝ) (grid : Grid) :
    {a : LayerSamplerAxis I n // short a} → ℝ := fun a =>
  let i := (allocatedShortIntegerAxisEquiv (I := I) U b Lsize).symm a
  (grid i ⟨∅, Finset.mem_univ _⟩ : ℝ) / basisAxisScale (b i.val.1) i.val.2 / R i.val.1

omit [∀ j, Fintype (I j)] in
theorem forecastShortGridSheet_of_mixed
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) :
    forecastShortGridSheet (I := I) U b Lsize (fun a _ => (w a.val.1).2 a.val.2) =
      fun j i => (w j).2 i.val := rfl

omit [∀ j, Fintype (I j)] in
theorem forecastShortGridNormalized_of_mixed (R : Fin m → ℝ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) :
    forecastShortGridNormalized U b Lsize R (fun a _ => (w a.val.1).2 a.val.2) =
      fun a => allocatedFullMixedSiteValue (R := R) U b w a.val := by
  funext a
  rcases a with ⟨⟨j, i⟩, ha⟩
  cases i with
  | inl i => exact False.elim ha
  | inr i => rfl

variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (R : Fin m → ℝ)
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))

namespace NormalizedPolynomialTwist
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)

noncomputable def forecastShortGridTest (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (center : X → ℝ) (τ : ℝ) (grid : Grid) (out : Out → ZMod q) : Domain → ℂ :=
  W.forecastResidueTest U b hb o bW R short q hm hperiod hcover
    (forecastShortGridSheet U b Lsize grid)
    (forecastShortGridNormalized U b Lsize R grid) center τ out

theorem forecastShortGridTest_bounds (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (center : X → ℝ) (τ : ℝ) (grid : Grid) (out : Out → ZMod q) :
    (∀ y, ‖W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out y‖ ≤ 1) ∧
      LipschitzWith (Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R))
        (W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out) :=
  W.forecastResidueTest_bounds U b hb o bW R short q hm hperiod hcover _ _ center τ out

theorem forecastShortGridTest_eq_eval (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (hR : ∀ j, R j ≠ 0) (base u : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ : ℝ} (hτ : τ ≠ 0)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, E j → ℤ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j a, coefficients (poly j) a ∈ U j)
    (hchart : let _ : NeZero W.cover := ⟨W.cover_pos.ne'⟩
      ∀ j, BooleanCubeKernel.physicalSingleSiteValue U W.cover poly hmem (fun x => (u x : ℝ)) j () =
        normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) W.cover
          (orthonormalMixedChart (o j) (w j), integerResidueMap (E j) W.cover (deck j))) :
    W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover
      (fun x => (base x : ℝ) / N x) τ (fun a _ => (w a.val.1).2 a.val.2)
      (fun a => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (w j).2 (deck j)) a : ZMod q))
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)),
        fun a : Output => allocatedFullMixedSiteValue (R := R) U b w a.1.val) =
      W.eval N poly u := by
  unfold forecastShortGridTest
  rw [forecastShortGridSheet_of_mixed, forecastShortGridNormalized_of_mixed]
  exact W.forecastResidueTest_eq_eval U b hb o bW R short q hm hperiod hcover
    hR base u N hN hτ w deck poly hmem hchart

end NormalizedPolynomialTwist

section OriginalSample
variable {G : Type*} [Fintype G]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
  (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (v : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U b S))

include hR hσ hs in
theorem forecastShortGridSheet_originalSample :
    forecastShortGridSheet (I := I) U b S.value
      (forecastInactiveShortGrid B U b S (allocatedShortIntegerSelection U b S.value)
        (allocatedOriginalSampleInactiveCoefficients B (allocatedShortIntegerSelection U b S.value) sample)
        (principalAxisRestrict (allocatedShortAxis U b S.value) v)) =
      fun j i => (allocatedOriginalSamplePhysicalMixedValue B U b S sample x v j).2 i.val := by
  rw [forecastInactiveSampleShortGrid_eq_physicalMixedValue B U b S
    (allocatedShortIntegerSelection U b S.value) sample x v hR hσ
    (allocatedShortIntegerSelection_small U b S.value) hs]
  rfl

include hR hσ hs in
theorem forecastShortGridNormalized_originalSample :
    forecastShortGridNormalized U b S.value R
      (forecastInactiveShortGrid B U b S (allocatedShortIntegerSelection U b S.value)
        (allocatedOriginalSampleInactiveCoefficients B (allocatedShortIntegerSelection U b S.value) sample)
        (principalAxisRestrict (allocatedShortAxis U b S.value) v)) =
      fun a => allocatedFullMixedSiteValue (R := R) U b
        (allocatedOriginalSamplePhysicalMixedValue B U b S sample x v) a.val := by
  rw [forecastInactiveSampleShortGrid_eq_physicalMixedValue B U b S
    (allocatedShortIntegerSelection U b S.value) sample x v hR hσ
    (allocatedShortIntegerSelection_small U b S.value) hs]
  exact forecastShortGridNormalized_of_mixed U b S.value R
    (allocatedOriginalSamplePhysicalMixedValue B U b S sample x v)

namespace NormalizedPolynomialTwist
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)

include hR hσ hs in

theorem forecastShortGridTest_originalSample_eq_eval
    (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (base u : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ : ℝ} (hτ : τ ≠ 0) (deck : ∀ j, E j → ℤ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j a, coefficients (poly j) a ∈ U j)
    (hchart : let _ : NeZero W.cover := ⟨W.cover_pos.ne'⟩
      ∀ j, BooleanCubeKernel.physicalSingleSiteValue U W.cover poly hmem (fun x => (u x : ℝ)) j () =
        normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) W.cover
          (orthonormalMixedChart (o j) (allocatedOriginalSamplePhysicalMixedValue B U b S sample x v j),
            integerResidueMap (E j) W.cover (deck j))) :
    W.forecastShortGridTest U b S.value hb o bW R q hm hperiod hcover
      (fun z => (base z : ℝ) / N z) τ
      (forecastInactiveShortGrid B U b S (allocatedShortIntegerSelection U b S.value)
        (allocatedOriginalSampleInactiveCoefficients B (allocatedShortIntegerSelection U b S.value) sample)
        (principalAxisRestrict (allocatedShortAxis U b S.value) v))
      (fun a => (forecastCongruenceOutput (R := ℤ) (allocatedShortAxis (I := I) U b S.value) u
        (fun j => Sum.elim (allocatedOriginalSamplePhysicalMixedValue B U b S sample x v j).2
          (deck j)) a : ZMod q))
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)),
        fun a : (Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}, Unit) =>
          allocatedFullMixedSiteValue (R := R) U b
            (allocatedOriginalSamplePhysicalMixedValue B U b S sample x v) a.1.val) =
      W.eval N poly u := by
  rw [forecastInactiveSampleShortGrid_eq_physicalMixedValue B U b S
    (allocatedShortIntegerSelection U b S.value) sample x v hR hσ
    (allocatedShortIntegerSelection_small U b S.value) hs]
  exact W.forecastShortGridTest_eq_eval U b S.value hb o bW R q hm hperiod hcover
    (fun j => (hR j).ne') base u N hN hτ
    (allocatedOriginalSamplePhysicalMixedValue B U b S sample x v) deck poly hmem hchart

end NormalizedPolynomialTwist
end OriginalSample
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped Classical NNReal

private theorem real_divisor_nsmul_circle (N d : ℕ) (hN : 0 < N) (hd : 0 < d)
    (hdiv : d ∣ N) (a : ℝ) :
    (N / d) • ((a / N : ℝ) : UnitAddCircle) = ((a / d : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  apply congrArg (fun x : ℝ => (x : UnitAddCircle))
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : ((N / d : ℕ) : ℝ) * d = N := by exact_mod_cast Nat.div_mul_cancel hdiv
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hn hd0).mpr
  calc
    ((N / d : ℕ) : ℝ) * a * d = a * (((N / d : ℕ) : ℝ) * d) := by ring
    _ = a * N := by rw [he]

variable {m : ℕ} {X : Type*} [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 720000 in
theorem forecastNativeCoveredChart_commonCover_ambient
    (N d : ℕ) [NeZero N] (hd : 0 < d) (hdiv : d ∣ N)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, E j → ℤ)
    (a : Σ j, J j) :
    coveredJetAmbientTorus U (N / d)
      (fun j (_ : Unit) => normalizedCoveredChart (euclideanSubspace (U j))
        (basis j) (hb j) (bW j) N
          (orthonormalMixedChart (o j) (w j), integerResidueMap (E j) N (deck j)))
      ⟨a.1, (), a.2⟩ =
      (((normalizedLatticePoint (euclideanSubspace (U a.1)) (basis a.1)
        (orthonormalMixedChart (o a.1) (w a.1)) a.2 +
          (latticeDeckInteger (euclideanSubspace (U a.1)) (bW a.1) (basis a.1) (hb a.1)
            (w a.1).2 (deck a.1) a.2 : ℝ)) / d : ℝ) : UnitAddCircle) := by
  change subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1)
    ((N / d) • normalizedCoveredChart (euclideanSubspace (U a.1)) (basis a.1) (hb a.1)
      (bW a.1) N (orthonormalMixedChart (o a.1) (w a.1), integerResidueMap (E a.1) N (deck a.1)))) a.2 = _
  rw [map_nsmul, map_nsmul, Pi.smul_apply,
    forecastNativeCoveredChart_ambient U basis o hb bW N w deck a]
  exact real_divisor_nsmul_circle N d (Nat.pos_of_ne_zero (NeZero.ne N)) hd hdiv _

namespace NormalizedPolynomialTwist

variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}

theorem nativeSingleSiteCoverObservable_mixed_eq_forecastShortGridTest
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (Lsize : ℕ) (R : Fin m → ℝ) (hR : ∀ j, R j ≠ 0)
    (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (base u : X → ℤ) (physicalN : X → ℕ) (hN : ∀ x, 0 < physicalN x)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) [NeZero N] (hWN : W.cover ∣ N)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, E j → ℤ) :
    nativeSingleSiteCoverObservable U W physicalN u N
      (fun j (_ : Unit) => normalizedCoveredChart (euclideanSubspace (U j))
        (basis j) (hb j) (bW j) N
          (orthonormalMixedChart (o j) (w j), integerResidueMap (E j) N (deck j))) =
    W.forecastShortGridTest U basis Lsize hb o bW R q hm hperiod hcover
      (fun x => (base x : ℝ) / physicalN x) τ
      (fun a _ => (w a.val.1).2 a.val.2)
      (fun output => (forecastCongruenceOutput (R := ℤ)
        (allocatedShortAxis (I := I) U basis Lsize) u
          (fun j => Sum.elim (w j).2 (deck j)) output : ZMod q))
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
        fun a => allocatedFullMixedSiteValue (R := R) U basis w a.1.val) := by
  unfold forecastShortGridTest forecastResidueTest
  rw [forecastShortGridSheet_of_mixed, forecastShortGridNormalized_of_mixed,
    forecastNativeSpatialResidue_reduction, forecastNativeAmbientDeckResidue_reduction,
    W.forecastPullback_mixed U basis o R _ hR base u physicalN hN hτ]
  simp only [nativeSingleSiteCoverObservable, frozenTorus]
  congr 2
  apply Prod.ext
  · rfl
  · funext a
    exact forecastNativeCoveredChart_commonCover_ambient U basis hb o bW N W.cover
      W.cover_pos hWN w deck a

theorem nativeSingleSiteCoverObservable_normalized_raw_point
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (Lsize : ℕ) (R : Fin m → ℝ) (hR : ∀ j, R j ≠ 0)
    (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (base u : X → ℤ) (physicalN : X → ℕ) (hN : ∀ x, 0 < physicalN x)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) [NeZero N] (hWN : W.cover ∣ N)
    (v : (Σ j, I j) → ℝ)
    (ks : AllocatedShortIntegerAxis U basis Lsize → ℤ)
    (ka : AllocatedActiveIntegerAxis U basis Lsize → ℤ)
    (deck : ForecastSingleDeckResidues E N) :
    nativeSingleSiteCoverObservable U W physicalN u N
      (mixedCoveredJetChart U o basis hb bW N
        (forecastSingleMixedRawPoint I E n N (fun a => R a.1 * v a)
          (forecastIntegerAxisMerge U basis Lsize ks ka) deck)) =
      W.forecastShortGridTest U basis Lsize hb o bW R q hm hperiod hcover
        (fun x => (base x : ℝ) / physicalN x) τ (fun a _ => ks a)
        (forecastJointNativeResidue (I := I) U basis Lsize
          (fun j e => (((deck j () e).val : ℤ) : ZMod q))
          (Sum.elim (fun x => (u x : ZMod q)) (fun a => (ka a : ZMod q))))
        ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
          forecastActiveCoordinateJoin U basis Lsize v
            (fun a => (ka a : ℝ) / allocatedActiveIntegerGridScale U basis R Lsize a)) := by
  let w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ) :=
    fun j => (fun i => R j * v ⟨j, i⟩,
      fun i => forecastIntegerAxisMerge U basis Lsize ks ka ⟨j, i⟩)
  let deckInt : ∀ j, E j → ℤ := fun j e => ((deck j () e).val : ℤ)
  have hchart : mixedCoveredJetChart U o basis hb bW N
      (forecastSingleMixedRawPoint I E n N (fun a => R a.1 * v a)
        (forecastIntegerAxisMerge U basis Lsize ks ka) deck) =
      fun j (_ : Unit) => normalizedCoveredChart (euclideanSubspace (U j))
        (basis j) (hb j) (bW j) N
          (orthonormalMixedChart (o j) (w j), integerResidueMap (E j) N (deckInt j)) := by
    funext j t
    cases t
    change normalizedCoveredChart _ _ _ _ _ (_, deck j ()) = _
    congr 1
    apply Prod.ext
    · rfl
    · funext e
      change deck j () e = (((deck j () e).val : ℤ) : ZMod N)
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hgrid : (fun a : AllocatedShortIntegerAxis U basis Lsize =>
      fun _ : (Finset.univ : Finset (Finset Empty)) => (w a.val.1).2 a.val.2) =
      (fun a _ => ks a) := by
    funext a t
    exact forecastIntegerAxisMerge_short U basis Lsize ks ka a
  have hcoord : (fun a => allocatedFullMixedSiteValue (R := R) U basis w a.1.val) =
      forecastActiveCoordinateJoin U basis Lsize v
        (fun a => (ka a : ℝ) / allocatedActiveIntegerGridScale U basis R Lsize a) := by
    change forecastNormalizedActiveCoordinates (allocatedShortAxis (I := I) U basis Lsize)
      (allocatedFullMixedSiteValue (R := R) U basis w) = _
    rw [forecastActiveCoordinateJoin_mixed]
    congr 1
    · funext a
      exact mul_div_cancel_left₀ (v a) (hR a.1)
    · funext a
      change ((forecastIntegerAxisMerge U basis Lsize ks ka a.val : ℤ) : ℝ) / _ = _
      rw [forecastIntegerAxisMerge_active]
  rw [hchart, W.nativeSingleSiteCoverObservable_mixed_eq_forecastShortGridTest
    U basis hb o bW Lsize R hR q hm hperiod hcover base u physicalN hN hτ N hWN w deckInt,
    hgrid, hcoord, forecastJointNativeResidue_integer]

end NormalizedPolynomialTwist
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped Classical NNReal

variable {m : ℕ} {X : Type*} [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (Lsize : ℕ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (R : Fin m → ℝ)

local notation "short" => allocatedShortAxis (I := I) U b Lsize
local notation "Grid" => AllocatedShortIntegerAxis U b Lsize →
  ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Cont" => (Σ j : Fin m, I j)
local notation "IntAxis" => AllocatedActiveIntegerAxis U b Lsize

namespace NormalizedPolynomialTwist
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)

theorem forecastShortGridJointTest_bounds
    (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (center : X → ℝ) (τ : ℝ) (grid : Grid) (out : Out → ZMod q) (c : Cont → ℝ) :
    (∀ z, ‖W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out
      (forecastJointCoordinateJoin U b Lsize c z)‖ ≤ 1) ∧
    LipschitzWith (Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R))
      (fun z => W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out
        (forecastJointCoordinateJoin U b Lsize c z)) := by
  have h := W.forecastShortGridTest_bounds U b Lsize hb o bW R q hm hperiod hcover center τ grid out
  refine ⟨fun z => h.1 _, ?_⟩
  have hj : LipschitzWith 1 (forecastJointCoordinateJoin (X := X) U b Lsize c) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have he := (forecastJointCoordinateJoin_isometry (X := X) U b Lsize).dist_eq (c, z) (c, w)
    simpa only [NNReal.coe_one, one_mul, Prod.dist_eq, dist_self,
      max_eq_right (dist_nonneg)] using he.le
  simpa only [mul_one, Function.comp_def] using h.2.comp hj

theorem forecastShortGridJointTest_early_bounds
    (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (center : X → ℝ) (τ : ℝ) (grid : Grid) (out : Out → ZMod q) (c : Cont → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hmP : (m : ℝ) ≤ p) (hnP : ∀ j, (n j : ℝ) ≤ p)
    (hIP : ∀ j, (Fintype.card (I j) : ℝ) ≤ p)
    (hbP : ∀ j i, ‖b j i‖ ≤ Real.exp p) (hR : ∀ j, ‖R j‖ ≤ 1)
    (hLip : (Lip : ℝ) ≤ Real.exp p) (hτ : |τ| ≤ 8) :
    (∀ z, ‖W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out
      (forecastJointCoordinateJoin U b Lsize c z)‖ ≤ 1) ∧
    LipschitzWith (Real.toNNReal (Real.exp (5 * p + 4)))
      (fun z => W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out
        (forecastJointCoordinateJoin U b Lsize c z)) := by
  have h := W.forecastShortGridJointTest_bounds U b Lsize hb o bW R q hm hperiod hcover center τ grid out c
  refine ⟨h.1, h.2.weaken ?_⟩
  have hamb := forecastNativeAmbientLip_le_exp U b o R hp hmP hnP hIP hbP hR
  have ht : ‖τ / 8‖ ≤ (1 : ℝ) := by
    rw [norm_div, Real.norm_eq_abs, show ‖(8 : ℝ)‖ = 8 by norm_num]
    exact (div_le_one (by norm_num)).mpr hτ
  have hmax : max ‖τ / 8‖ (forecastNativeAmbientLip U b o R : ℝ) ≤ Real.exp (4 * (p + 1)) := by
    apply max_le
    · exact ht.trans (Real.one_le_exp_iff.mpr (by positivity))
    · exact hamb
  apply (NNReal.coe_le_coe).mp
  rw [NNReal.coe_mul, NNReal.coe_max, coe_nnnorm,
    Real.coe_toNNReal _ (Real.exp_pos _).le]
  calc
    (Lip : ℝ) * max ‖τ / 8‖ (forecastNativeAmbientLip U b o R : ℝ)
        ≤ Real.exp p * Real.exp (4 * (p + 1)) :=
      mul_le_mul hLip hmax (le_trans (norm_nonneg _) (le_max_left _ _)) (Real.exp_pos _).le
    _ = Real.exp (5 * p + 4) := by rw [← Real.exp_add]; congr 1; ring

theorem forecastShortGridFullJointTest_bounds
    (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (center : X → ℝ) (τ : ℝ) (grid : Grid) (out : Out → ZMod q) :
    (∀ z : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ),
      ‖W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out
        (forecastJointCoordinateJoin U b Lsize z.1 z.2)‖ ≤ 1) ∧
    LipschitzWith (Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R))
      (fun z : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ) =>
        W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out
          (forecastJointCoordinateJoin U b Lsize z.1 z.2)) := by
  have h := W.forecastShortGridTest_bounds U b Lsize hb o bW R q hm hperiod hcover center τ grid out
  refine ⟨fun z => h.1 _, ?_⟩
  simpa only [mul_one, Function.comp_def] using
    h.2.comp (forecastJointCoordinateJoin_lipschitz (X := X) U b Lsize)

theorem forecastShortGridFullJointTest_early_bounds
    (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (center : X → ℝ) (τ : ℝ) (grid : Grid) (out : Out → ZMod q)
    {p : ℝ} (hp : 0 ≤ p) (hmP : (m : ℝ) ≤ p) (hnP : ∀ j, (n j : ℝ) ≤ p)
    (hIP : ∀ j, (Fintype.card (I j) : ℝ) ≤ p)
    (hbP : ∀ j i, ‖b j i‖ ≤ Real.exp p) (hR : ∀ j, ‖R j‖ ≤ 1)
    (hLip : (Lip : ℝ) ≤ Real.exp p) (hτ : |τ| ≤ 8) :
    (∀ z : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ), ‖W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out
      (forecastJointCoordinateJoin U b Lsize z.1 z.2)‖ ≤ 1) ∧
    LipschitzWith (Real.toNNReal (Real.exp (5 * p + 4)))
      (fun z : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ) => W.forecastShortGridTest U b Lsize hb o bW R q hm hperiod hcover center τ grid out
        (forecastJointCoordinateJoin U b Lsize z.1 z.2)) := by
  have h := W.forecastShortGridFullJointTest_bounds U b Lsize hb o bW R q hm hperiod hcover center τ grid out
  refine ⟨h.1, h.2.weaken ?_⟩
  have hamb := forecastNativeAmbientLip_le_exp U b o R hp hmP hnP hIP hbP hR
  have ht : ‖τ / 8‖ ≤ (1 : ℝ) := by
    rw [norm_div, Real.norm_eq_abs, show ‖(8 : ℝ)‖ = 8 by norm_num]
    exact (div_le_one (by norm_num)).mpr hτ
  have hmax : max ‖τ / 8‖ (forecastNativeAmbientLip U b o R : ℝ) ≤ Real.exp (4 * (p + 1)) := by
    apply max_le
    · exact ht.trans (Real.one_le_exp_iff.mpr (by positivity))
    · exact hamb
  apply (NNReal.coe_le_coe).mp
  rw [NNReal.coe_mul, NNReal.coe_max, coe_nnnorm,
    Real.coe_toNNReal _ (Real.exp_pos _).le]
  calc
    (Lip : ℝ) * max ‖τ / 8‖ (forecastNativeAmbientLip U b o R : ℝ)
        ≤ Real.exp p * Real.exp (4 * (p + 1)) :=
      mul_le_mul hLip hmax (le_trans (norm_nonneg _) (le_max_left _ _)) (Real.exp_pos _).le
    _ = Real.exp (5 * p + 4) := by rw [← Real.exp_add]; congr 1; ring

theorem native_joint_modulus {N : ℕ} (hm : W.modulus ∣ N) (hc : W.cover ∣ N)
    {p : ℝ} (hmodulus : (W.modulus : ℝ) ≤ Real.exp p)
    (hcover : (W.cover : ℝ) ≤ Real.exp p) :
    0 < Nat.lcm W.modulus W.cover ∧
      W.modulus ∣ Nat.lcm W.modulus W.cover ∧
      W.cover ∣ Nat.lcm W.modulus W.cover ∧
      Nat.lcm W.modulus W.cover ∣ N ∧
      (Nat.lcm W.modulus W.cover : ℝ) ≤ Real.exp (2 * p) := by
  refine ⟨Nat.lcm_pos W.modulus_pos W.cover_pos, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _,
    Nat.lcm_dvd hm hc, ?_⟩
  calc
    (Nat.lcm W.modulus W.cover : ℝ) ≤ (W.modulus * W.cover : ℕ) := by
      exact_mod_cast Nat.lcm_le_mul W.modulus_pos W.cover_pos
    _ = (W.modulus : ℝ) * W.cover := Nat.cast_mul _ _
    _ ≤ Real.exp p * Real.exp p := mul_le_mul hmodulus hcover (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring

end NormalizedPolynomialTwist
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedForecastShortRawDependence
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)

omit [∀ j, Fintype (I j)] in

theorem allocatedCongruenceForecastRankConstant_dimension
    (hm : 0 < m) (D : ℕ)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D) :
    ((Fintype.card (Sigma (AllocatedCongruenceRankOutput X E inactive)) + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m (modularForecastRankConstant m D : ℝ) := by
  apply modularForecastRankConstant_dimension
  rw [Fintype.card_sigma]
  exact (allocatedCongruenceRankOutput_sum_card_le hm inactive).trans hD

theorem allocatedCongruence_rational_order_bounds
    (hm : 0 < m) (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma (AllocatedCongruenceRankOutput X E inactive)) + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m C)
    (R : ℕ) (hbad : (∏ p : P, p.val ^ allocatedCongruenceBadDepth
      inactive noise r projection spatial kernel block P A C p.val) ≤ R)
    (base : X → ℤ) (v : LayerSamplerVariables G I n B → ℤ)
    (origin : ∀ p : P, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (T : ℕ) (hT : 0 < T) :
    letI : DecidableEq P := Classical.decEq _
    letI : NeZero (∏ p : P, p.val ^ A p.val) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
    let law := crtPrimePowerPolynomialLaw
      (V := LayerSamplerLongVariables inactive G B) (fun p : P => p.val) (fun p : P => A p.val)
    let Y := crtPrimePowerIntegerPolynomialOutput (fun p : P => p.val)
      (fun p : P => A p.val) (fun p : P => e p.val)
      (primePower_crt_coprime (fun p : P => p.val) (fun p : P => A p.val)
        (fun p => hp p.val p.property) Subtype.val_injective)
      (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) v) origin
    let cap := ((R * ∏ p : P, p.val ^ e p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m C * modularRankChargeFactor m)
    let S := Finset.univ.filter
      (fun χ : AddChar (Sigma (AllocatedCongruenceRankOutput X E inactive) →
        ZMod (∏ p : P, p.val ^ A p.val)) ℂ => orderOf χ ≤ T)
    (∀ z, rationalOutputDensity law Y (∏ p : P, p.val ^ A p.val) z ≤ 1 + cap) ∧
    S.card ≤ T ^ (Fintype.card (Sigma (AllocatedCongruenceRankOutput X E inactive)) + 1) ∧
    (∑ χ ∈ S, ‖finiteImageCharacteristic law
      (fun x j => (Y x j : ZMod (∏ p : P, p.val ^ A p.val))) χ‖) ≤
        (T : ℝ) ^ (Fintype.card (Sigma (AllocatedCongruenceRankOutput X E inactive)) + 1) ∧
    ∀ z, ‖(rationalOutputDensity law Y (∏ p : P, p.val ^ A p.val) z : ℂ) -
      ∑ χ ∈ S, finiteImageCharacteristic law
        (fun x j => (Y x j : ZMod (∏ p : P, p.val ^ A p.val))) χ * star (χ z)‖ ≤ cap / T := by
  let : DecidableEq P := Classical.decEq _
  let : NeZero (∏ p : P, p.val ^ A p.val) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
  have hcap : 0 ≤ ((R * ∏ p : P, p.val ^ e p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m C * modularRankChargeFactor m) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact rationalOutputDensity_order_bounds _ _ _ hcap hP
    (allocatedCongruence_crt_rational_decay_of_bad_product inactive noise r projection spatial kernel block
      hm P A e hp C hC R hbad base v origin) T hT

theorem allocatedCongruence_rational_inactive_bounds
    (hm : 0 < m) (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma (AllocatedCongruenceRankOutput X E inactive)) + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m C)
    (R : ℕ) (hbad : (∏ p : P, p.val ^ allocatedCongruenceBadDepth
      inactive noise r projection spatial kernel block P A C p.val) ≤ R)
    {U Z : Type*} [Fintype U] (inactiveLaw : FiniteProbabilityWeights U) (gridPoint : U → Z)
    (base : X → ℤ) (v : U → LayerSamplerVariables G I n B → ℤ)
    (origin : U → ∀ p : P, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (gridVolume : ℝ) (hV : 0 ≤ gridVolume) (T : ℕ) (hT : 0 < T)
    (z : Z) (β : Sigma (AllocatedCongruenceRankOutput X E inactive) →
      ZMod (∏ p : P, p.val ^ A p.val)) :
    letI : DecidableEq P := Classical.decEq _
    letI : NeZero (∏ p : P, p.val ^ A p.val) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
    let active := fun _ : U => crtPrimePowerPolynomialLaw
      (V := LayerSamplerLongVariables inactive G B) (fun p : P => p.val) (fun p : P => A p.val)
    let Y := fun u => crtPrimePowerIntegerPolynomialOutput (fun p : P => p.val)
      (fun p : P => A p.val) (fun p : P => e p.val)
      (primePower_crt_coprime (fun p : P => p.val) (fun p : P => A p.val)
        (fun p => hp p.val p.property) Subtype.val_injective)
      (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) (v u))
      (origin u)
    let cap := ((R * ∏ p : P, p.val ^ e p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m C * modularRankChargeFactor m)
    let S := Finset.univ.filter
      (fun χ : AddChar (Sigma (AllocatedCongruenceRankOutput X E inactive) →
        ZMod (∏ p : P, p.val ^ A p.val)) ℂ => orderOf χ ≤ T)
    rationalInactiveForecast inactiveLaw active gridPoint Y
      (∏ p : P, p.val ^ A p.val) gridVolume z β ≤
      gridVolume * inactiveLaw.fiberMean gridPoint z (fun _ => 1) * (1 + cap) ∧
    ‖(rationalInactiveForecast inactiveLaw active gridPoint Y
        (∏ p : P, p.val ^ A p.val) gridVolume z β : ℂ) -
      (gridVolume : ℂ) * inactiveLaw.complexMean (fun u => if gridPoint u = z then
        ∑ χ ∈ S, finiteImageCharacteristic (active u)
          (fun x j => (Y u x j : ZMod (∏ p : P, p.val ^ A p.val))) χ * star (χ β) else 0)‖ ≤
      gridVolume * inactiveLaw.fiberMean gridPoint z (fun _ => 1) * (cap / T) := by
  let : DecidableEq P := Classical.decEq _
  let : NeZero (∏ p : P, p.val ^ A p.val) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
  have hcap : 0 ≤ ((R * ∏ p : P, p.val ^ e p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m C * modularRankChargeFactor m) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdecay (u : U) := allocatedCongruence_crt_rational_decay_of_bad_product
    inactive noise r projection spatial kernel block hm P A e hp C hC R hbad base (v u) (origin u)
  exact ⟨rationalInactiveForecast_cap inactiveLaw _ gridPoint _ _ hV hcap hP hdecay z β,
    rationalInactiveForecast_order_truncation inactiveLaw _ gridPoint _ _
      hV hcap hP hdecay T hT z β⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

local instance forecastModulusNeZero (Pr : Finset ℕ) (A : ℕ → ℕ)
    [∀ p : Pr, NeZero p.val] : NeZero (∏ p : Pr, p.val ^ A p.val) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩

noncomputable def allocatedForecastPolynomial
    (inactive : LayerSamplerAxis I n → Prop)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (o : Sigma (AllocatedCongruenceRankOutput X E inactive)) :
    MvPolynomial (LayerSamplerLongVariables inactive G B ⊕
      (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ :=
  allocatedSeparatedCongruencePolynomial inactive o.1 base noise r (projection o.1) o.2

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)

theorem allocatedForecastPolynomial_crt_decay_of_bad_product
    (hm : 0 < m) (Pr : Finset ℕ) [∀ p : Pr, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ Pr, p.Prime) (C : ℝ) (hC : 0 ≤ C) (Rbad : ℕ)
    (hbad : (∏ p : Pr, p.val ^ allocatedCongruenceBadDepth
      inactive noise r projection spatial kernel block Pr A C p.val) ≤ Rbad)
    (base : X → ℤ)
    (origin : ∀ p : Pr, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X E inactive) →
      ZMod (∏ p : Pr, p.val ^ A p.val)) ℂ) :
    letI : DecidableEq Pr := Classical.decEq _
    ‖finiteImageCharacteristic
      (crtPolynomialInputLaw (fun p : Pr => p.val) (fun p : Pr => A p.val)
        (fun p : Pr => e p.val)
        (primePower_crt_coprime (fun p : Pr => p.val) (fun p : Pr => A p.val)
          (fun p => hp p.val p.property) Subtype.val_injective) origin)
      (fun t j => (integerLongPolynomialOutput
        (allocatedForecastPolynomial inactive base noise r projection) raw
        (∏ p : Pr, p.val ^ A p.val) t j : ZMod (∏ p : Pr, p.val ^ A p.val))) χ‖ ≤
      ((Rbad * ∏ p : Pr, p.val ^ e p.val : ℕ) : ℝ) ^
        (modularRankDecayExponent m C * modularRankChargeFactor m) *
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent m C) := by
  let : DecidableEq Pr := Classical.decEq _
  have heq := crtPolynomialInputLaw_integerLong_characteristic_of_output
    (fun p : Pr => p.val) (fun p : Pr => A p.val) (fun p : Pr => e p.val)
    (primePower_crt_coprime (fun p : Pr => p.val) (fun p : Pr => A p.val)
      (fun p => hp p.val p.property) Subtype.val_injective) origin
    (allocatedForecastPolynomial inactive base noise r projection) raw
    (crtPrimePowerIntegerPolynomialOutput (fun p : Pr => p.val) (fun p : Pr => A p.val)
      (fun p : Pr => e p.val)
      (primePower_crt_coprime (fun p : Pr => p.val) (fun p : Pr => A p.val)
        (fun p => hp p.val p.property) Subtype.val_injective)
      (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j)
        (samplerFrozenRaw (layerSamplerDegree I n) raw)) origin)
    (fun x j => by
      simpa only [crtPrimePowerIntegerPolynomialOutput, prescribedCRTPolynomialInput,
        allocatedForecastPolynomial] using
        (allocatedSeparatedCongruencePolynomial_eval inactive j.1 base noise r (projection j.1)
          j.2 _ raw).symm) χ
  rw [heq]
  exact allocatedCongruence_crt_rational_decay_of_bad_product
    inactive noise r projection spatial kernel block hm Pr A e hp C hC Rbad hbad base
    (samplerFrozenRaw (layerSamplerDegree I n) raw) origin χ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)

noncomputable def allocatedCongruenceDeepBadDepth
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (C : ℝ)
    (stride : ℕ) (p : ℕ) : ℕ :=
  largestTestedBadDepth A
    (prescribedDeepBad (fun p => 2 * stride.factorization p)
      (allocatedCongruenceRankBad inactive noise r projection spatial kernel block P C)) p
    (allocatedCongruenceIntegerSelectedCoefficients inactive noise r projection spatial kernel block)

theorem allocatedCongruence_bad_product_le_of_deep
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (C : ℝ)
    (hp : ∀ p ∈ P, p.Prime) {stride : ℕ} (hstride : 0 < stride) {R : ℕ}
    (hdeep : (∏ p : P, p.val ^ allocatedCongruenceDeepBadDepth
      inactive noise r projection spatial kernel block P A C stride p.val) ≤ R) :
    (∏ p : P, p.val ^ allocatedCongruenceBadDepth
      inactive noise r projection spatial kernel block P A C p.val) ≤ stride ^ 2 * R := by
  let bad := allocatedCongruenceRankBad inactive noise r projection spatial kernel block P C
  let x := allocatedCongruenceIntegerSelectedCoefficients inactive noise r projection spatial kernel block
  have hd : (∏ p ∈ P, p ^ largestTestedBadDepth A
      (prescribedDeepBad (fun p => 2 * stride.factorization p) bad) p x) ≤ R := by
    rw [Finset.prod_subtype P (fun _ => Iff.rfl)
      (fun p => p ^ largestTestedBadDepth A
        (prescribedDeepBad (fun p => 2 * stride.factorization p) bad) p x)]
    exact hdeep
  rw [← Finset.prod_subtype P (fun _ => Iff.rfl)
    (fun p => p ^ allocatedCongruenceBadDepth
      inactive noise r projection spatial kernel block P A C p)]
  exact (largestBadPrimeProduct_le_stride_sq P A bad hp hstride x).trans
    (Nat.mul_le_mul_left (stride ^ 2) hd)

theorem allocatedCongruence_rational_order_bounds_of_deep_bad_product
    (hm : 0 < m) (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma (AllocatedCongruenceRankOutput X E inactive)) + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m C)
    (stride : ℕ) (hstride : 0 < stride) (R : ℕ)
    (hdeep : (∏ p : P, p.val ^ allocatedCongruenceDeepBadDepth
      inactive noise r projection spatial kernel block P A C stride p.val) ≤ R)
    (base : X → ℤ) (v : LayerSamplerVariables G I n B → ℤ)
    (origin : ∀ p : P, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (T : ℕ) (hT : 0 < T) :
    letI : DecidableEq P := Classical.decEq _
    letI : NeZero (∏ p : P, p.val ^ A p.val) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
    let law := crtPrimePowerPolynomialLaw
      (V := LayerSamplerLongVariables inactive G B) (fun p : P => p.val) (fun p : P => A p.val)
    let Y := crtPrimePowerIntegerPolynomialOutput (fun p : P => p.val)
      (fun p : P => A p.val) (fun p : P => e p.val)
      (primePower_crt_coprime (fun p : P => p.val) (fun p : P => A p.val)
        (fun p => hp p.val p.property) Subtype.val_injective)
      (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) v) origin
    let cap := (((stride ^ 2 * R) * ∏ p : P, p.val ^ e p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m C * modularRankChargeFactor m)
    let S := Finset.univ.filter
      (fun χ : AddChar (Sigma (AllocatedCongruenceRankOutput X E inactive) →
        ZMod (∏ p : P, p.val ^ A p.val)) ℂ => orderOf χ ≤ T)
    (∀ z, rationalOutputDensity law Y (∏ p : P, p.val ^ A p.val) z ≤ 1 + cap) ∧
    S.card ≤ T ^ (Fintype.card (Sigma (AllocatedCongruenceRankOutput X E inactive)) + 1) ∧
    (∑ χ ∈ S, ‖finiteImageCharacteristic law
      (fun x j => (Y x j : ZMod (∏ p : P, p.val ^ A p.val))) χ‖) ≤
        (T : ℝ) ^ (Fintype.card (Sigma (AllocatedCongruenceRankOutput X E inactive)) + 1) ∧
    ∀ z, ‖(rationalOutputDensity law Y (∏ p : P, p.val ^ A p.val) z : ℂ) -
      ∑ χ ∈ S, finiteImageCharacteristic law
        (fun x j => (Y x j : ZMod (∏ p : P, p.val ^ A p.val))) χ * star (χ z)‖ ≤ cap / T := by
  have hbad := allocatedCongruence_bad_product_le_of_deep
    inactive noise r projection spatial kernel block P A C hp hstride hdeep
  exact allocatedCongruence_rational_order_bounds
    inactive noise r projection spatial kernel block hm P A e hp C hC hP
    (stride ^ 2 * R) hbad base v origin T hT

theorem allocatedCongruence_rational_inactive_bounds_of_deep_bad_product
    (hm : 0 < m) (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma (AllocatedCongruenceRankOutput X E inactive)) + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m C)
    (stride : ℕ) (hstride : 0 < stride) (R : ℕ)
    (hdeep : (∏ p : P, p.val ^ allocatedCongruenceDeepBadDepth
      inactive noise r projection spatial kernel block P A C stride p.val) ≤ R)
    {U Z : Type*} [Fintype U] (inactiveLaw : FiniteProbabilityWeights U) (gridPoint : U → Z)
    (base : X → ℤ) (v : U → LayerSamplerVariables G I n B → ℤ)
    (origin : U → ∀ p : P, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (gridVolume : ℝ) (hV : 0 ≤ gridVolume) (T : ℕ) (hT : 0 < T)
    (z : Z) (β : Sigma (AllocatedCongruenceRankOutput X E inactive) →
      ZMod (∏ p : P, p.val ^ A p.val)) :
    letI : DecidableEq P := Classical.decEq _
    letI : NeZero (∏ p : P, p.val ^ A p.val) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
    let active := fun _ : U => crtPrimePowerPolynomialLaw
      (V := LayerSamplerLongVariables inactive G B) (fun p : P => p.val) (fun p : P => A p.val)
    let Y := fun u => crtPrimePowerIntegerPolynomialOutput (fun p : P => p.val)
      (fun p : P => A p.val) (fun p : P => e p.val)
      (primePower_crt_coprime (fun p : P => p.val) (fun p : P => A p.val)
        (fun p => hp p.val p.property) Subtype.val_injective)
      (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) (v u))
      (origin u)
    let cap := (((stride ^ 2 * R) * ∏ p : P, p.val ^ e p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m C * modularRankChargeFactor m)
    let S := Finset.univ.filter
      (fun χ : AddChar (Sigma (AllocatedCongruenceRankOutput X E inactive) →
        ZMod (∏ p : P, p.val ^ A p.val)) ℂ => orderOf χ ≤ T)
    rationalInactiveForecast inactiveLaw active gridPoint Y
      (∏ p : P, p.val ^ A p.val) gridVolume z β ≤
      gridVolume * inactiveLaw.fiberMean gridPoint z (fun _ => 1) * (1 + cap) ∧
    ‖(rationalInactiveForecast inactiveLaw active gridPoint Y
        (∏ p : P, p.val ^ A p.val) gridVolume z β : ℂ) -
      (gridVolume : ℂ) * inactiveLaw.complexMean (fun u => if gridPoint u = z then
        ∑ χ ∈ S, finiteImageCharacteristic (active u)
          (fun x j => (Y u x j : ZMod (∏ p : P, p.val ^ A p.val))) χ * star (χ β) else 0)‖ ≤
      gridVolume * inactiveLaw.fiberMean gridPoint z (fun _ => 1) * (cap / T) := by
  have hbad := allocatedCongruence_bad_product_le_of_deep
    inactive noise r projection spatial kernel block P A C hp hstride hdeep
  exact allocatedCongruence_rational_inactive_bounds
    inactive noise r projection spatial kernel block hm P A e hp C hC hP
    (stride ^ 2 * R) hbad inactiveLaw gridPoint base v origin gridVolume hV T hT z β

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

local instance forecastProductModulusNeZero (Pr : Finset ℕ) (A : ℕ → ℕ)
    [∀ p : Pr, NeZero p.val] : NeZero (∏ p : Pr, p.val ^ A p.val) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩

theorem allocatedForecastPolynomial_rational_density_eq_crt
    (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (Pr : Finset ℕ) [∀ p : Pr, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ Pr, p.Prime) (base : X → ℤ)
    (origin : ∀ p : Pr, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (β : Sigma (AllocatedCongruenceRankOutput X E inactive) → ZMod (∏ p : Pr, p.val ^ A p.val)) :
    letI : DecidableEq Pr := Classical.decEq _
    let hq := primePower_crt_coprime (fun p : Pr => p.val) (fun p : Pr => A p.val)
      (fun p => hp p.val p.property) Subtype.val_injective
    rationalOutputDensity
      (crtPolynomialInputLaw (fun p : Pr => p.val) (fun p : Pr => A p.val)
        (fun p : Pr => e p.val) hq origin)
      (integerLongPolynomialOutput (allocatedForecastPolynomial inactive base noise r projection) raw
        (∏ p : Pr, p.val ^ A p.val)) (∏ p : Pr, p.val ^ A p.val) β =
    rationalOutputDensity
      (crtPrimePowerPolynomialLaw (V := LayerSamplerLongVariables inactive G B)
        (fun p : Pr => p.val) (fun p : Pr => A p.val))
      (crtPrimePowerIntegerPolynomialOutput (fun p : Pr => p.val) (fun p : Pr => A p.val)
        (fun p : Pr => e p.val) hq
        (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j)
          (samplerFrozenRaw (layerSamplerDegree I n) raw)) origin)
      (∏ p : Pr, p.val ^ A p.val) β := by
  let : DecidableEq Pr := Classical.decEq _
  intro hq
  apply Complex.ofReal_injective
  rw [rationalOutputDensity_fourier, rationalOutputDensity_fourier]
  apply Finset.sum_congr rfl
  intro χ _
  congr 1
  exact crtPolynomialInputLaw_integerLong_characteristic_of_output
    (fun p : Pr => p.val) (fun p : Pr => A p.val) (fun p : Pr => e p.val) hq origin
    (allocatedForecastPolynomial inactive base noise r projection) raw
    (crtPrimePowerIntegerPolynomialOutput (fun p : Pr => p.val) (fun p : Pr => A p.val)
      (fun p : Pr => e p.val) hq
      (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j)
        (samplerFrozenRaw (layerSamplerDegree I n) raw)) origin)
    (fun x j => by
      simpa only [crtPrimePowerIntegerPolynomialOutput, prescribedCRTPolynomialInput,
        allocatedForecastPolynomial] using
        (allocatedSeparatedCongruencePolynomial_eval inactive j.1 base noise r (projection j.1)
          j.2 _ raw).symm) χ

theorem allocatedForecastPolynomial_rational_density_product
    (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (Pr : Finset ℕ) [∀ p : Pr, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ Pr, p.Prime) (base : X → ℤ)
    (origin : ∀ p : Pr, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (β : Sigma (AllocatedCongruenceRankOutput X E inactive) → ZMod (∏ p : Pr, p.val ^ A p.val)) :
    letI : DecidableEq Pr := Classical.decEq _
    let hq := primePower_crt_coprime (fun p : Pr => p.val) (fun p : Pr => A p.val)
      (fun p => hp p.val p.property) Subtype.val_injective
    rationalOutputDensity
      (crtPolynomialInputLaw (fun p : Pr => p.val) (fun p : Pr => A p.val)
        (fun p : Pr => e p.val) hq origin)
      (integerLongPolynomialOutput (allocatedForecastPolynomial inactive base noise r projection) raw
        (∏ p : Pr, p.val ^ A p.val)) (∏ p : Pr, p.val ^ A p.val) β =
      ∏ p : Pr, rationalOutputDensity
        (FiniteProbabilityWeights.uniform (LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val)))
        (localPrimePowerIntegerPolynomialOutput p.val (A p.val) (e p.val)
          (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j)
            (samplerFrozenRaw (layerSamplerDegree I n) raw)) (origin p)) (p.val ^ A p.val)
        (fun j => ZMod.castHom (Finset.dvd_prod_of_mem (fun p : Pr => p.val ^ A p.val)
          (Finset.mem_univ p)) (ZMod (p.val ^ A p.val)) (β j)) := by
  let : DecidableEq Pr := Classical.decEq _
  intro hq
  apply (allocatedForecastPolynomial_rational_density_eq_crt inactive noise r projection
    Pr A e hp base origin raw β).trans
  have h := crt_integer_polynomial_rational_density_product
      (fun p : Pr => p.val) (fun p : Pr => A p.val) (fun p : Pr => e p.val) hq
      (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j)
        (samplerFrozenRaw (layerSamplerDegree I n) raw)) origin β
  convert h using 1 <;> congr 1
  funext p
  congr 1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

theorem samplerSeparated_eval₂_raw_congr
    {D G R : Type*} {B : D → Type*} [CommRing R]
    (inactive : D → Prop) (h : D → ℕ)
    (poly : MvPolynomial (SamplerTupleIndex G B h) ℤ)
    (long : SamplerLongVariables inactive G B h → R)
    (v w : PrincipalTupleIndex B h × Option Empty → R)
    (hvw : ∀ j : PrincipalTupleIndex B h, inactive j.1 → v (j, none) = w (j, none)) :
    MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim long v)
        (rename (samplerSeparatedVariable inactive h) poly) =
      MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim long w)
        (rename (samplerSeparatedVariable inactive h) poly) := by
  simp only [eval₂_rename]
  congr 1
  funext k
  cases k with
  | inl g => rfl
  | inr j =>
    by_cases hj : inactive j.1
    · simpa only [Function.comp_apply, samplerSeparatedVariable_inactive inactive h _ _ _ hj,
        Sum.elim_inr] using hvw j hj
    · simp only [Function.comp_apply, samplerSeparatedVariable_active inactive h _ _ _ hj,
        Sum.elim_inl]

namespace VectorPolynomial

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

omit [Fintype X] [∀ j, Fintype (E j)] in
theorem allocatedForecastPolynomial_eval₂_raw_congr
    (inactive : LayerSamplerAxis I n → Prop)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    {R : Type*} [CommRing R]
    (long : LayerSamplerLongVariables inactive G B → R)
    (v w : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → R)
    (hvw : ∀ j : PrincipalTupleIndex B (layerSamplerDegree I n),
      inactive j.1 → v (j, none) = w (j, none))
    (o : Sigma (AllocatedCongruenceRankOutput X E inactive)) :
    MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim long v)
        (allocatedForecastPolynomial inactive base noise deck projection o) =
      MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim long w)
        (allocatedForecastPolynomial inactive base noise deck projection o) :=
  samplerSeparated_eval₂_raw_congr inactive (layerSamplerDegree I n)
    (allocatedUnconditionedCongruenceIntegerPolynomial inactive o.1 base noise deck
      (projection o.1) o.2) long v w hvw

variable (B) {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides

noncomputable def allocatedShortPrincipalRaw (u : ShortTuple)
    (k : PrincipalTupleIndex B degree × Option Empty) : ℤ :=
  if hk : short k.1.1 then (u ⟨⟨k.1.1, hk⟩, k.1.2⟩ k.2 : ℤ) else 0

omit [Fintype X] [∀ j, Fintype (E j)] in
theorem allocatedShortPrincipalRaw_restrict
    (v : PrincipalIntegerTuples B degree Empty sides)
    (j : PrincipalTupleIndex B degree) (hj : short j.1) :
    allocatedShortPrincipalRaw B U basis S (principalAxisRestrict short v) (j, none) =
      (v j none : ℤ) := by
  simp only [allocatedShortPrincipalRaw, hj, dite_true, principalAxisRestrict]

omit [Fintype X] [∀ j, Fintype (E j)] in
theorem allocatedForecastPolynomial_short_raw
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (q : ℕ) (long : LayerSamplerLongVariables short G B → ZMod q)
    (v : PrincipalIntegerTuples B degree Empty sides)
    (o : Sigma (AllocatedCongruenceRankOutput X E short)) :
    MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (Sum.elim long (fun k => ((v k.1 k.2 : ℤ) : ZMod q)))
        (allocatedForecastPolynomial short base noise deck projection o) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (Sum.elim long (fun k => (allocatedShortPrincipalRaw B U basis S
          (principalAxisRestrict short v) k : ZMod q)))
        (allocatedForecastPolynomial short base noise deck projection o) := by
  apply allocatedForecastPolynomial_eval₂_raw_congr
  intro j hj
  rw [allocatedShortPrincipalRaw_restrict B U basis S v j hj]

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedPhysicalIntegerRankLaw
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical

theorem selectedResidueDensityPMF_event_congr_of_density_ne_zero
    {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (f g : (K × I → ℤ) → Prop) [DecidablePred f] [DecidablePred g]
    (hfg : ∀ x, D x ≠ 0 → (f x ↔ g x)) :
    (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
      (if f x then (1 : ℝ) else 0)) =
    ∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
      (if g x then (1 : ℝ) else 0) := by
  apply tsum_congr
  intro x
  by_cases hx : D x = 0
  · rw [selectedResidueDensityPMF_zero_of_density_zero modulus G V hV hZ D hD0 hD x hx]
    simp only [zero_mul]
  · simp only [hfg x hx]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem largestTestedBadDepth_congr_on_tested {Ω : Type*}
    (A : ℕ → ℕ) (bad other : ℕ → ℕ → Ω → Prop) (p : ℕ) (x : Ω)
    (h : ∀ a, 0 < a → a ≤ A p → (bad p a x ↔ other p a x)) :
    largestTestedBadDepth A bad p x = largestTestedBadDepth A other p x := by
  unfold largestTestedBadDepth
  congr 1
  apply Finset.filter_congr
  intro a ha
  exact h a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2

theorem largestBadPrimeProduct_congr_on_tested {Ω : Type*}
    (S : Finset ℕ) (A : ℕ → ℕ) (bad other : ℕ → ℕ → Ω → Prop) (x : Ω)
    (h : ∀ p ∈ S, ∀ a, 0 < a → a ≤ A p → (bad p a x ↔ other p a x)) :
    (∏ p ∈ S, p ^ largestTestedBadDepth A bad p x) =
      ∏ p ∈ S, p ^ largestTestedBadDepth A other p x := by
  apply Finset.prod_congr rfl
  intro p hp
  rw [largestTestedBadDepth_congr_on_tested A bad other p x (h p hp)]

theorem selectedResidueDensityPMF_badProduct_event_congr
    {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (S : Finset ℕ) (A : ℕ → ℕ)
    (bad other : ℕ → ℕ → (K × I → ℤ) → Prop) (R : ℕ)
    (heq : ∀ x, D x ≠ 0 → ∀ p ∈ S, ∀ a, 0 < a → a ≤ A p →
      (bad p a x ↔ other p a x)) :
    (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
      (if R < ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x then (1 : ℝ) else 0)) =
      ∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
        (if R < ∏ p ∈ S, p ^ largestTestedBadDepth A other p x then (1 : ℝ) else 0) := by
  apply selectedResidueDensityPMF_event_congr_of_density_ne_zero
  intro x hx
  rw [largestBadPrimeProduct_congr_on_tested S A bad other x (heq x hx)]

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical

private theorem finite_nat_sup_measurable {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℕ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => s.sup (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (hf i (Finset.mem_insert_self _ _)).sup
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem largestTestedBadDepth_measurable {Ω : Type*} [MeasurableSpace Ω]
    (A : ℕ → ℕ) (bad : ℕ → ℕ → Ω → Prop) (p : ℕ)
    (hbad : ∀ a ∈ Finset.Icc 1 (A p), MeasurableSet {x | bad p a x}) :
    Measurable (largestTestedBadDepth A bad p) := by
  unfold largestTestedBadDepth
  have h := finite_nat_sup_measurable (Finset.Icc 1 (A p))
    (fun a x => if bad p a x then a else 0)
    (fun a ha => Measurable.ite (hbad a ha) measurable_const measurable_const)
  convert h using 1
  funext x
  rw [Finset.sup_ite]
  simp only [show (0 : ℕ) = ⊥ from rfl, Finset.sup_bot, sup_bot_eq]
  rfl

theorem largestBadPrimeProduct_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Finset ℕ) (A : ℕ → ℕ) (bad : ℕ → ℕ → Ω → Prop)
    (hbad : ∀ p ∈ P, ∀ a ∈ Finset.Icc 1 (A p), MeasurableSet {x | bad p a x}) :
    Measurable (fun x => ∏ p ∈ P, p ^ largestTestedBadDepth A bad p x) := by
  apply Finset.measurable_prod
  intro p hp
  exact (measurable_of_countable (fun a : ℕ => p ^ a)).comp
    (largestTestedBadDepth_measurable A bad p (hbad p hp))

theorem largestBadPrimeProduct_tail_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Finset ℕ) (A : ℕ → ℕ) (bad : ℕ → ℕ → Ω → Prop)
    (hbad : ∀ p ∈ P, ∀ a ∈ Finset.Icc 1 (A p), MeasurableSet {x | bad p a x})
    (cutoff : ℕ) :
    MeasurableSet {x | cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A bad p x} :=
  measurableSet_lt measurable_const (largestBadPrimeProduct_measurable P A bad hbad)

theorem density_mul_badPrimeProduct_indicator_measurable {Ω : Type*} [MeasurableSpace Ω]
    (D : Ω → ℝ) (hD : Measurable D)
    (P : Finset ℕ) (A : ℕ → ℕ) (bad test : ℕ → ℕ → Ω → Prop)
    (htest : ∀ p ∈ P, ∀ a ∈ Finset.Icc 1 (A p), MeasurableSet {x | test p a x})
    (heq : ∀ x, D x ≠ 0 → ∀ p ∈ P, ∀ a, 0 < a → a ≤ A p →
      (bad p a x ↔ test p a x)) (cutoff : ℕ) :
    Measurable (fun x => D x *
      (if cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A bad p x then (1 : ℝ) else 0)) := by
  have he (x : Ω) : D x *
      (if cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A bad p x then (1 : ℝ) else 0) =
      D x * (if cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A test p x then (1 : ℝ) else 0) := by
    by_cases hx : D x = 0
    · simp only [hx, zero_mul]
    · rw [largestBadPrimeProduct_congr_on_tested P A bad test x (heq x hx)]
  simp_rw [he]
  exact hD.mul (Measurable.ite (largestBadPrimeProduct_tail_measurableSet P A test htest cutoff)
    measurable_const measurable_const)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical

variable {K : Type*} {m : ℕ} {J I E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem exists_coefficientDeck_integer_lift (c : CoefficientArray (K := K) U)
    (x : CoefficientSamplerArrays (K := K) I n)
    (hx : canonicalCoefficientSample U b hb o x =
      QuotientAddGroup.mk' (coefficientIntegerLattice U) c) :
    ∃ w : ∀ j : Fin m, BoundedCoefficientExponent K (j.val + 1) → E j → ℤ,
      ∀ (q : ℕ) (hq : 0 < q),
      canonicalCoefficientDeckSample U bW b hb o q hq x
          (fun j e => integerResidueMap (E j) q (w j e)) =
        QuotientAddGroup.mk' (coefficientIntegerLattice U) ((q : ℝ)⁻¹ • c) := by
  have hp (j : Fin m) (e : BoundedCoefficientExponent K (j.val + 1)) :
      QuotientAddGroup.mk' _ ((euclideanSubspaceArrayEquiv (U j)).symm (fun _ => c ⟨j, e⟩)) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j)
          (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (x j) e)) := by
    have h := congrArg (fun y => euclideanCoefficientEquiv U y j e) hx
    simpa only [canonicalCoefficientSample, AddEquiv.apply_symm_apply,
      euclideanCoefficientEquiv_mk, mixedArrayQuotient] using h.symm
  choose w hw using fun (j : Fin m) (e : BoundedCoefficientExponent K (j.val + 1)) =>
    exists_normalized_representative_offset (euclideanSubspace (U j)) (bW j) (b j) (hb j)
      ((euclideanSubspaceArrayEquiv (U j)).symm (fun _ => c ⟨j, e⟩))
      (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (x j) e)) (hp j e)
  refine ⟨w, ?_⟩
  intro q hq
  apply (euclideanCoefficientEquiv U).injective
  funext j e
  rw [canonicalCoefficientDeckSample_coordinate, normalizedCoverLift_add_deck, hw,
    euclideanCoefficientEquiv_mk]
  congr 1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule

variable {K : Type*} {m : ℕ} {J I E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem exists_coefficientDeck_integer_event_read
    (c : CoefficientArray (K := K) U) (x : CoefficientSamplerArrays (K := K) I n)
    (hx : canonicalCoefficientSample U b hb o x = QuotientAddGroup.mk' (coefficientIntegerLattice U) c)
    (hsmall : ∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1/2) :
    ∃ w : ∀ j, BoundedCoefficientExponent K (j.val + 1) → E j → ℤ,
      ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
        ∀ event : CoefficientChartResidues K n E q → Prop,
          coefficientDeckChartEvent U bW b hb o q event
            (QuotientAddGroup.mk' (coefficientIntegerLattice U) ((q : ℝ)⁻¹ • c)) ↔
          event (coefficientSamplerChartResidues q x
            (fun j e => integerResidueMap (E j) q (w j e))) := by
  obtain ⟨w, hw⟩ := exists_coefficientDeck_integer_lift U bW b hb o c x hx
  refine ⟨w, ?_⟩
  intro q hq
  let : NeZero q := ⟨hq.ne'⟩
  intro event
  rw [← hw q (NeZero.pos q)]
  exact coefficientDeckChartEvent_sample_iff U bW b hb o q event x hsmall _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical

variable {m : ℕ} {G X : Type*} {J I E : Fin m → Type*} {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem exists_allocatedCoefficient_integer_event_read
    (c : CoefficientArray (K := LayerSamplerVariables G I n B) U)
    (x : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hx : canonicalCoefficientSample U b hb o x = QuotientAddGroup.mk' (coefficientIntegerLattice U) c)
    (hsmall : ∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1/2)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    ∃ f : AllocatedActualCoefficientIndex G X I E n B → ℤ,
      allocatedReadNoise f = noise ∧
      (∀ (j : Fin m) (i : Fin (n j))
        (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
        allocatedReadProjection f ⟨j, Sum.inr i⟩ e = (x j).2 i e) ∧
      ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
        ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
          coefficientDeckChartEvent U bW b hb o q event
            (QuotientAddGroup.mk' (coefficientIntegerLattice U) ((q : ℝ)⁻¹ • c)) ↔
          event (allocatedReadCoefficientChartResidues (fun i => (f i : ZMod q))) := by
  obtain ⟨w, hw⟩ := exists_coefficientDeck_integer_event_read U bW b hb o c x hx hsmall
  let f : AllocatedActualCoefficientIndex G X I E n B → ℤ :=
    allocatedMixedFullArray (Sum.elim noise (fun ⟨j,e,i⟩ => (x j).2 i e))
      (fun ⟨j,e,i⟩ => w j e i) (fun _ => 0)
  have hi (j : Fin m) (i : Fin (n j))
      (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :
      allocatedReadProjection f ⟨j, Sum.inr i⟩ e = (x j).2 i e := rfl
  refine ⟨f, rfl, hi, ?_⟩
  intro q hq
  let : NeZero q := ⟨hq.ne'⟩
  intro event
  rw [allocatedReadCoefficientChartResidues_sampler q f x hi]
  exact hw q hq event

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem exists_allocatedPhysical_integer_coefficient_read :
    ∃ read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ,
      ∀ z, allocatedReadNoise (read z) = z ∧
        (allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))) ≠ 0 →
        ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
          ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
            coefficientDeckChartEvent U bW b hb o q event
              (affineCoefficientCoverSample U poly hm q (fun k x => (z (k,x) : ℝ))) ↔
            event (allocatedReadCoefficientChartResidues (fun i => (read z i : ZMod q)))) := by
  have hex (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
      ∃ f : AllocatedActualCoefficientIndex G X I E n B → ℤ,
        allocatedReadNoise f = z ∧
        (allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))) ≠ 0 →
        ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
          ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
            coefficientDeckChartEvent U bW b hb o q event
              (affineCoefficientCoverSample U poly hm q (fun k x => (z (k,x) : ℝ))) ↔
            event (allocatedReadCoefficientChartResidues (fun i => (f i : ZMod q)))) := by
    by_cases hz : allocatedCoefficientDensity B U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))) = 0
    · refine ⟨allocatedMixedFullArray (Sum.elim z (fun _ => 0)) (fun _ => 0) (fun _ => 0), rfl, ?_⟩
      intro h
      exact (h hz).elim
    · obtain ⟨x, hx, _⟩ := canonicalCoefficientDensity_recover_unique U b hb o
        (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
        (allocatedLayerIntegerPMFs B U b hR hσ S) hz
      have hsmall : ∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1/2 := by
        intro a
        exact (hx.2 a.1.1).1 a.1.2 a.2
      obtain ⟨f, hfnoise, _hfint, hfevent⟩ := exists_allocatedCoefficient_integer_event_read
        U bW b hb o (affineSampleCoefficientArray U poly hm (fun k x => (z (k,x) : ℝ)))
        x hx.1 hsmall z
      refine ⟨f, hfnoise, ?_⟩
      intro _ q hq
      exact hfevent q hq
  choose read hread using hex
  exact ⟨read, hread⟩

variable [Fintype X]

theorem exists_allocatedPhysical_integer_rank_read
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (C : ℝ) :
    ∃ read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ,
      ∀ z, allocatedReadNoise (read z) = z ∧
        (allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))) ≠ 0 →
        ∀ (P : Finset ℕ) (hP : ∀ p : P, NeZero p.val), letI := hP
          ∀ (A : ℕ → ℕ) (M : ℕ) (hM : 0 < M), letI : NeZero M := ⟨hM.ne'⟩
            ∀ hdiv : ∀ p : P, p.val ^ A p.val ∣ M,
              coefficientDeckChartEvent U bW b hb o M
                (allocatedChartResiduePrimePowerWitness inactive C P A M hdiv
                  (fun v => (z v : ZMod M)))
                (affineCoefficientCoverSample U poly hm M (fun k x => (z (k,x) : ℝ))) ↔
              ∀ p : P, allocatedActualModulusBad inactive spatial kernel block C
                (p.val ^ A p.val) (read z)) := by
  obtain ⟨read, hread⟩ := exists_allocatedPhysical_integer_coefficient_read
    B U bW b hb o S hR hσ poly hm
  refine ⟨read, ?_⟩
  intro z
  refine ⟨(hread z).1, ?_⟩
  intro hz P hP
  let := hP
  intro A M hM
  let : NeZero M := ⟨hM.ne'⟩
  intro hdiv
  have he := (hread z).2 hz M hM
    (allocatedChartResiduePrimePowerWitness inactive C P A M hdiv
      (fun v => (z v : ZMod M)))
  apply he.trans
  have hn : allocatedReadNoise (fun i => (read z i : ZMod M)) =
      fun v => (z v : ZMod M) := by
    funext v
    change ((allocatedReadNoise (read z) v : ℤ) : ZMod M) = _
    rw [(hread z).1]
  rw [← hn]
  exact allocatedChartResiduePrimePowerWitness_iff_actual
    inactive spatial kernel block C P A M hdiv (read z)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

local notation "Dphysical" => (fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
  allocatedCoefficientDensity B U b hb o hR hσ S
    (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))))

theorem exists_allocatedPhysical_integer_rank_law
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (C : ℝ) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z)
    (hD0 : ∀ z, 0 ≤ Dphysical z)
    (hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical) :
    ∃ read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ,
      (∀ z, allocatedReadNoise (read z) = z) ∧
      ∀ (P : Finset ℕ) (hP : ∀ p : P, NeZero p.val), letI := hP
        ∀ (A : ℕ → ℕ) (M : ℕ) (hM : 0 < M), letI : NeZero M := ⟨hM.ne'⟩
          ∀ hdiv : ∀ p : P, p.val ^ A p.val ∣ M,
            (∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
              (if coefficientDeckChartEvent U bW b hb o M
                (allocatedChartResiduePrimePowerWitness inactive C P A M hdiv
                  (fun v => (z v : ZMod M)))
                (affineCoefficientCoverSample U poly hm M (fun k x => (z (k,x) : ℝ))) then (1 : ℝ) else 0)) =
            ∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
              (if ∀ p : P, allocatedActualModulusBad inactive spatial kernel block C
                (p.val ^ A p.val) (read z) then (1 : ℝ) else 0) := by
  obtain ⟨read, hread⟩ := exists_allocatedPhysical_integer_rank_read
    B U bW b hb o S hR hσ poly hm inactive spatial kernel block C
  refine ⟨read, fun z => (hread z).1, ?_⟩
  intro P hP
  let := hP
  intro A M hM
  let : NeZero M := ⟨hM.ne'⟩
  intro hdiv
  apply selectedResidueDensityPMF_event_congr_of_density_ne_zero
  intro z hz
  exact (hread z).2 hz P hP A M hM hdiv

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedPolynomialIdentity
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

theorem exists_prepared_polynomial_layer_exp {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {j R : ℕ} {p δ : ℝ} (P : VectorPolynomial I ℝ (J → ℝ))
    (hP : DegreeLE (fun _ => 1) (j + 1) P) (hp : 0 ≤ p)
    (hR : 1 ≤ R) (hRp : (R : ℝ) ≤ Real.exp p) (hδ : 0 < δ)
    (N : I → ℕ) (f : (∀ i, Fin (N i)) → ℝ) :
    let D := Fintype.card J
    let T := (j + 1) * D
    let M := preparationCoordinateCap (j + 1) D T
    let share := δ / ((T : ℝ) * M + 1)
    let budget := (p + 2) ^ (budgetDepthExponent 38 (j + 1) + 7)
    (M : ℝ) ≤ p → ((j + 1 : ℕ) : ℝ) ≤ p → (Fintype.card I : ℝ) ≤ p →
    (T : ℝ) + 1 ≤ p → share⁻¹ ≤ Real.exp p → (∀ i, Real.exp budget ≤ N i) →
    ∃ (q : ℕ) (S : ResidueBoxSlice N q) (L : RankPreparationFamily I J (j + 1))
      (ip : J → MvPolynomial I ℤ) (c : J → ℝ) (err : (∀ i, Fin (S.length i)) → J → ℝ),
      (∑ u, (L u).rank) ≤ T ∧ L.Sized D T ∧ L.PreparedHeights p R ∧
      (∀ u, HasLayerSamplingRank (u.val + 1) (fun i => (S.length i : ℝ)) R (L u).space (L u).poly) ∧
      0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
      (∀ i, 0 < S.length i ∧ (N i : ℝ) ≤ Real.exp budget * S.length i) ∧
      ((𝔼 x, f x) ≤ 𝔼 x : (∀ i, Fin (S.length i)), f (S.point x)) ∧
      (∀ k, (ip k).totalDegree ≤ j + 1) ∧ (∀ x k, |err x k| ≤ δ) ∧
      ∀ x k, eval (fun i => ((S.point x i).val : ℝ)) P k =
        L.value (fun i => ((x i).val : ℝ)) k +
        (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip k) : ℝ) + c k + err x k := by
  classical
  intro D T M share budget hM hs hn hT hshareinv hN
  have hshare : 0 < share := by dsimp [share]; positivity
  obtain ⟨hQ, hC⟩ := preparation_total_cost_le_exp hp hs hn hM hT hRp hshare hshareinv
  obtain ⟨q, S, L, ip, c, err, hrank, hsize, hheight, hgood, hq, hqbound,
    hlength, hscore, hip, herr, hid⟩ :=
    exists_prepared_polynomial_layer P hP hp hR hRp hδ N f hM (fun i => hC.trans (hN i))
  refine ⟨q, S, L, ip, c, err, hrank, hsize, hheight, hgood, hq,
    (Nat.cast_le.mpr hqbound).trans hQ, ?_, hscore, hip, herr, hid⟩
  intro i
  refine ⟨(hlength i).1, (hlength i).2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (pow_le_pow_right₀ (preparationShrink_one_le (j + 1) (Fintype.card I) M hR hp hshare)
    (Nat.le_succ T)).trans hC

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct
open VectorPolynomial

namespace VectorPolynomial

theorem degreeLE_subtraction {I V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} {p q : VectorPolynomial I ℝ V}
    (hp : DegreeLE (fun _ => 1) d p) (hq : DegreeLE (fun _ => 1) d q) :
    DegreeLE (fun _ => 1) d (p - q) := by
  intro α hα
  simp only [map_sub, Finsupp.sub_apply, hp α hα, hq α hα, sub_self]

noncomputable def integerCoordinates {I J : Type*} [Fintype J] (ip : J → MvPolynomial I ℤ) :
    VectorPolynomial I ℝ (J → ℝ) :=
  ofCoordinates (Pi.basisFun ℝ J) (fun j => MvPolynomial.map (Int.castRingHom ℝ) (ip j))

theorem integerCoordinates_degree {I J : Type*} [Fintype J] {d : ℕ}
    (ip : J → MvPolynomial I ℤ) (hip : ∀ j, (ip j).totalDegree ≤ d) :
    DegreeLE (fun _ => 1) d (integerCoordinates ip) := by
  classical
  intro α hα
  have hs : d < ∑ i ∈ α.support, α i := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_one] using hα
  rw [integerCoordinates, coefficients_ofCoordinates]
  apply Finset.sum_eq_zero
  intro j _
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_eq_zero_of_totalDegree_lt ((hip j).trans_lt hs)]
  simp

theorem integerCoordinates_eval {I J : Type*} [Fintype J]
    (ip : J → MvPolynomial I ℤ) (x : I → ℤ) :
    eval (fun i => (x i : ℝ)) (integerCoordinates ip) =
      fun j => (MvPolynomial.eval x (ip j) : ℝ) := by
  have he : eval₂ (fun i => (x i : ℝ)) (integerCoordinates ip) =
      eval (fun i => (x i : ℝ)) (integerCoordinates ip) := by
    simpa using (eval₂_algebraMap (S := ℝ) (fun i => (x i : ℝ)) (integerCoordinates ip))
  rw [← he, integerCoordinates, eval₂_ofCoordinates, Pi.basisFun_equivFun]
  funext j
  exact (MvPolynomial.map_eval (Int.castRingHom ℝ) x (ip j)).symm

theorem integerCoordinates_eval_real {I J : Type*} [Fintype J]
    (ip : J → MvPolynomial I ℤ) (x : I → ℝ) :
    eval x (integerCoordinates ip) =
      fun j => MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (ip j)) := by
  have he : eval₂ x (integerCoordinates ip) = eval x (integerCoordinates ip) := by
    simpa using (eval₂_algebraMap (S := ℝ) x (integerCoordinates ip))
  rw [← he, integerCoordinates, eval₂_ofCoordinates, Pi.basisFun_equivFun]
  rfl

end VectorPolynomial

namespace RankPreparationFamily

noncomputable def polynomial {I J : Type} [DecidableEq J] {s : ℕ}
    (L : RankPreparationFamily I J s) : VectorPolynomial I ℝ (J → ℝ) :=
  ∑ u, map (coordinateCopySum (L u).label) (L u).poly

theorem polynomial_eval {I J : Type} [DecidableEq J] {s : ℕ}
    (L : RankPreparationFamily I J s) (x : I → ℝ) : eval x L.polynomial = L.value x := by
  simp only [polynomial, map_sum, eval_map]
  rfl

theorem polynomial_degree {I J : Type} [DecidableEq J] {s : ℕ}
    (L : RankPreparationFamily I J s)
    (hL : ∀ u, DegreeLE (fun _ => 1) (u.val + 1) (L u).poly) :
    DegreeLE (fun _ => 1) s L.polynomial := by
  apply degreeLE_finset_sum
  intro u _
  apply DegreeLE.map
  intro α hα
  exact hL u α (lt_of_le_of_lt (Nat.succ_le_of_lt u.isLt) hα)

end RankPreparationFamily

theorem prepared_error_polynomial {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {s q : ℕ} {δ : ℝ} {N : I → ℕ} (S : ResidueBoxSlice N q)
    (P : VectorPolynomial I ℝ (J → ℝ)) (hP : DegreeLE (fun _ => 1) s P)
    (L : RankPreparationFamily I J s)
    (hL : ∀ u, DegreeLE (fun _ => 1) (u.val + 1) (L u).poly)
    (ip : J → MvPolynomial I ℤ) (hip : ∀ j, (ip j).totalDegree ≤ s)
    (c : J → ℝ) (err : (∀ i, Fin (S.length i)) → J → ℝ)
    (herr : ∀ x j, |err x j| ≤ δ)
    (hid : ∀ x j, eval (fun i => ((S.point x i).val : ℝ)) P j =
      L.value (fun i => ((x i).val : ℝ)) j +
      (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip j) : ℝ) + c j + err x j) :
    ∃ E : VectorPolynomial I ℝ (J → ℝ), DegreeLE (fun _ => 1) s E ∧
      substitute S.polynomial P = L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + E ∧
      ∀ (x : ∀ i, Fin (S.length i)) (j : J), |eval (fun i => ((x i).val : ℝ)) E j| ≤ δ := by
  let E := substitute S.polynomial P - L.polynomial - integerCoordinates ip - (1 ⊗ₜ[ℝ] c)
  have hE : DegreeLE (fun _ => 1) s E := by
    apply degreeLE_subtraction
    · apply degreeLE_subtraction
      · exact degreeLE_subtraction (degreeLE_substitute_affine S.polynomial S.polynomial_degree P hP)
          (L.polynomial_degree hL)
      · exact integerCoordinates_degree ip hip
    · exact degreeLE_tmul_totalDegree 1 c (by simp)
  refine ⟨E, hE, ?_, ?_⟩
  · dsimp [E]
    abel
  · intro x j
    have hint := integerCoordinates_eval ip (fun i => ((x i).val : ℤ))
    simp only [Int.cast_natCast] at hint
    have heval : eval (fun i => ((x i).val : ℝ)) E j = err x j := by
      dsimp only [E]
      rw [map_sub, map_sub, map_sub, eval_slice_substitute, RankPreparationFamily.polynomial_eval, hint]
      simp only [Pi.sub_apply, eval_tmul, map_one, one_smul]
      linarith [hid x j]
    rw [heval]
    exact herr x j

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedActualRationalMarginal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "law" => principalTupleWeights (α := Empty) B degree sides hSides

theorem allocatedShort_rationalForecast_tsum_marginal
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    {Z : Type*} (grid : ShortTuple → Z)
    {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (test : Z → (Out → ZMod q) → ℂ) :
    let poly := allocatedForecastPolynomial short base noise deck projection
    (∑' z, 𝔼 b : Out → ZMod N,
      ((rationalInactiveForecast (law)
        (fun _ => FiniteProbabilityWeights.uniform (Long → ZMod N))
        (fun v => grid (principalAxisRestrict short v))
        (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
        N gridVolume z b / gridVolume : ℝ) : ℂ) *
          test z (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
        𝔼 t : Long → ZMod q,
          test (grid u) (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
            (Sum.elim t (fun k => (allocatedShortPrincipalRaw B U basis S u k : ZMod q)))
            (poly o))) := by
  classical
  intro poly
  rw [rationalInactivePolynomialForecast_tsum_marginal (law)
    (fun v => grid (principalAxisRestrict short v)) poly
    (fun v k => (v k.1 k.2 : ℤ)) hq hV test]
  have he (v : PrincipalIntegerTuples B degree Empty sides) (t : Long → ZMod q) :
      (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (Sum.elim t (fun k => ((v k.1 k.2 : ℤ) : ZMod q))) (poly o)) =
      (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (Sum.elim t (fun k => (allocatedShortPrincipalRaw B U basis S
          (principalAxisRestrict short v) k : ZMod q))) (poly o)) := by
    funext o
    exact allocatedForecastPolynomial_short_raw B U basis S base noise deck projection q t v o
  simp_rw [he]
  rw [principalTupleWeights_partition short sides hSides]
  simp only [principalAxisRestrict_join_left, FiniteProbabilityWeights.complexMean_const]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "law" => principalTupleWeights (α := Empty) B degree sides hSides

theorem allocatedActual_rationalForecast_tsum_marginal
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      (Out → ZMod q) → ℂ) :
    let poly := allocatedForecastPolynomial short base noise deck projection
    (∑' z, 𝔼 b : Out → ZMod N,
      ((rationalInactiveForecast (law)
        (fun _ => FiniteProbabilityWeights.uniform (Long → ZMod N))
        (forecastInactiveFixedOutput B U basis S selected c x)
        (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
        N gridVolume z b / gridVolume : ℝ) : ℂ) *
          test z (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
        𝔼 t : Long → ZMod q,
          test (forecastInactiveShortGrid B U basis S selected c u)
            (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
              (Sum.elim t (fun k => (allocatedShortPrincipalRaw B U basis S u k : ZMod q)))
              (poly o))) := by
  intro poly
  rw [forecastInactiveFixedOutput_eq_shortGrid_comp B U basis S hR hσ selected hsmall c hc x]
  exact allocatedShort_rationalForecast_tsum_marginal B U basis S base noise deck projection
    (forecastInactiveShortGrid B U basis S selected c) hq hV test

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedAnchoredRecoveredSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
variable (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
variable (C : ℝ)

def AllocatedPhysicalRankReadCertificate
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) : Prop :=
  ∀ (P : Finset ℕ) (hP : ∀ p : P, NeZero p.val), letI := hP
    ∀ (A : ℕ → ℕ) (M : ℕ) (hM : 0 < M), letI : NeZero M := ⟨hM.ne'⟩
      ∀ hdiv : ∀ p : P, p.val ^ A p.val ∣ M,
        coefficientDeckChartEvent U bW b hb o M
          (allocatedChartResiduePrimePowerWitness inactive C P A M hdiv
            (fun v => (z v : ZMod M)))
          (affineCoefficientCoverSample U poly hm M (fun k x => (z (k,x) : ℝ))) ↔
        ∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val) f

theorem allocatedPhysicalRankReadCertificate_of_event_read
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hnoise : allocatedReadNoise f = z)
    (hevent : ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
      ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
        coefficientDeckChartEvent U bW b hb o q event
          (affineCoefficientCoverSample U poly hm q (fun k x => (z (k,x) : ℝ))) ↔
        event (allocatedReadCoefficientChartResidues (fun i => (f i : ZMod q)))) :
    AllocatedPhysicalRankReadCertificate B U bW b hb o poly hm inactive spatial kernel block C z f := by
  intro P hP
  let := hP
  intro A M hM
  let : NeZero M := ⟨hM.ne'⟩
  intro hdiv
  have he := hevent M hM (allocatedChartResiduePrimePowerWitness inactive C P A M hdiv
    (fun v => (z v : ZMod M)))
  apply he.trans
  have hn : allocatedReadNoise (fun i => (f i : ZMod M)) = fun v => (z v : ZMod M) := by
    funext v
    change ((allocatedReadNoise f v : ℤ) : ZMod M) = _
    rw [hnoise]
  rw [← hn]
  exact allocatedChartResiduePrimePowerWitness_iff_actual inactive spatial kernel block C P A M hdiv f

theorem AllocatedPhysicalRankReadCertificate.modulusBad_congr
    {z : Option (LayerSamplerVariables G I n B) × X → ℤ}
    {f g : AllocatedActualCoefficientIndex G X I E n B → ℤ}
    (hf : AllocatedPhysicalRankReadCertificate B U bW b hb o poly hm inactive spatial kernel block C z f)
    (hg : AllocatedPhysicalRankReadCertificate B U bW b hb o poly hm inactive spatial kernel block C z g)
    (p a : ℕ) [NeZero p] :
    allocatedActualModulusBad inactive spatial kernel block C (p ^ a) f ↔
      allocatedActualModulusBad inactive spatial kernel block C (p ^ a) g := by
  let P : Finset ℕ := {p}
  have hP : ∀ q : P, NeZero q.val := by
    intro q
    have hq : q.val = p := Finset.mem_singleton.mp q.property
    rw [hq]
    infer_instance
  let := hP
  have hpa : 0 < p ^ a := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _
  let : NeZero (p ^ a) := ⟨hpa.ne'⟩
  have hdiv : ∀ q : P, q.val ^ (fun _ => a) q.val ∣ p ^ a := by
    intro q
    have hq : q.val = p := Finset.mem_singleton.mp q.property
    simp only [hq, dvd_refl]
  have he := (hf P hP (fun _ => a) (p ^ a) hpa hdiv).symm.trans
    (hg P hP (fun _ => a) (p ^ a) hpa hdiv)
  constructor
  · intro h
    apply (he.mp ?_) ⟨p, Finset.mem_singleton_self p⟩
    intro q
    obtain ⟨q, hq⟩ := q
    have hqp : q = p := Finset.mem_singleton.mp hq
    subst q
    exact h
  · intro h
    apply (he.mpr ?_) ⟨p, Finset.mem_singleton_self p⟩
    intro q
    obtain ⟨q, hq⟩ := q
    have hqp : q = p := Finset.mem_singleton.mp hq
    subst q
    exact h

theorem AllocatedPhysicalRankReadCertificate.primeBad_congr
    {z : Option (LayerSamplerVariables G I n B) × X → ℤ}
    {f g : AllocatedActualCoefficientIndex G X I E n B → ℤ}
    (hf : AllocatedPhysicalRankReadCertificate B U bW b hb o poly hm inactive spatial kernel block C z f)
    (hg : AllocatedPhysicalRankReadCertificate B U bW b hb o poly hm inactive spatial kernel block C z g)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (p : P) (a : ℕ) :
    allocatedActualPrimeBad inactive spatial kernel block P C p.val a f ↔
      allocatedActualPrimeBad inactive spatial kernel block P C p.val a g := by
  rw [allocatedActualPrimeBad_iff_modulusBad, allocatedActualPrimeBad_iff_modulusBad]
  exact hf.modulusBad_congr B U bW b hb o poly hm inactive spatial kernel block C hg p.val a

theorem selectedResidueDensityPMF_certifiedRead_badProduct_congr
    (modulus : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X modulus))
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells width z)
    (D : (Option (LayerSamplerVariables G I n B) × X → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus cells width D)
    (read other : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hread : ∀ z, D z ≠ 0 →
      AllocatedPhysicalRankReadCertificate B U bW b hb o poly hm inactive spatial kernel block C z (read z))
    (hother : ∀ z, D z ≠ 0 →
      AllocatedPhysicalRankReadCertificate B U bW b hb o poly hm inactive spatial kernel block C z (other z))
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (threshold : ℕ) :
    (∑' z, (selectedResidueDensityPMF modulus cells width hwidth hZ D hD0 hD z).toReal *
      (if threshold < ∏ p ∈ P, p ^ largestTestedBadDepth A
        (fun p a z => allocatedActualPrimeBad inactive spatial kernel block P C p a (read z)) p z
      then (1 : ℝ) else 0)) =
    ∑' z, (selectedResidueDensityPMF modulus cells width hwidth hZ D hD0 hD z).toReal *
      (if threshold < ∏ p ∈ P, p ^ largestTestedBadDepth A
        (fun p a z => allocatedActualPrimeBad inactive spatial kernel block P C p a (other z)) p z
      then (1 : ℝ) else 0) := by
  apply selectedResidueDensityPMF_badProduct_event_congr
  intro z hz p hp a _ _
  exact (hread z hz).primeBad_congr B U bW b hb o poly hm inactive spatial kernel block C
    (hother z hz) P ⟨p, hp⟩ a

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem exists_allocatedPhysical_recovered_sample_read :
    ∃ (sample : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
      (read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ),
      ∀ z, allocatedReadNoise (read z) = z ∧
        (allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))) ≠ 0 →
        (canonicalCoefficientSample U b hb o (sample z) =
          affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))) ∧
        (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (sample z j) ∧
          mixedArraySupported (allocatedLayerCenters B U b S j)
            (allocatedLayerWidths B U b S j)
            (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample z j)) ∧
        (∀ (j : Fin m) (i : Fin (n j))
          (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
          allocatedReadProjection (read z) ⟨j, Sum.inr i⟩ e = (sample z j).2 i e) ∧
        ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
          ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
            coefficientDeckChartEvent U bW b hb o q event
              (affineCoefficientCoverSample U poly hm q (fun k x => (z (k,x) : ℝ))) ↔
            event (allocatedReadCoefficientChartResidues (fun i => (read z i : ZMod q)))) := by
  have hex (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
      ∃ (x : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
        (f : AllocatedActualCoefficientIndex G X I E n B → ℤ),
        allocatedReadNoise f = z ∧
        (allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))) ≠ 0 →
        (canonicalCoefficientSample U b hb o x =
          affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))) ∧
        (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (x j) ∧
          mixedArraySupported (allocatedLayerCenters B U b S j)
            (allocatedLayerWidths B U b S j)
            (allocatedLayerIntegerPMFs B U b hR hσ S j) (x j)) ∧
        (∀ (j : Fin m) (i : Fin (n j))
          (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
          allocatedReadProjection f ⟨j, Sum.inr i⟩ e = (x j).2 i e) ∧
        ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
          ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
            coefficientDeckChartEvent U bW b hb o q event
              (affineCoefficientCoverSample U poly hm q (fun k x => (z (k,x) : ℝ))) ↔
            event (allocatedReadCoefficientChartResidues (fun i => (f i : ZMod q)))) := by
    by_cases hz : allocatedCoefficientDensity B U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ))) = 0
    · refine ⟨fun _ => (0, 0),
        allocatedMixedFullArray (Sum.elim z (fun _ => 0)) (fun _ => 0) (fun _ => 0), rfl, ?_⟩
      intro h
      exact (h hz).elim
    · obtain ⟨x, hx, _⟩ := canonicalCoefficientDensity_recover_unique U b hb o
        (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
        (allocatedLayerIntegerPMFs B U b hR hσ S) hz
      have hsmall : ∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1/2 := by
        intro a
        exact (hx.2 a.1.1).1 a.1.2 a.2
      obtain ⟨f, hfnoise, hfint, hfevent⟩ := exists_allocatedCoefficient_integer_event_read
        U bW b hb o (affineSampleCoefficientArray U poly hm (fun k x => (z (k,x) : ℝ)))
        x hx.1 hsmall z
      exact ⟨x, f, hfnoise, fun _ => ⟨hx.1, hx.2, hfint, hfevent⟩⟩
  choose sample read hread using hex
  exact ⟨sample, read, hread⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

def allocatedReplaceReadNoise
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    AllocatedActualCoefficientIndex G X I E n B → ℤ :=
  Sum.elim z (fun i => read (.inr i))

omit [Fintype G] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ a, Fintype (B a)] in
@[simp] theorem allocatedReplaceReadNoise_noise
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedReadNoise (allocatedReplaceReadNoise B z read) = z := rfl

omit [Fintype G] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ a, Fintype (B a)] in
@[simp] theorem allocatedReplaceReadNoise_deck
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedReadDeck (allocatedReplaceReadNoise B z read) = allocatedReadDeck read := rfl

omit [Fintype G] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ a, Fintype (B a)] in
@[simp] theorem allocatedReplaceReadNoise_projection
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedReadProjection (allocatedReplaceReadNoise B z read) = allocatedReadProjection read := rfl

omit [Fintype G] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ a, Fintype (B a)] in
@[simp] theorem allocatedReplaceReadNoise_chart
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ) (q : ℕ) :
    allocatedReadCoefficientChartResidues
      (fun i => (allocatedReplaceReadNoise B z read i : ZMod q)) =
      allocatedReadCoefficientChartResidues (fun i => (read i : ZMod q)) := rfl

theorem exists_allocatedAnchored_recovered_sample_read (base : X → ℤ) :
    ∃ (sample : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
      (read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ),
      ∀ z, allocatedReadNoise (read z) = z ∧
        (allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U poly hm (fun k x => ((integerBaseTranslation base (k,x) + z (k,x) : ℤ) : ℝ))) ≠ 0 →
        (canonicalCoefficientSample U b hb o (sample z) =
          affineSampleCoefficientTorus U poly hm (fun k x => ((integerBaseTranslation base (k,x) + z (k,x) : ℤ) : ℝ))) ∧
        (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (sample z j) ∧
          mixedArraySupported (allocatedLayerCenters B U b S j)
            (allocatedLayerWidths B U b S j)
            (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample z j)) ∧
        (∀ (j : Fin m) (i : Fin (n j))
          (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
          allocatedReadProjection (read z) ⟨j, Sum.inr i⟩ e = (sample z j).2 i e) ∧
        ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
          ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
            coefficientDeckChartEvent U bW b hb o q event
              (affineCoefficientCoverSample U poly hm q (fun k x => ((integerBaseTranslation base (k,x) + z (k,x) : ℤ) : ℝ))) ↔
            event (allocatedReadCoefficientChartResidues (fun i => (read z i : ZMod q)))) := by
  obtain ⟨sample, read, hread⟩ := exists_allocatedPhysical_recovered_sample_read
    B U bW b hb o S hR hσ poly hm
  refine ⟨fun z => sample (integerBaseTranslation base + z),
    fun z => allocatedReplaceReadNoise B z (read (integerBaseTranslation base + z)), ?_⟩
  intro z
  refine ⟨rfl, ?_⟩
  intro hz
  exact (hread (integerBaseTranslation base + z)).2 hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
variable (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
variable (C : ℝ)

def AllocatedCenteredRecoveredSampleReadAt
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (c : ∀ j, U j) (a : X → ℤ)
    (sample : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I E n B → ℤ) : Prop :=
  ∀ z, allocatedReadNoise (read z) = z ∧
    (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center a z ≠ 0 →
      (canonicalCoefficientSample U b hb o (sample z) =
        affineSampleCoefficientTorus U (allocatedCenteredConditionalPolynomial U poly c a)
          (allocatedCenteredConditionalPolynomial_mem U poly hm c a)
          (fun k x => (z (k,x) : ℝ))) ∧
      (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (sample z j) ∧
        mixedArraySupported (allocatedLayerCenters B U b S j)
          (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample z j)) ∧
      (∀ d, |coefficientSamplerAmbientPoint U b o (sample z) d| < 1/2) ∧
      (∀ (j : Fin m) (i : Fin (n j))
        (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
        allocatedReadProjection (read z) ⟨j, Sum.inr i⟩ e = (sample z j).2 i e) ∧
      (∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
        ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
          coefficientDeckChartEvent U bW b hb o q event
            (affineCoefficientCoverSample U (allocatedCenteredConditionalPolynomial U poly c a)
              (allocatedCenteredConditionalPolynomial_mem U poly hm c a) q
              (fun k x => (z (k,x) : ℝ))) ↔
          event (allocatedReadCoefficientChartResidues (fun i => (read z i : ZMod q)))) ∧
      AllocatedPhysicalRankReadCertificate B U bW b hb o
        (allocatedCenteredConditionalPolynomial U poly c a)
        (allocatedCenteredConditionalPolynomial_mem U poly hm c a)
        inactive spatial kernel block C z (read z))

theorem exists_allocatedCentered_recovered_sample_read
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (c : ∀ j, U j)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1)))) (a : X → ℤ) :
    ∃ sample read, AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ poly hm
      inactive spatial kernel block C center c a sample read := by
  obtain ⟨sample, read, hread⟩ := exists_allocatedPhysical_recovered_sample_read B U bW b hb o S hR hσ
    (allocatedCenteredConditionalPolynomial U poly c a)
    (allocatedCenteredConditionalPolynomial_mem U poly hm c a)
  refine ⟨sample, read, ?_⟩
  intro z
  refine ⟨(hread z).1, ?_⟩
  intro hz
  have hdensity := allocatedCenteredConditionalPolynomial_density U poly hm c a B b hb o hR hσ S center hc z
  have hrec := (hread z).2 (hdensity.trans_ne hz)
  refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.1, hrec.2.2.2, ?_⟩
  · intro d
    exact (hrec.2.1 d.1.1).1 d.1.2 d.2
  · exact allocatedPhysicalRankReadCertificate_of_event_read B U bW b hb o
      (allocatedCenteredConditionalPolynomial U poly c a)
      (allocatedCenteredConditionalPolynomial_mem U poly hm c a)
      inactive spatial kernel block C z (read z) (hread z).1 hrec.2.2.2

theorem exists_allocatedCentered_recovered_sample_reads
    (c : CoefficientTorus (K := LayerSamplerVariables G I n B) U → ∀ j, U j)
    (hc : ∀ center, coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c center s.1)))) :
    ∃
      (sample : CoefficientTorus (K := LayerSamplerVariables G I n B) U → (X → ℤ) →
        (Option (LayerSamplerVariables G I n B) × X → ℤ) →
          CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
      (read : CoefficientTorus (K := LayerSamplerVariables G I n B) U → (X → ℤ) →
        (Option (LayerSamplerVariables G I n B) × X → ℤ) →
          AllocatedActualCoefficientIndex G X I E n B → ℤ),
      ∀ center a, AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ poly hm
        inactive spatial kernel block C center (c center) a (sample center a) (read center a) := by
  choose sample read hread using fun center a =>
    exists_allocatedCentered_recovered_sample_read B U bW b hb o S hR hσ poly hm
      inactive spatial kernel block C center (c center) (hc center) a
  exact ⟨sample, read, hread⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

noncomputable def allocatedAnchoredRecoveredSample (base : X → ℤ) :
    (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n :=
  Classical.choose (exists_allocatedAnchored_recovered_sample_read
    B U bW b hb o S hR hσ poly hm base)

noncomputable def allocatedAnchoredRecoveredRead (base : X → ℤ) :
    (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I E n B → ℤ :=
  Classical.choose (Classical.choose_spec (exists_allocatedAnchored_recovered_sample_read
    B U bW b hb o S hR hσ poly hm base))

theorem allocatedAnchoredRecoveredSource_spec (base : X → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedReadNoise (allocatedAnchoredRecoveredRead B U bW b hb o S hR hσ poly hm base z) = z ∧
        (allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U poly hm (fun k x => ((integerBaseTranslation base (k,x) + z (k,x) : ℤ) : ℝ))) ≠ 0 →
        (canonicalCoefficientSample U b hb o (allocatedAnchoredRecoveredSample B U bW b hb o S hR hσ poly hm base z) =
          affineSampleCoefficientTorus U poly hm (fun k x => ((integerBaseTranslation base (k,x) + z (k,x) : ℤ) : ℝ))) ∧
        (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (allocatedAnchoredRecoveredSample B U bW b hb o S hR hσ poly hm base z j) ∧
          mixedArraySupported (allocatedLayerCenters B U b S j)
            (allocatedLayerWidths B U b S j)
            (allocatedLayerIntegerPMFs B U b hR hσ S j) (allocatedAnchoredRecoveredSample B U bW b hb o S hR hσ poly hm base z j)) ∧
        (∀ (j : Fin m) (i : Fin (n j))
          (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
          allocatedReadProjection (allocatedAnchoredRecoveredRead B U bW b hb o S hR hσ poly hm base z) ⟨j, Sum.inr i⟩ e = (allocatedAnchoredRecoveredSample B U bW b hb o S hR hσ poly hm base z j).2 i e) ∧
        ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
          ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
            coefficientDeckChartEvent U bW b hb o q event
              (affineCoefficientCoverSample U poly hm q (fun k x => ((integerBaseTranslation base (k,x) + z (k,x) : ℤ) : ℝ))) ↔
            event (allocatedReadCoefficientChartResidues (fun i => (allocatedAnchoredRecoveredRead B U bW b hb o S hR hσ poly hm base z i : ZMod q)))) :=
  (Classical.choose_spec (Classical.choose_spec (exists_allocatedAnchored_recovered_sample_read
    B U bW b hb o S hR hσ poly hm base))) z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PreparedIntegerRemainder
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open VectorPolynomial
open scoped BigOperators TensorProduct

variable {X J : Type} [Fintype J] [DecidableEq J] {m : ℕ}
variable (L : RankPreparationFamily X J m)

noncomputable def integerRemainder (ip : J → MvPolynomial X ℤ)
    (β : ∀ u, (L u).Coord → MvPolynomial X ℤ) : J → MvPolynomial X ℤ :=
  ip + ∑ u, coordinateCopySum (L u).label (β u)

omit [Fintype J] in
theorem integerRemainder_degree (ip : J → MvPolynomial X ℤ)
    (hip : ∀ j, (ip j).totalDegree ≤ m) (β : ∀ u, (L u).Coord → MvPolynomial X ℤ)
    (hβ : ∀ u i, (β u i).totalDegree ≤ u.val + 1) (j : J) :
    (L.integerRemainder ip β j).totalDegree ≤ m := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le (hip j)
  rw [Finset.sum_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro u _
  exact (coordinateCopySum_polynomial_degree (L u).label (β u) (hβ u) j).trans
    (Nat.succ_le_of_lt u.isLt)

omit [Fintype J] in
theorem integerRemainder_eval (ip : J → MvPolynomial X ℤ)
    (β : ∀ u, (L u).Coord → MvPolynomial X ℤ) (x : X → ℝ) (j : J) :
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (L.integerRemainder ip β j)) =
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (ip j)) +
        ∑ u, coordinateCopySum (L u).label
          (fun i => MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β u i))) j := by
  let f : MvPolynomial X ℤ →+* ℝ :=
    (MvPolynomial.eval x).comp (MvPolynomial.map (Int.castRingHom ℝ))
  change f (ip j + (∑ u, coordinateCopySum (L u).label (β u)) j) = _
  rw [Finset.sum_apply, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  exact coordinateCopySum_map (L u).label f (β u) j

theorem integerRemainder_bound
    (P E : VectorPolynomial X ℝ (J → ℝ)) (ip : J → MvPolynomial X ℤ) (c : J → ℝ)
    (hP : P = L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + E)
    (β : ∀ u, (L u).Coord → MvPolynomial X ℤ) (center : ∀ u, (L u).Coord → ℝ)
    (ε : Fin m → ℝ) (hε : ∀ u, 0 ≤ ε u) {δ : ℝ} (Ω : Set (X → ℝ))
    (hsmall : ∀ x ∈ Ω, ∀ u i, |eval x (L u).poly i - center u i -
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β u i))| ≤ ε u)
    (herr : ∀ x ∈ Ω, ∀ j, |eval x E j| ≤ δ) :
    ∀ x ∈ Ω, ∀ j,
      |eval x P j - MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom ℝ) (L.integerRemainder ip β j)) -
        (c j + ∑ u, coordinateCopySum (L u).label (center u) j)| ≤
          (∑ u, (Fintype.card (L u).Coord : ℝ) * ε u) + δ := by
  intro x hx j
  let r : ∀ u, (L u).Coord → ℝ := fun u i => eval x (L u).poly i - center u i -
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β u i))
  have heq : eval x P j - MvPolynomial.eval x
      (MvPolynomial.map (Int.castRingHom ℝ) (L.integerRemainder ip β j)) -
      (c j + ∑ u, coordinateCopySum (L u).label (center u) j) =
      (∑ u, coordinateCopySum (L u).label (r u) j) + eval x E j := by
    rw [hP, map_add, map_add, map_add, polynomial_eval, integerCoordinates_eval_real,
      integerRemainder_eval]
    simp only [Pi.add_apply, eval_tmul, map_one, one_smul]
    have hr (u) : r u = eval x (L u).poly - center u -
        (fun i => MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β u i))) := rfl
    simp only [hr, map_sub, Pi.sub_apply, Finset.sum_sub_distrib, value,
      RankPreparationLayer.value, Finset.sum_apply]
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (herr x hx j)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro u _
  exact coordinateCopySum_abs_le (L u).label (hε u) (hsmall x hx u) j

theorem integerRemainder_oscillation
    (P E : VectorPolynomial X ℝ (J → ℝ)) (ip : J → MvPolynomial X ℤ) (c : J → ℝ)
    (hP : P = L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + E)
    (β : ∀ u, (L u).Coord → MvPolynomial X ℤ) (center : ∀ u, (L u).Coord → ℝ)
    (ε : Fin m → ℝ) (hε : ∀ u, 0 ≤ ε u) {δ : ℝ} (hδ : 0 ≤ δ) (Ω : Set (X → ℝ))
    (hsmall : ∀ x ∈ Ω, ∀ u i, |eval x (L u).poly i - center u i -
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β u i))| ≤ ε u)
    (herr : ∀ x ∈ Ω, ∀ j, |eval x E j| ≤ δ) (x₀ : X → ℝ) (hx₀ : x₀ ∈ Ω) :
    ∀ x ∈ Ω,
      ‖(eval x P - fun j => MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom ℝ) (L.integerRemainder ip β j))) -
        (eval x₀ P - fun j => MvPolynomial.eval x₀
          (MvPolynomial.map (Int.castRingHom ℝ) (L.integerRemainder ip β j)))‖ ≤
            2 * ((∑ u, (Fintype.card (L u).Coord : ℝ) * ε u) + δ) := by
  intro x hx
  have hsum : 0 ≤ ∑ u, (Fintype.card (L u).Coord : ℝ) * ε u :=
    Finset.sum_nonneg (fun u _ => mul_nonneg (Nat.cast_nonneg _) (hε u))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs]
  let a := c j + ∑ u, coordinateCopySum (L u).label (center u) j
  have hxBound := L.integerRemainder_bound P E ip c hP β center ε hε Ω hsmall herr x hx j
  have h₀Bound := L.integerRemainder_bound P E ip c hP β center ε hε Ω hsmall herr x₀ hx₀ j
  have heq : ((eval x P - fun j => MvPolynomial.eval x
      (MvPolynomial.map (Int.castRingHom ℝ) (L.integerRemainder ip β j))) -
      (eval x₀ P - fun j => MvPolynomial.eval x₀
      (MvPolynomial.map (Int.castRingHom ℝ) (L.integerRemainder ip β j)))) j =
      (eval x P j - MvPolynomial.eval x
      (MvPolynomial.map (Int.castRingHom ℝ) (L.integerRemainder ip β j)) - a) -
      (eval x₀ P j - MvPolynomial.eval x₀
      (MvPolynomial.map (Int.castRingHom ℝ) (L.integerRemainder ip β j)) - a) := by
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

end Erdos3.RankPreparationFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedActualCRTRationalMarginal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "law" => principalTupleWeights (α := Empty) B degree sides hSides

variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance actualCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩

theorem allocatedActual_crtRationalForecast_tsum_marginal
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hp : ∀ l, (primes l).Prime) (hinj : Function.Injective primes)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (origin : ∀ l, Long → ZMod (primes l ^ exponent l))
    {q : ℕ} [NeZero q] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      (Out → ZMod q) → ℂ) :
    let poly := allocatedForecastPolynomial short base noise deck projection
    (∑' z, 𝔼 b : Out → ZMod N,
      ((rationalInactiveForecast (law)
        (fun _ => crtPolynomialInputLaw primes exponent (fun _ => 0) hcoprime origin)
        (forecastInactiveFixedOutput B U basis S selected c x)
        (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
        N gridVolume z b / gridVolume : ℝ) : ℂ) *
          test z (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
        𝔼 t : Long → ZMod q,
          test (forecastInactiveShortGrid B U basis S selected c u)
            (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
              (Sum.elim t (fun k => (allocatedShortPrincipalRaw B U basis S u k : ZMod q)))
              (poly o))) := by
  intro poly
  have hcrt := rationalInactivePolynomialForecast_unrestrictedCRT_tsum_marginal (law)
    (forecastInactiveFixedOutput B U basis S selected c x) primes exponent hp hinj hcoprime origin
    poly (fun v k => (v k.1 k.2 : ℤ)) hq hV test
  have huniform := rationalInactivePolynomialForecast_tsum_marginal (law)
    (forecastInactiveFixedOutput B U basis S selected c x) poly
    (fun v k => (v k.1 k.2 : ℤ)) hq hV test
  exact hcrt.trans (huniform.symm.trans
    (allocatedActual_rationalForecast_tsum_marginal B U basis S hR hσ selected hsmall c hc x
      base noise deck projection hq hV test))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedCenteredBadPrimeSurrogate
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable (inactive : LayerSamplerAxis I n → Prop) (rankC : ℝ)

private theorem singleton_prime_neZero (p : ℕ) [NeZero p] (r : ({p} : Finset ℕ)) : NeZero r.val := by
  have hr : r.val = p := Finset.mem_singleton.mp r.property
  rw [hr]
  infer_instance

private theorem singleton_prime_power_dvd (p a : ℕ) (r : ({p} : Finset ℕ)) : r.val ^ a ∣ p ^ a := by
  have hr : r.val = p := Finset.mem_singleton.mp r.property
  simp only [hr, dvd_refl]

def allocatedPhysicalPrimePowerEvent
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) (p a : ℕ) [NeZero p] : Prop :=
  letI : ∀ r : ({p} : Finset ℕ), NeZero r.val := singleton_prime_neZero p
  coefficientDeckChartEvent U bW b hb o (p ^ a)
    (allocatedChartResiduePrimePowerWitness inactive rankC {p} (fun _ => a) (p ^ a)
      (singleton_prime_power_dvd p a) (fun v => (z v : ZMod (p ^ a))))
    (affineCoefficientCoverSample U poly hm (p ^ a) (fun k x => (z (k,x) : ℝ)))

variable {L : ℕ} (spatial : Fin L ↪ G)
variable (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)

theorem AllocatedPhysicalRankReadCertificate.primePowerEvent_iff
    {z : Option (LayerSamplerVariables G I n B) × X → ℤ}
    {f : AllocatedActualCoefficientIndex G X I E n B → ℤ}
    (hf : AllocatedPhysicalRankReadCertificate B U bW b hb o poly hm inactive spatial kernel block rankC z f)
    (p a : ℕ) [NeZero p] :
    allocatedPhysicalPrimePowerEvent B U bW b hb o poly hm inactive rankC z p a ↔
      allocatedActualModulusBad inactive spatial kernel block rankC (p ^ a) f := by
  have hpa : 0 < p ^ a := pow_pos (NeZero.pos p) a
  have he := hf {p} (singleton_prime_neZero p) (fun _ => a) (p ^ a) hpa
    (singleton_prime_power_dvd p a)
  refine he.trans ?_
  constructor
  · intro h
    exact h ⟨p, Finset.mem_singleton_self p⟩
  · intro h r
    have hr : r.val = p := Finset.mem_singleton.mp r.property
    rcases r with ⟨r, hrmem⟩
    have hrp : r = p := Finset.mem_singleton.mp hrmem
    subst r
    exact h

variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem allocatedPhysicalPrimePowerEvent_center_measurableSet
    {T : Type*} [MeasurableSpace T] (c : T → ∀ j, U j) (hc : Measurable c)
    (base : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (p a : ℕ) [NeZero p] :
    MeasurableSet {center | allocatedPhysicalPrimePowerEvent B U bW b hb o
      (fun j => translate (fun x => (base x : ℝ)) (subtractConstant (c center j).val (poly j)))
      (fun j => coefficients_translate_mem (U j) (fun x => (base x : ℝ)) _
        (coefficients_subtractConstant_mem (U j) (c center j) (poly j) (hm j)))
      inactive rankC z p a} := by
  unfold allocatedPhysicalPrimePowerEvent
  exact coefficientDeckChartEvent_center_measurableSet U bW b hb o poly hm c hc base z (p ^ a) _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedLayerFreezing
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial

namespace PolynomialPatch.LowestLayerModel

variable {σ : Type*} {s D E h : ℕ} {A : PolynomialPatch σ s (D + E)}
    (L : A.LowestLayerModel h)

theorem residualMatrix_lower : (1 - L.matrix).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  simp [Matrix.sub_apply, Matrix.one_apply_ne hij.ne, L.strict i j hij.le]

theorem residualMatrix_diag (i : Fin D) : (1 - L.matrix) i i = 1 := by
  simp [Matrix.sub_apply, L.strict i i le_rfl]

noncomputable def integerChange : Matrix (Fin D) (Fin D) ℤ :=
  triangularReductionMatrix (1 - L.matrix)

theorem integerChange_det : L.integerChange.det = 1 :=
  triangularReductionMatrix_det (1 - L.matrix)

noncomputable def normalizedOrigin : Fin D → MvPolynomial σ ℝ :=
  polynomialMatrixAction (L.integerChange⁻¹.map (Int.castRingHom ℝ)) L.origin

theorem normalizedOrigin_degree (i : Fin D) :
    L.normalizedOrigin i ∈ weightedSupportLE (fun _ : σ => 1) h :=
  polynomialMatrixAction_degree _ L.origin L.degree i

theorem normalizedOrigin_residual (t : σ → ℝ) (y : Fin D → ℝ) :
    (1 - L.matrix).mulVec ((fun i => aeval t (L.origin i)) -
      (L.integerChange.map (Int.castRingHom ℝ)).mulVec y) =
      (reducedTriangularMatrix (1 - L.matrix)).mulVec
        ((fun i => aeval t (L.normalizedOrigin i)) - y) := by
  have hU : IsUnit L.integerChange.det := by rw [L.integerChange_det]; exact isUnit_one
  simpa only [normalizedOrigin, polynomialMatrixAction_eval, integerChange,
    reducedTriangularMatrix] using real_basis_change_residual (1 - L.matrix)
      L.integerChange hU (fun i => aeval t (L.origin i)) y

theorem exists_freeze_normalized (U : Set (σ → ℝ))
    (J : Fin D → MvPolynomial σ ℝ) (v : (σ → ℝ) → Fin D → ℤ)
    (hJ : ∀ i, J i ∈ weightedSupportLE (fun _ : σ => 1) h)
    (hint : ∀ t ∈ U, ∀ i, aeval t (J i) = (v t i : ℝ))
    (t₀ : σ → ℝ) (ht₀ : t₀ ∈ U) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots t₀).residual bref) ≠ 0)
    {ε : ℝ} (hε : (D : ℝ) * ε < 1 / 12)
    (hosc : ∀ t ∈ U, ‖(fun i => aeval t (L.normalizedOrigin i) - aeval t (J i)) -
      (fun i => aeval t₀ (L.normalizedOrigin i) - aeval t₀ (J i))‖ ≤ ε) :
    ∃ F : PolynomialPatch σ s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ t ∈ U, dist (A.value t) (F.value t) ≤ A.kernel.lip * ((D : ℝ) * ε) := by
  let I := polynomialMatrixAction (L.integerChange.map (Int.castRingHom ℝ)) J
  let w (t : σ → ℝ) := L.integerChange.mulVec (v t)
  have hI : ∀ i, I i ∈ weightedSupportLE (fun _ : σ => 1) h :=
    polynomialMatrixAction_degree _ J hJ
  have hIeval : ∀ t ∈ U, ∀ i, aeval t (I i) = (w t i : ℝ) := by
    intro t ht i
    have heval := congrFun (polynomialMatrixAction_eval
      (L.integerChange.map (Int.castRingHom ℝ)) J t) i
    change aeval t (I i) = _ at heval
    rw [heval]
    simp only [hint t ht]
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) L.integerChange (v t) i).symm
  have hres (t : σ → ℝ) :
      (1 - L.matrix).mulVec (fun i => aeval t (L.origin i) - aeval t (I i)) =
        (reducedTriangularMatrix (1 - L.matrix)).mulVec
          (fun i => aeval t (L.normalizedOrigin i) - aeval t (J i)) := by
    change (1 - L.matrix).mulVec ((fun i => aeval t (L.origin i)) -
      (fun i => aeval t (polynomialMatrixAction _ J i))) = _
    rw [polynomialMatrixAction_eval]
    exact L.normalizedOrigin_residual t (fun i => aeval t (J i))
  apply L.exists_freeze A U I w hI hIeval t₀ ht₀ bref href hε
  intro t ht
  rw [Matrix.mulVec_sub, hres t, hres t₀, ← dist_eq_norm]
  have hbound := (bounded_matrix_mulVec_lipschitz
    (reducedTriangularMatrix (1 - L.matrix))
    (reducedTriangularMatrix_bound (1 - L.matrix) L.residualMatrix_lower
      L.residualMatrix_diag)).dist_le_mul
        (fun i => aeval t (L.normalizedOrigin i) - aeval t (J i))
        (fun i => aeval t₀ (L.normalizedOrigin i) - aeval t₀ (J i))
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using hosc t ht) (Nat.cast_nonneg D))

end PolynomialPatch.LowestLayerModel
end Erdos3

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {σ τ : Type*} {s D E h : ℕ} {A : PolynomialPatch σ s (D + E)}

noncomputable def reparam (L : A.LowestLayerModel h)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) :
    (A.reparam f hf).LowestLayerModel h where
  matrix := L.matrix
  strict := L.strict
  origin i := aeval f (L.origin i)
  degree i := weightedSupportLE_aeval (fun _ : σ => 1) (fun _ : τ => 1) f hf (L.degree i)
  weights := L.weights
  form_eq t := by
    change ((A.form.reparam f hf).slots t).takePrefix = _
    rw [PolynomialSlots.reparam_slots, L.form_eq]
    simp only [MvPolynomial.comp_aeval_apply]

theorem reparam_normalizedOrigin (L : A.LowestLayerModel h)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (i : Fin D) :
    (L.reparam f hf).normalizedOrigin i = aeval f (L.normalizedOrigin i) := by
  simp [normalizedOrigin, polynomialMatrixAction, reparam, integerChange]

noncomputable def onAffineLine (L : A.LowestLayerModel h) (a q : σ → ℝ) :
    (A.onAffineLine a q).LowestLayerModel h :=
  L.reparam (PolynomialPatch.affineLineParameters a q) (PolynomialPatch.affineLineParameters_degree a q)

theorem onAffineLine_normalizedOrigin_eval (L : A.LowestLayerModel h)
    (a q : σ → ℝ) (n : ℝ) (i : Fin D) :
    aeval (fun _ : Unit => n) ((L.onAffineLine a q).normalizedOrigin i) =
      aeval (fun j => a j + q j * n) (L.normalizedOrigin i) := by
  change aeval (fun _ : Unit => n) ((L.reparam _ _).normalizedOrigin i) = _
  rw [reparam_normalizedOrigin, MvPolynomial.comp_aeval_apply]
  have hargs : (fun j => aeval (fun _ : Unit => n) (PolynomialPatch.affineLineParameters a q j)) =
      (fun j => a j + q j * n) := by
    funext j
    simp [PolynomialPatch.affineLineParameters, MvPolynomial.aeval_eq_eval]
  rw [hargs]

end Erdos3.PolynomialPatch.LowestLayerModel

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped NNReal

def PatchKernel.zeroWithLip (d : ℕ) (L : ℝ≥0) : PatchKernel d where
  value _ := 0
  nonneg _ := le_rfl
  le_one _ := zero_le_one
  support _ h := (h rfl).elim
  lip := L
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_self]
    exact mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y))

namespace PolynomialPatch.LowestLayerModel

variable {s D E h : ℕ} {A : PolynomialPatch Unit s (D + E)}

theorem exists_freeze_normalized_cell_at (L : A.LowestLayerModel h)
    (g : ℕ → Fin D → ℤ) (z : Fin D → ℝ) {N n₀ : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : (2 : ℝ) ^ (h + 1) * δ < 1)
    (hfreeze : (D : ℝ) * (2 * δ) < 1 / 12)
    (hcell : ∀ n < N, ∀ i,
      ‖aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) - g n i - z i‖ ≤ δ)
    (hn₀ : n₀ < N) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots (fun _ => (n₀ : ℝ))).residual bref) ≠ 0) :
    ∃ F : PolynomialPatch Unit s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ n < N, dist (A.value (fun _ => (n : ℝ))) (F.value (fun _ => (n : ℝ))) ≤
        A.kernel.lip * ((D : ℝ) * (2 * δ)) := by
  have hlift (i : Fin D) := exists_singleParameter_integer_lift
    (L.normalizedOrigin i - C (z i)) (fun n => g n i)
    ((weightedSupportLE _ _).sub_mem (L.normalizedOrigin_degree i)
      (weightedSupportLE_C _ _ _)) hsmall
    (show ∀ n < N, ‖(g n i : ℝ) - aeval (fun _ : Unit => (n : ℝ))
        (L.normalizedOrigin i - C (z i))‖ ≤ δ from by
      intro n hn
      simp only [map_sub, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rw [show (g n i : ℝ) - (aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) - z i) =
        -(aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) - g n i - z i) by ring,
        norm_neg]
      exact hcell n hn i)
  choose J hJ hJint hJeq hJclose using hlift
  let U : Set (Unit → ℝ) := {t | ∃ n < N, t = fun _ : Unit => (n : ℝ)}
  let v (t : Unit → ℝ) := g ⌊t ()⌋₊
  have hint : ∀ t ∈ U, ∀ i, aeval t (J i) = (v t i : ℝ) := by
    rintro t ⟨n, hn, rfl⟩ i
    simpa only [v, Nat.floor_natCast] using hJeq i n hn
  have hdist (n : ℕ) (hn : n < N) :
      dist (fun i => aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) -
        aeval (fun _ : Unit => (n : ℝ)) (J i)) z ≤ δ := by
    apply (dist_pi_le_iff hδ).mpr
    intro i
    rw [hJeq i n hn]
    simpa only [dist_eq_norm] using hcell n hn i
  have hosc : ∀ t ∈ U,
      ‖(fun i => aeval t (L.normalizedOrigin i) - aeval t (J i)) -
        (fun i => aeval (fun _ : Unit => (n₀ : ℝ)) (L.normalizedOrigin i) -
          aeval (fun _ : Unit => (n₀ : ℝ)) (J i))‖ ≤ 2 * δ := by
    rintro t ⟨n, hn, rfl⟩
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (fun i => aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) -
            aeval (fun _ : Unit => (n : ℝ)) (J i)) z +
          dist z (fun i => aeval (fun _ : Unit => (n₀ : ℝ)) (L.normalizedOrigin i) -
            aeval (fun _ : Unit => (n₀ : ℝ)) (J i)) := dist_triangle _ _ _
      _ ≤ δ + δ := add_le_add (hdist n hn) (by simpa only [dist_comm] using hdist n₀ hn₀)
      _ = 2 * δ := by ring
  obtain ⟨F, hF, hweights, herror⟩ := L.exists_freeze_normalized U J v hJ hint
    (fun _ => (n₀ : ℝ)) ⟨n₀, hn₀, rfl⟩ bref href hfreeze hosc
  exact ⟨F, hF, hweights, fun n hn => herror (fun _ => (n : ℝ)) ⟨n, hn, rfl⟩⟩

theorem exists_freeze_normalized_cell (L : A.LowestLayerModel h)
    (g : ℕ → Fin D → ℤ) (z : Fin D → ℝ) {N : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : (2 : ℝ) ^ (h + 1) * δ < 1)
    (hfreeze : (D : ℝ) * (2 * δ) < 1 / 12)
    (hcell : ∀ n < N, ∀ i,
      ‖aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) - g n i - z i‖ ≤ δ) :
    ∃ F : PolynomialPatch Unit s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ n < N, dist (A.value (fun _ => (n : ℝ))) (F.value (fun _ => (n : ℝ))) ≤
        A.kernel.lip * ((D : ℝ) * (2 * δ)) := by
  by_cases hex : ∃ n < N, ∃ b : Fin (D + E) → ℤ,
      A.kernel.value ((A.form.slots (fun _ => (n : ℝ))).residual b) ≠ 0
  · obtain ⟨n, hn, b, hb⟩ := hex
    exact L.exists_freeze_normalized_cell_at g z hδ hsmall hfreeze hcell hn b hb
  · let base := A.freezePrefix (fun _ : Fin D => (0 : MvPolynomial Unit ℝ))
      (fun _ => (weightedSupportLE _ _).zero_mem) (0 : Fin D → ℝ)
    let F : PolynomialPatch Unit s E := { base with kernel := PatchKernel.zeroWithLip E A.kernel.lip }
    have hF (t : Unit → ℝ) : F.value t = 0 := by
      apply (F.form.slots t).patchValue_eq_zero F.kernel
      intro b
      rfl
    have hA (n : ℕ) (hn : n < N) : A.value (fun _ => (n : ℝ)) = 0 := by
      apply (A.form.slots (fun _ => (n : ℝ))).patchValue_eq_zero A.kernel
      intro b
      exact not_ne_iff.mp (fun hb => hex ⟨n, hn, b, hb⟩)
    refine ⟨F, rfl, (fun _ => rfl), ?_⟩
    intro n hn
    rw [hA n hn, hF, dist_self]
    positivity

end PolynomialPatch.LowestLayerModel
end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial

theorem PolynomialCoordinatePartitionBound.freeze_layer {h p : ℕ} {K : ℝ}
    (hpartition : PolynomialCoordinatePartitionBound.{0} h K p)
    {s D E N H : ℕ} (A : PolynomialPatch Unit s (D + E)) (L : A.LowestLayerModel h)
    (hH : 0 < H) (hscale : K * ((D : ℝ) + 1) ≤ H)
    (hsize : H ^ (p * (D + 1) ^ (2 * h)) ≤ N)
    (hsmall : (2 : ℝ) ^ (h + 1) * ((h : ℝ) / H) < 1)
    (hfreeze : (D : ℝ) * (2 * ((h : ℝ) / H)) < 1 / 12) :
    ∃ (Q : FiniteProgressionPartition N) (F : Q.Label → PolynomialPatch Unit s E),
      Fintype.card Q.Label * H ≤ 2 ^ h * N ∧
      ∀ i, (F i).kernel.lip = A.kernel.lip ∧
        (∀ j, (F i).weight j = A.weight (j.natAdd D)) ∧
        ∀ n < Q.length i,
          dist (A.value (fun _ => ((Q.start i + Q.step i * n : ℕ) : ℝ)))
            ((F i).value (fun _ => (n : ℝ))) ≤ A.kernel.lip * ((D : ℝ) * (2 * ((h : ℝ) / H))) := by
  let P := fun i => MvPolynomial.uniqueAlgEquiv ℝ Unit (L.normalizedOrigin i)
  have hP : ∀ i, (P i).natDegree ≤ h := fun i => singleParameter_natDegree_le (L.normalizedOrigin_degree i)
  obtain ⟨Q, z, m, hcount, herror⟩ := hpartition (Fin D) P hP N H hH
    (by simpa only [Fintype.card_fin] using hscale) (by simpa only [Fintype.card_fin] using hsize)
  have hcell (i : Q.Label) :
      ∃ F : PolynomialPatch Unit s E, F.kernel.lip = A.kernel.lip ∧
        (∀ j, F.weight j = A.weight (j.natAdd D)) ∧
        ∀ n < Q.length i,
          dist (A.value (fun _ => ((Q.start i + Q.step i * n : ℕ) : ℝ)))
            (F.value (fun _ => (n : ℝ))) ≤ A.kernel.lip * ((D : ℝ) * (2 * ((h : ℝ) / H))) := by
    let L' := L.onAffineLine (fun _ => (Q.start i : ℝ)) (fun _ => (Q.step i : ℝ))
    have hclose : ∀ n < Q.length i, ∀ j,
        ‖aeval (fun _ : Unit => (n : ℝ)) (L'.normalizedOrigin j) - m i n j - z i j‖ ≤ (h : ℝ) / H := by
      intro n hn j
      change ‖aeval (fun _ : Unit => (n : ℝ))
        ((L.onAffineLine _ _).normalizedOrigin j) - m i n j - z i j‖ ≤ _
      rw [PolynomialPatch.LowestLayerModel.onAffineLine_normalizedOrigin_eval]
      have he := herror i n hn j
      simpa only [P, singleParameter_eval, Nat.cast_add, Nat.cast_mul, Real.norm_eq_abs] using he
    obtain ⟨F, hFlip, hFweights, hFerr⟩ := L'.exists_freeze_normalized_cell (m i) (z i)
      (by positivity : 0 ≤ (h : ℝ) / H) hsmall hfreeze hclose
    refine ⟨F, hFlip, hFweights, ?_⟩
    intro n hn
    have he := hFerr n hn
    rw [PolynomialPatch.onAffineLine_value] at he
    change dist (A.value _) (F.value _) ≤ A.kernel.lip * _ at he
    simpa only [Nat.cast_add, Nat.cast_mul] using he
  choose F hFlip hFweights hFerr using hcell
  exact ⟨Q, F, hcount, fun i => ⟨hFlip i, hFweights i, hFerr i⟩⟩

theorem exists_normalized_layer_partition (h : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧
      ∀ (s D E N H : ℕ) (A : PolynomialPatch Unit s (D + E)) (_L : A.LowestLayerModel h),
        0 < H → K * ((D : ℝ) + 1) ≤ H → H ^ (p * (D + 1) ^ (2 * h)) ≤ N →
        (2 : ℝ) ^ (h + 1) * ((h : ℝ) / H) < 1 →
        (D : ℝ) * (2 * ((h : ℝ) / H)) < 1 / 12 →
        ∃ (Q : FiniteProgressionPartition N) (F : Q.Label → PolynomialPatch Unit s E),
          Fintype.card Q.Label * H ≤ 2 ^ h * N ∧
          ∀ i, (F i).kernel.lip = A.kernel.lip ∧
            (∀ j, (F i).weight j = A.weight (j.natAdd D)) ∧
            ∀ n < Q.length i,
              dist (A.value (fun _ => ((Q.start i + Q.step i * n : ℕ) : ℝ)))
                ((F i).value (fun _ => (n : ℝ))) ≤ A.kernel.lip * ((D : ℝ) * (2 * ((h : ℝ) / H))) := by
  obtain ⟨K, p, hK, hp, hpartition⟩ := exists_polynomial_coordinate_partition_bound.{0} h
  exact ⟨K, p, hK, hp, fun s D E N H A L hH hscale hsize hsmall hfreeze =>
    hpartition.freeze_layer A L hH hscale hsize hsmall hfreeze⟩

end Erdos3

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel

open VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators TensorProduct

variable {X : Type} {s D E m : ℕ} {A : PolynomialPatch X s (D + E)}

theorem exists_freeze_prepared (F : A.LowestLayerModel m)
    (L : RankPreparationFamily X (Fin D) m)
    (ip : Fin D → MvPolynomial X ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c : Fin D → ℝ) (err : VectorPolynomial X ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + err)
    (β : ∀ u, (L u).Coord → MvPolynomial X ℤ)
    (hβ : ∀ u i, (β u i).totalDegree ≤ u.val + 1)
    (center : ∀ u, (L u).Coord → ℝ) (ε : Fin m → ℝ) (hε : ∀ u, 0 ≤ ε u)
    {δ : ℝ} (hδ : 0 ≤ δ) (Ω : Set (X → ℝ))
    (hinteger : ∀ x ∈ Ω, ∃ z : X → ℤ, x = fun i => (z i : ℝ))
    (hsmall : ∀ x ∈ Ω, ∀ u i, |VectorPolynomial.eval x (L u).poly i - center u i -
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β u i))| ≤ ε u)
    (herr : ∀ x ∈ Ω, ∀ i, |VectorPolynomial.eval x err i| ≤ δ)
    (x₀ : X → ℝ) (hx₀ : x₀ ∈ Ω) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots x₀).residual bref) ≠ 0)
    (hbudget : (D : ℝ) * (2 * ((∑ u, (Fintype.card (L u).Coord : ℝ) * ε u) + δ)) < 1 / 12) :
    ∃ A' : PolynomialPatch X s E,
      A'.kernel.lip = A.kernel.lip ∧
      (∀ i, A'.weight i = A.weight (i.natAdd D)) ∧
      ∀ x ∈ Ω, dist (A.value x) (A'.value x) ≤
        A.kernel.lip * ((D : ℝ) * (2 * ((∑ u, (Fintype.card (L u).Coord : ℝ) * ε u) + δ))) := by
  let Γ := L.integerRemainder ip β
  let J : Fin D → MvPolynomial X ℝ := fun i => MvPolynomial.map (Int.castRingHom ℝ) (Γ i)
  let z : (X → ℝ) → Fin D → ℤ := fun x i => MvPolynomial.eval (fun v => ⌊x v⌋) (Γ i)
  have hJ : ∀ i, J i ∈ weightedSupportLE (fun _ : X => 1) m := by
    intro i
    apply (mem_weightedSupportLE_iff _ _ _).mpr
    change (J i).weightedTotalDegree 1 ≤ m
    rw [MvPolynomial.weightedTotalDegree_one]
    have hmap : (J i).totalDegree ≤ (Γ i).totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    exact hmap.trans (L.integerRemainder_degree ip hip β hβ i)
  have hint : ∀ x ∈ Ω, ∀ i, aeval x (J i) = (z x i : ℝ) := by
    intro x hx i
    obtain ⟨v, rfl⟩ := hinteger x hx
    simp only [J, z, Int.floor_intCast, MvPolynomial.aeval_eq_eval]
    exact (MvPolynomial.map_eval (Int.castRingHom ℝ) v (Γ i)).symm
  apply F.exists_freeze_normalized Ω J z hJ hint x₀ hx₀ bref href hbudget
  have heval (x : X → ℝ) :
      VectorPolynomial.eval x (VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin) =
        fun i => aeval x (F.normalizedOrigin i) := by
    have he : eval₂ (R := ℝ) x (VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin) =
        VectorPolynomial.eval x (VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin) := by
      simpa using (eval₂_algebraMap (S := ℝ) x
        (VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin))
    rw [← he, eval₂_ofCoordinates, Pi.basisFun_equivFun]
    rfl
  intro x hx
  have hosc := L.integerRemainder_oscillation
    (VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin) err ip c hprepare
    β center ε hε hδ Ω hsmall herr x₀ hx₀ x hx
  simpa only [heval, J, Γ, Pi.sub_def, MvPolynomial.aeval_eq_eval] using hosc

end Erdos3.PolynomialPatch.LowestLayerModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedPolynomialPullback
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators TensorProduct

namespace VectorPolynomial

theorem ofCoordinates_eq_sum_tmul {X J V : Type*} [Fintype J]
    [AddCommGroup V] [Module ℝ V] (e : Module.Basis J ℝ V)
    (p : J → MvPolynomial X ℝ) :
    ofCoordinates (R := ℝ) e p = ∑ j, p j ⊗ₜ[ℝ] e j := by
  apply coefficients.injective
  ext α
  simp only [coefficients_ofCoordinates, map_sum, Finsupp.finsetSum_apply, coefficients_tmul]

theorem substitute_ofCoordinates {X Y J V : Type*} [Fintype J]
    [AddCommGroup V] [Module ℝ V] (f : X → MvPolynomial Y ℝ)
    (e : Module.Basis J ℝ V) (p : J → MvPolynomial X ℝ) :
    substitute f (ofCoordinates (R := ℝ) e p) =
      ofCoordinates e (fun j => MvPolynomial.aeval f (p j)) := by
  simp only [ofCoordinates_eq_sum_tmul, map_sum, substitute_tmul]

theorem substitute_integerCoordinates {X Y J : Type*} [Fintype J]
    (f : X → MvPolynomial Y ℤ) (ip : J → MvPolynomial X ℤ) :
    substitute (fun i => MvPolynomial.map (Int.castRingHom ℝ) (f i)) (integerCoordinates ip) =
      integerCoordinates (fun j => MvPolynomial.aeval f (ip j)) := by
  rw [integerCoordinates, substitute_ofCoordinates, integerCoordinates]
  congr 1
  funext j
  exact (MvPolynomial.map_bind₁ (Int.castRingHom ℝ) f (ip j)).symm

end VectorPolynomial

namespace RankPreparationLayer

variable {X Y J : Type}

noncomputable def pullback (L : RankPreparationLayer X J) (f : X → MvPolynomial Y ℝ) :
    RankPreparationLayer Y J where
  Coord := L.Coord
  Column := L.Column
  Row := L.Row
  coordFinite := L.coordFinite
  columnFinite := L.columnFinite
  rowFinite := L.rowFinite
  label := L.label
  basis := L.basis
  rows := L.rows
  poly := substitute f L.poly

@[simp] theorem pullback_space (L : RankPreparationLayer X J) (f : X → MvPolynomial Y ℝ) :
    (L.pullback f).space = L.space := rfl

@[simp] theorem pullback_rank (L : RankPreparationLayer X J) (f : X → MvPolynomial Y ℝ) :
    (L.pullback f).rank = L.rank := rfl

theorem Valid.pullback {L : RankPreparationLayer X J} {d H R : ℕ}
    (hL : L.Valid d H R) (f : X → MvPolynomial Y ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (L.pullback f).Valid d H R :=
  ⟨degreeLE_substitute_affine f hf L.poly hL.1,
    coefficients_substitute_mem L.space f L.poly hL.2.1, hL.2.2⟩

end RankPreparationLayer

namespace RankPreparationFamily

variable {X Y J : Type} {m : ℕ}

noncomputable def pullback (L : RankPreparationFamily X J m) (f : X → MvPolynomial Y ℝ) :
    RankPreparationFamily Y J m := fun u => (L u).pullback f

theorem pullback_polynomial [DecidableEq J] (L : RankPreparationFamily X J m)
    (f : X → MvPolynomial Y ℝ) : (L.pullback f).polynomial = substitute f L.polynomial := by
  simp only [polynomial, map_sum, ← map_substitute]
  rfl

theorem pullback_identity [Fintype J] [DecidableEq J] (L : RankPreparationFamily X J m)
    (P E : VectorPolynomial X ℝ (J → ℝ)) (ip : J → MvPolynomial X ℤ) (c : J → ℝ)
    (hP : P = L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + E)
    (f : X → MvPolynomial Y ℤ) :
    let fr := fun i => MvPolynomial.map (Int.castRingHom ℝ) (f i)
    substitute fr P = (L.pullback fr).polynomial +
      integerCoordinates (fun j => MvPolynomial.aeval f (ip j)) + (1 ⊗ₜ[ℝ] c) + substitute fr E := by
  intro fr
  rw [hP, map_add, map_add, map_add, ← pullback_polynomial,
    substitute_integerCoordinates, substitute_tmul, map_one]

end RankPreparationFamily
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineFixedPathRationalReference
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {L V Short Out : Type*} [Fintype L] [Fintype V]
  [Fintype Out] [DecidableEq Out]

local instance arbitraryStepForecastModulusNeZero (p e : L → ℕ) [∀ l, NeZero (p l)] :
    NeZero (∏ l, p l ^ e l) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩

theorem rationalInactivePolynomialForecast_arbitraryStepCRT_tsum_marginal
    {I Z : Type*} [Fintype I]
    (inactive : FiniteProbabilityWeights I) (gridPoint : I → Z)
    (p e : L → ℕ) [∀ l, NeZero (p l)] (step : ℕ)
    (hp : ∀ l, (p l).Prime) (hstep : step ≠ 0)
    (hcoprime : Pairwise (fun l k => (p l ^ e l).Coprime (p k ^ e k)))
    (cLong : V → ℤ)
    (poly : Out → MvPolynomial (V ⊕ Short) ℤ) (inactiveCoord : I → Short → ℤ)
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ e l)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (test : Z → (Out → ZMod q) → ℂ) :
    (∑' z, 𝔼 b : Out → ZMod (∏ l, p l ^ e l),
      ((rationalInactiveForecast inactive
        (fun _ => crtPolynomialInputLaw p e (fun l => padicValNat (p l) step) hcoprime
          (fun l v => (cLong v : ZMod (p l ^ e l)))) gridPoint
        (fun i => integerLongPolynomialOutput poly (inactiveCoord i) (∏ l, p l ^ e l))
        (∏ l, p l ^ e l) gridVolume z b / gridVolume : ℝ) : ℂ) *
          test z (fun j => ZMod.castHom hdiv (ZMod q) (b j))) =
      inactive.complexMean (fun i =>
        (FiniteProbabilityWeights.uniform (V → ZMod q)).complexMean (fun r =>
          test (gridPoint i) (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
            (Sum.elim (fun v => (cLong v : ZMod q) + (step : ZMod q) * r v)
              (fun a => (inactiveCoord i a : ZMod q))) (poly j)))) := by
  rw [rationalInactiveForecast_divisor_tsum_test _ _ _ _ hdiv hV]
  apply congrArg inactive.complexMean
  funext i
  simp_rw [integerLongPolynomialOutput_reduce poly (inactiveCoord i) hdiv]
  exact crtPolynomialInputLaw_arbitrary_step_divisor_complexMean p e step hp hstep
    hcoprime cLong hdiv
    (fun r => test (gridPoint i) (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (Sum.elim r (fun a => (inactiveCoord i a : ZMod q))) (poly j)))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (start : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
variable (hinside : ∀ j (t : Fin (H j)),
  0 ≤ start j + (step j : ℤ) * t.val ∧ start j + (step j : ℤ) * t.val < (allocatedPrincipalSides B U basis S) j)
variable (hH : ∀ j, 0 < H j)

noncomputable def allocatedInactiveAffineIntervalLaw
    (H step : (PrincipalTupleIndex B (layerSamplerDegree I n)) → ℕ) (start : (PrincipalTupleIndex B (layerSamplerDegree I n)) → ℤ)
    (hinside : ∀ j (t : Fin (H j)),
      0 ≤ start j + (step j : ℤ) * t.val ∧ start j + (step j : ℤ) * t.val < (allocatedPrincipalSides B U basis S) j)
    (hH : ∀ j, 0 < H j) : FiniteProbabilityWeights (PrincipalAxisTuples (α := Empty) (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)) :=
  principalAffineIntervalAxisLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) H step start hinside hH (allocatedShortAxis (I := I) U basis S.value)

include hinside hH in
theorem allocatedInactiveAffineIntervalLaw_complexMean (f : (PrincipalAxisTuples (α := Empty) (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)) → ℂ) :
    (allocatedInactiveAffineIntervalLaw B U basis S H step start hinside hH).complexMean f =
      𝔼 t : (∀ j, Fin (H j)), f (principalAxisRestrict (allocatedShortAxis (I := I) U basis S.value)
        (principalAffineIntervalPoint B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) H step start hinside t)) :=
  principalAffineIntervalAxisLaw_complexMean B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) H step start hinside hH (allocatedShortAxis (I := I) U basis S.value) f

include hinside hH in
theorem allocatedInactiveAffineIntervalLaw_total :
    ∑ u, (allocatedInactiveAffineIntervalLaw B U basis S H step start hinside hH).weight u = 1 :=
  (allocatedInactiveAffineIntervalLaw B U basis S H step start hinside hH).total

variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)

include hinside hH in

theorem allocatedInactiveAffineIntervalLaw_fixed_grid_mean
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hshort : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j) (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (f : (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) → ℂ) :
    (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) H step start hinside hH).complexMean (fun y => f (forecastInactiveFixedOutput B U basis S selected (allocatedOriginalSampleInactiveCoefficients B selected sample) x y)) =
      (allocatedInactiveAffineIntervalLaw B U basis S H step start hinside hH).complexMean
        (fun u => f (forecastInactiveShortGrid B U basis S selected (allocatedOriginalSampleInactiveCoefficients B selected sample) u)) := by
  rw [allocatedInactiveAffineIntervalLaw, principalAffineIntervalAxisLaw,
    FiniteProbabilityWeights.complexMean_finitePushforward]
  apply congrArg (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) H step start hinside hH).complexMean
  funext y
  rw [forecastInactiveFixedOutput_eq_shortGrid B U basis S hR hσ selected hshort (allocatedOriginalSampleInactiveCoefficients B selected sample)
    (allocatedOriginalSampleInactiveCoefficients_supported B selected U basis hR hσ S sample hs) x y]

include hinside hH in

theorem allocatedInactiveAffineIntervalLaw_fixed_grid_law
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hshort : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j) (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j)) :
    (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) H step start hinside hH).toPMF.map (forecastInactiveFixedOutput B U basis S selected (allocatedOriginalSampleInactiveCoefficients B selected sample) x) =
      (allocatedInactiveAffineIntervalLaw B U basis S H step start hinside hH).toPMF.map
        (forecastInactiveShortGrid B U basis S selected (allocatedOriginalSampleInactiveCoefficients B selected sample)) := by
  ext z
  apply ENNReal.ofReal_toReal (PMF.apply_ne_top _ _) |>.symm.trans
  apply Eq.trans _ (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))
  congr 1
  rw [FiniteProbabilityWeights.toPMF_map_toReal, FiniteProbabilityWeights.toPMF_map_toReal]
  have he := congrArg Complex.re
    (allocatedInactiveAffineIntervalLaw_fixed_grid_mean B U basis S H step start hinside hH
      selected sample x hR hσ hshort hs (fun w => if w = z then 1 else 0))
  simpa only [FiniteProbabilityWeights.complexMean_re, apply_ite, Complex.one_re, Complex.zero_re] using he

variable {Ω Out : Type*} [Fintype Ω] [Fintype Out] [DecidableEq Out]
variable (active : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) → FiniteProbabilityWeights Ω) (Y : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) → Ω → Out → ℤ)

noncomputable def allocatedAffineIntervalInactiveForecast
    (H step : (PrincipalTupleIndex B (layerSamplerDegree I n)) → ℕ) (start : (PrincipalTupleIndex B (layerSamplerDegree I n)) → ℤ)
    (hinside : ∀ j (t : Fin (H j)),
      0 ≤ start j + (step j : ℤ) * t.val ∧ start j + (step j : ℤ) * t.val < (allocatedPrincipalSides B U basis S) j)
    (hH : ∀ j, 0 < H j) (N : ℕ) [NeZero N] (volume : ℝ)
    (grid : (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ)) (out : Out → ZMod N) : ℝ :=
  rationalInactiveForecast (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) H step start hinside hH) active (forecastInactiveFixedOutput B U basis S selected (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
    Y N volume grid out

include hinside hH in
theorem allocatedAffineIntervalInactiveForecast_mass_one
    (N : ℕ) [NeZero N] {volume : ℝ} (hV : volume ≠ 0) :
    (∑' grid, 𝔼 out : Out → ZMod N,
      ((allocatedAffineIntervalInactiveForecast B U basis S selected sample x active Y
        H step start hinside hH N volume grid out / volume : ℝ) : ℂ)) = 1 :=
  rationalInactiveForecast_complexTsumMass_one
    (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) H step start hinside hH) active
    (forecastInactiveFixedOutput B U basis S selected (allocatedOriginalSampleInactiveCoefficients B selected sample) x) Y N hV

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "AI" => PrincipalTupleIndex (fun a : Active => B (Subtype.val a))
  (fun a : Active => degree (Subtype.val a))
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "sides" => allocatedPrincipalSides B U basis S

variable (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (deck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis short j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)

noncomputable def allocatedJointResidueOutput
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (q : ℕ) (rG : G → ZMod q)
    (r : FullInput → Option Empty → ZMod q) : Out → ZMod q :=
  fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
    (Sum.elim (Sum.elim rG (fun j : AI => r ⟨j.1.val, j.2⟩ none))
      (fun k => r k.1 k.2)) (allocatedForecastPolynomial short base noise deck projection o)

theorem allocatedJointResidueOutput_join
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (q : ℕ) (rG : G → ZMod q)
    (u : PrincipalAxisTuples (α := Empty) short sides) (ar : AI → ZMod q) :
    allocatedJointResidueOutput B U basis S base noise deck projection q rG
        (allocatedPrincipalResidueJoin B U basis S q u ar) =
      fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (Sum.elim (Sum.elim rG ar)
          (fun k => (allocatedShortPrincipalRaw B U basis S u k : ZMod q)))
        (allocatedForecastPolynomial short base noise deck projection o) := by
  funext o
  have hlong : (fun j : AI => allocatedPrincipalResidueJoin B U basis S q u ar
      ⟨j.1.val, j.2⟩ none) = ar := by
    funext j
    simp only [allocatedPrincipalResidueJoin, principalAxisResidueJoin, j.1.property, dite_false]
  unfold allocatedJointResidueOutput
  rw [hlong]
  apply allocatedForecastPolynomial_eval₂_raw_congr
  intro j hj
  simp only [allocatedPrincipalResidueJoin, principalAxisResidueJoin,
    allocatedShortPrincipalRaw, hj, dite_true]

theorem allocatedJointResidueOutput_actual
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (q : ℕ)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (v : PrincipalIntegerTuples B degree Empty sides) :
    allocatedJointResidueOutput B U basis S base noise deck projection q
        (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v) =
      fun o => ((MvPolynomial.eval (Sum.elim (fun g => (x g none : ℤ))
        (fun j => (v j none : ℤ)))
        (allocatedUnconditionedCongruenceIntegerPolynomial short o.1 base noise deck
          (projection o.1) o.2) : ℤ) : ZMod q) := by
  funext o
  rw [integerPolynomial_eval_residue]
  unfold allocatedJointResidueOutput allocatedForecastPolynomial allocatedSeparatedCongruencePolynomial
  rw [MvPolynomial.eval₂_rename]
  congr 1
  funext k
  cases k with
  | inl g => rfl
  | inr j =>
    by_cases hj : short j.1
    · simp only [Function.comp_apply, samplerSeparatedVariable_inactive short degree _ _ _ hj,
        Sum.elim_inr, principalResidueLabel]
      rfl
    · simp only [Function.comp_apply, samplerSeparatedVariable_active short degree _ _ _ hj,
        Sum.elim_inl, Sum.elim_inr, principalResidueLabel]
      rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

private theorem affineReference_uniform_sum_flip
    {G A R : Type*} [Fintype G] [Fintype A] [Fintype R] [Nonempty R]
    [DecidableEq G] [DecidableEq A] [DecidableEq (G ⊕ A)]
    (f : (G ⊕ A → R) → ℂ) :
    (FiniteProbabilityWeights.uniform (A → R)).complexMean (fun a =>
      (FiniteProbabilityWeights.uniform (G → R)).complexMean (fun g => f (Sum.elim g a))) =
        (FiniteProbabilityWeights.uniform (G ⊕ A → R)).complexMean f := by
  simp only [FiniteProbabilityWeights.uniform_complexMean]
  calc
    _ = 𝔼 ga : (G → R) × (A → R), f (Sum.elim ga.1 ga.2) := by
      rw [Finset.expect_comm]
      simpa only [Finset.univ_product_univ] using
        (Finset.expect_product' (Finset.univ : Finset (G → R))
          (Finset.univ : Finset (A → R)) (fun g a => f (Sum.elim g a))).symm
    _ = _ := by
      apply Fintype.expect_equiv (Equiv.sumPiEquivProdPi (fun _ : G ⊕ A => R)).symm
      intro ga
      rfl

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "Input" => PrincipalTupleIndex B degree
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Active" => PrincipalTupleIndex
  (fun a : {a // ¬short a} => B (Subtype.val a))
  (fun a : {a // ¬short a} => degree (Subtype.val a))
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)

variable (H parameterStep : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (start : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
variable (hinside : ∀ j (t : Fin (H j)),
  0 ≤ start j + (parameterStep j : ℤ) * t.val ∧
    start j + (parameterStep j : ℤ) * t.val < allocatedPrincipalSides B U basis S j)
variable (hH : ∀ j, 0 < H j)

variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance affineFixedPathCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩

theorem allocatedAffineFixedPath_crtRationalForecast_reference
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (commonStep : ℕ) (hstep : commonStep ≠ 0) (cLong : Long → ℤ)
    (hp : ∀ l, (primes l).Prime)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    {q : ℕ} [NeZero q] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      (Out → ZMod q) → ℂ) :
    let poly := allocatedForecastPolynomial short base noise deck projection
    let c := allocatedOriginalSampleInactiveCoefficients B selected sample
    (allocatedInactiveAffineIntervalLaw B U basis S H parameterStep start hinside hH).complexMean (fun u =>
      (FiniteProbabilityWeights.uniform (Long → ZMod q)).complexMean (fun r =>
        test (forecastInactiveShortGrid B U basis S selected c u)
          (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
            (Sum.elim (fun v => (cLong v : ZMod q) + (commonStep : ZMod q) * r v)
              (fun k => (allocatedShortPrincipalRaw B U basis S u k : ZMod q))) (poly o)))) =
      ∑' z, 𝔼 b : Out → ZMod N,
        ((rationalInactiveForecast (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S)
      H parameterStep start hinside hH)
          (fun _ => crtPolynomialInputLaw primes exponent
            (fun l => padicValNat (primes l) commonStep) hcoprime
            (fun l v => (cLong v : ZMod (primes l ^ exponent l))))
          (forecastInactiveFixedOutput B U basis S selected c xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume z b / gridVolume : ℝ) : ℂ) *
            test z (fun j => ZMod.castHom hq (ZMod q) (b j)) := by
  intro poly c
  symm
  rw [rationalInactivePolynomialForecast_arbitraryStepCRT_tsum_marginal (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S)
      H parameterStep start hinside hH)
    (forecastInactiveFixedOutput B U basis S selected c xref)
    primes exponent commonStep hp hstep hcoprime cLong poly
    (fun v k => (v k.1 k.2 : ℤ)) hq hV test]
  change _ = ((principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S)
      H parameterStep start hinside hH).finitePushforward (principalAxisRestrict short)).complexMean _
  rw [FiniteProbabilityWeights.complexMean_finitePushforward]
  apply congrArg (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S)
      H parameterStep start hinside hH).complexMean
  funext v
  rw [forecastInactiveFixedOutput_eq_shortGrid B U basis S hR hσ selected hsmall c
    (allocatedOriginalSampleInactiveCoefficients_supported B selected U basis hR hσ S sample hs)
    xref v]
  apply congrArg (FiniteProbabilityWeights.uniform (Long → ZMod q)).complexMean
  funext r
  congr 1
  funext o
  exact allocatedForecastPolynomial_short_raw B U basis S base noise deck projection q
    (fun k => (cLong k : ZMod q) + (commonStep : ZMod q) * r k) v o

theorem allocatedAffineFixedPath_joint_crtRationalForecast_reference
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (commonStep : ℕ) (hstep : commonStep ≠ 0) (cLong : Long → ℤ)
    (hp : ∀ l, (primes l).Prime)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    {q : ℕ} [NeZero q] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      (Out → ZMod q) → ℂ) :
    let poly := allocatedForecastPolynomial short base noise deck projection
    let c := allocatedOriginalSampleInactiveCoefficients B selected sample
    (allocatedInactiveAffineIntervalLaw B U basis S H parameterStep start hinside hH).complexMean (fun u =>
      (FiniteProbabilityWeights.uniform (Active → ZMod q)).complexMean (fun ar =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          test (forecastInactiveShortGrid B U basis S selected c u)
            (allocatedJointResidueOutput B U basis S base noise deck projection q
              (fun g => (cLong (Sum.inl g) : ZMod q) + (commonStep : ZMod q) * rG g)
              (allocatedPrincipalResidueJoin B U basis S q u
                (fun a => (cLong (Sum.inr a) : ZMod q) + (commonStep : ZMod q) * ar a)))))) =
      ∑' z, 𝔼 b : Out → ZMod N,
        ((rationalInactiveForecast (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S)
      H parameterStep start hinside hH)
          (fun _ => crtPolynomialInputLaw primes exponent
            (fun l => padicValNat (primes l) commonStep) hcoprime
            (fun l v => (cLong v : ZMod (primes l ^ exponent l))))
          (forecastInactiveFixedOutput B U basis S selected c xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume z b / gridVolume : ℝ) : ℂ) *
            test z (fun j => ZMod.castHom hq (ZMod q) (b j)) := by
  intro poly c
  rw [← allocatedAffineFixedPath_crtRationalForecast_reference B U basis S H parameterStep
    start hinside hH primes exponent hR hσ selected hsmall sample hs xref
    base noise deck projection commonStep hstep cLong hp hcoprime hq hV test]
  apply congrArg (allocatedInactiveAffineIntervalLaw B U basis S H parameterStep start hinside hH).complexMean
  funext u
  simp_rw [allocatedJointResidueOutput_join]
  have hlong (ar : Active → ZMod q) (rG : G → ZMod q) :
      Sum.elim
        (fun g => (cLong (Sum.inl g) : ZMod q) + (commonStep : ZMod q) * rG g)
        (fun a => (cLong (Sum.inr a) : ZMod q) + (commonStep : ZMod q) * ar a) =
      (fun v => (cLong v : ZMod q) + (commonStep : ZMod q) * Sum.elim rG ar v) := by
    funext v
    cases v <;> rfl
  simp_rw [hlong]
  exact affineReference_uniform_sum_flip
    (fun r : Long → ZMod q =>
      test (forecastInactiveShortGrid B U basis S selected c u)
        (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
          (Sum.elim (fun v => (cLong v : ZMod q) + (commonStep : ZMod q) * r v)
            (fun k => (allocatedShortPrincipalRaw B U basis S u k : ZMod q))) (poly o)))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedJointRationalReference
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

private theorem uniform_sum_elim_flip_decidable
    {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype R] [Nonempty R] (f : ((A ⊕ B) → R) → ℂ) :
    (FiniteProbabilityWeights.uniform (B → R)).complexMean (fun b =>
      (FiniteProbabilityWeights.uniform (A → R)).complexMean (fun a => f (Sum.elim a b))) =
      (FiniteProbabilityWeights.uniform ((A ⊕ B) → R)).complexMean f := by
  simp only [FiniteProbabilityWeights.uniform_complexMean]
  calc
    _ = 𝔼 a : A → R, 𝔼 b : B → R, f (Sum.elim a b) := Finset.expect_comm _ _ _
    _ = 𝔼 p : (A → R) × (B → R), f (Sum.elim p.1 p.2) := by
      simpa only [Finset.univ_product_univ] using
        (Finset.expect_product' (Finset.univ : Finset (A → R))
          (Finset.univ : Finset (B → R)) (fun a b => f (Sum.elim a b))).symm
    _ = _ := by
      apply Fintype.expect_equiv (Equiv.sumPiEquivProdPi (fun _ : A ⊕ B => R)).symm
      intro p
      rfl

private theorem retained_uniform_sum_elim_flip
    {K A B R Ω : Type*} [Fintype K] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Fintype R] [Nonempty R] [Fintype Ω]
    (s : FiniteProbabilityWeights K) (p : FiniteProbabilityWeights Ω)
    (f : K → Ω → ((A ⊕ B) → R) → ℂ) :
    s.complexMean (fun k =>
      (FiniteProbabilityWeights.uniform (B → R)).complexMean (fun b =>
        (FiniteProbabilityWeights.uniform (A → R)).complexMean (fun a =>
          p.complexMean (fun ω => f k ω (Sum.elim a b))))) =
      p.complexMean (fun ω => s.complexMean (fun k =>
        (FiniteProbabilityWeights.uniform ((A ⊕ B) → R)).complexMean (f k ω))) := by
  calc
    _ = s.complexMean (fun k => p.complexMean (fun ω =>
        (FiniteProbabilityWeights.uniform (B → R)).complexMean (fun b =>
          (FiniteProbabilityWeights.uniform (A → R)).complexMean (fun a =>
            f k ω (Sum.elim a b))))) := by
      simp only [FiniteProbabilityWeights.uniform_complexMean]
      simp_rw [← p.complexMean_average]
    _ = s.complexMean (fun k => p.complexMean (fun ω =>
        (FiniteProbabilityWeights.uniform ((A ⊕ B) → R)).complexMean (f k ω))) := by
      simp_rw [uniform_sum_elim_flip_decidable]
    _ = _ := FiniteProbabilityWeights.complexMean_commute s p _

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Active" => PrincipalTupleIndex
  (fun a : {a // ¬short a} => B (Subtype.val a))
  (fun a : {a // ¬short a} => layerSamplerDegree I n (Subtype.val a))
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "law" => principalTupleWeights (α := Empty) B degree sides hSides

variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance jointCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩

theorem allocatedJoint_crtRationalForecast_reference
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hp : ∀ l, (primes l).Prime) (hinj : Function.Injective primes)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (origin : ∀ l, Long → ZMod (primes l ^ exponent l))
    {q : ℕ} [NeZero q] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
    (x : Ω → G → IntegerScalarCubeBox Empty S.value)
    (test : Ω → (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      (Out → ZMod q) → ℂ) :
    let poly := allocatedForecastPolynomial short base noise deck projection
    (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
      (FiniteProbabilityWeights.uniform (Active → ZMod q)).complexMean (fun ar =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          p.complexMean (fun ω =>
            test ω (forecastInactiveShortGrid B U basis S selected c u)
              (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
                (Sum.elim (Sum.elim rG ar)
                  (fun k => (allocatedShortPrincipalRaw B U basis S u k : ZMod q)))
                (poly o)))))) =
      p.complexMean (fun ω => ∑' z, 𝔼 b : Out → ZMod N,
        ((rationalInactiveForecast (law)
          (fun _ => crtPolynomialInputLaw primes exponent (fun _ => 0) hcoprime origin)
          (forecastInactiveFixedOutput B U basis S selected c (x ω))
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume z b / gridVolume : ℝ) : ℂ) *
            test ω z (fun j => ZMod.castHom hq (ZMod q) (b j))) := by
  intro poly
  have hcollapse := retained_uniform_sum_elim_flip
    (K := ShortTuple) (A := G) (B := Active) (R := ZMod q) (Ω := Ω)
    (allocatedUnconditionalShortPrincipalLaw B U basis S) p
    (fun u ω (t : Long → ZMod q) =>
      test ω (forecastInactiveShortGrid B U basis S selected c u)
        (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
          (Sum.elim t (fun k => (allocatedShortPrincipalRaw B U basis S u k : ZMod q)))
          (poly o)))
  rw [hcollapse]
  apply congrArg p.complexMean
  funext ω
  simp only [FiniteProbabilityWeights.uniform_complexMean]
  have hactual :=
    allocatedActual_crtRationalForecast_tsum_marginal
      (G := G) (X := X) (I := I) (E := E) (n := n) (J := J)
      (R := R) (σ := σ) (PrimeIndex := PrimeIndex) (A := A) (q := q)
      (gridVolume := gridVolume) B U basis S primes exponent
      hR hσ selected hsmall c hc (x ω) base noise deck projection hp hinj hcoprime origin
      hq hV (test ω)
  erw [hactual]
  apply congrArg (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean
  funext u
  apply Finset.expect_congr
  · ext t
    simp only [Finset.mem_univ]
  · intro t _
    rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCenteredMeasurableBadTail
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
variable (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
variable (rankC : ℝ)
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable (center : C → ∀ j, U j) (hcenter : Measurable center)
variable (base : Ω → X → ℤ)
variable (noise : Ω → Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (law : C → FiniteProbabilityWeights Ω)
variable (read : C → Ω → AllocatedActualCoefficientIndex G X I E n B → ℤ)
variable (hcertificate : ∀ c x, 0 < (law c).weight x →
  AllocatedPhysicalRankReadCertificate B U bW b hb o
    (fun j => translate (fun v => (base x v : ℝ)) (subtractConstant (center c j).val (poly j)))
    (fun j => coefficients_translate_mem (U j) (fun v => (base x v : ℝ)) _
      (coefficients_subtractConstant_mem (U j) (center c j) (poly j) (hm j)))
    inactive spatial kernel block rankC (noise x) (read c x))
variable (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (cutoff : ℕ)

include hcenter hcertificate in

theorem exists_allocatedCentered_badProduct_surrogate :
    ∃ test : Set (C × Ω), MeasurableSet test ∧ ∀ c x, 0 < (law c).weight x →
      (cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A
        (allocatedActualPrimeBad inactive spatial kernel block P rankC) p (read c x) ↔
      (c,x) ∈ test) := by
  let surrogate : Ω → ℕ → ℕ → C → Prop := fun x p a c =>
    if hp : p ∈ P then
      let : NeZero p := inferInstanceAs (NeZero (⟨p,hp⟩ : P).val)
      allocatedPhysicalPrimePowerEvent B U bW b hb o
        (fun j => translate (fun v => (base x v : ℝ)) (subtractConstant (center c j).val (poly j)))
        (fun j => coefficients_translate_mem (U j) (fun v => (base x v : ℝ)) _
          (coefficients_subtractConstant_mem (U j) (center c j) (poly j) (hm j)))
        inactive rankC (noise x) p a
    else False
  have hsurrogate (x : Ω) (p : ℕ) (hp : p ∈ P) (a : ℕ) :
      MeasurableSet {c | surrogate x p a c} := by
    let : NeZero p := inferInstanceAs (NeZero (⟨p,hp⟩ : P).val)
    simp only [surrogate, dite_eq_left hp]
    exact allocatedPhysicalPrimePowerEvent_center_measurableSet B U bW b hb o poly hm
      inactive rankC center hcenter (base x) (noise x) p a
  let test : Set (C × Ω) := {z | cutoff <
    ∏ p ∈ P, p ^ largestTestedBadDepth A (surrogate z.2) p z.1}
  refine ⟨test, ?_, ?_⟩
  · apply centeredFinite_event_measurableSet
    intro x
    exact largestBadPrimeProduct_tail_measurableSet P A (surrogate x)
      (fun p hp a _ => hsurrogate x p hp a) cutoff
  · intro c x hx
    have heq : (∏ p ∈ P, p ^ largestTestedBadDepth A
        (fun p a c => allocatedActualPrimeBad inactive spatial kernel block P rankC p a (read c x)) p c) =
        ∏ p ∈ P, p ^ largestTestedBadDepth A (surrogate x) p c := by
      apply largestBadPrimeProduct_congr_on_tested
      intro p hp a _ _
      let : NeZero p := inferInstanceAs (NeZero (⟨p,hp⟩ : P).val)
      simp only [surrogate, dite_eq_left hp]
      have hactual := allocatedActualPrimeBad_iff_modulusBad inactive spatial kernel block P rankC
        ⟨p,hp⟩ a (read c x)
      exact hactual.trans ((hcertificate c x hx).primePowerEvent_iff B U bW b hb o _ _
        inactive rankC spatial kernel block p a).symm
    change (cutoff < _) ↔ (cutoff < _)
    exact congrArg (fun v : ℕ => cutoff < v) heq |>.to_iff

include hcenter hcertificate in

theorem allocatedCentered_badProduct_probability_le
    (μ : Measure C) [IsProbabilityMeasure μ]
    (hweight : ∀ x, Measurable (fun c => (law c).weight x))
    {ε : ℝ} (hbound : ∀ c, (law c).mean (fun x =>
      if cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A
        (allocatedActualPrimeBad inactive spatial kernel block P rankC) p (read c x)
      then (1 : ℝ) else 0) ≤ ε) :
    (centeredFiniteProbabilityMeasure μ law).real {z | cutoff < ∏ p ∈ P,
      p ^ largestTestedBadDepth A (allocatedActualPrimeBad inactive spatial kernel block P rankC)
        p (read z.1 z.2)} ≤ ε := by
  obtain ⟨test, htest, heq⟩ := exists_allocatedCentered_badProduct_surrogate B U bW b hb o
    poly hm inactive spatial kernel block rankC center hcenter base noise law read hcertificate P A cutoff
  apply centeredFiniteProbabilityMeasure_real_event_le_of_support μ law hweight _ test htest heq
  intro c
  convert hbound c using 1
  apply congrArg (law c).mean
  funext x
  simp only [Set.mem_ofPred_eq]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
variable (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
variable (rankC : ℝ)
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable (center : C → ∀ j, U j) (hcenter : Measurable center)
variable (base : Ω → X → ℤ)
variable (noise : Ω → Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (law : C → FiniteProbabilityWeights Ω)
variable (read : C → Ω → AllocatedActualCoefficientIndex G X I E n B → ℤ)
variable (hcertificate : ∀ c x, 0 < (law c).weight x →
  AllocatedPhysicalRankReadCertificate B U bW b hb o
    (fun j => translate (fun v => (base x v : ℝ)) (subtractConstant (center c j).val (poly j)))
    (fun j => coefficients_translate_mem (U j) (fun v => (base x v : ℝ)) _
      (coefficients_subtractConstant_mem (U j) (center c j) (poly j) (hm j)))
    inactive spatial kernel block rankC (noise x) (read c x))
variable (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (cutoff : ℕ)

include hcenter hcertificate in

theorem exists_allocatedCentered_badProduct_measurable_tail
    (μ : Measure C) [IsProbabilityMeasure μ]
    (hweight : ∀ x, Measurable (fun c => (law c).weight x))
    {ε : ℝ} (hbound :
      (centeredFiniteProbabilityMeasure μ law).real {z | cutoff < ∏ p ∈ P,
        p ^ largestTestedBadDepth A (allocatedActualPrimeBad inactive spatial kernel block P rankC)
          p (read z.1 z.2)} ≤ ε) :
    ∃ bad : Set (C × Ω), MeasurableSet bad ∧
      (centeredFiniteProbabilityMeasure μ law).real bad ≤ ε ∧
      (∀ c x, 0 < (law c).weight x →
        (cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A
          (allocatedActualPrimeBad inactive spatial kernel block P rankC) p (read c x) ↔
        (c,x) ∈ bad)) ∧
      {z | cutoff < ∏ p ∈ P,
        p ^ largestTestedBadDepth A (allocatedActualPrimeBad inactive spatial kernel block P rankC)
          p (read z.1 z.2)} =ᵐ[centeredFiniteProbabilityMeasure μ law] bad := by
  obtain ⟨bad, hbad, heq⟩ := exists_allocatedCentered_badProduct_surrogate B U bW b hb o
    poly hm inactive spatial kernel block rankC center hcenter base noise law read hcertificate P A cutoff
  have hae : {z | cutoff < ∏ p ∈ P,
      p ^ largestTestedBadDepth A (allocatedActualPrimeBad inactive spatial kernel block P rankC)
        p (read z.1 z.2)} =ᵐ[centeredFiniteProbabilityMeasure μ law] bad :=
    (centeredFiniteProbabilityMeasure_ae_positive_weight μ law hweight).mono
      (fun z hz => heq z.1 z.2 hz)
  refine ⟨bad, hbad, ?_, heq, hae⟩
  simpa only [measureReal_def, measure_congr hae] using hbound

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastDensityPhysicalApproximation
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem forecast_single_cutoff_error {T : Type*} [Fintype T]
    (target cutoff : ℂ) (coefficient atom : T → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hcutoff : ‖cutoff‖ ≤ 1)
    (hkeep : target ≠ 0 → cutoff = 1)
    (herror : cutoff ≠ 0 → ‖target - ∑ i, coefficient i * atom i‖ ≤ ε) :
    ‖target - ∑ i, coefficient i * (cutoff * atom i)‖ ≤ ε := by
  simpa only [Finset.univ_unique, Finset.prod_singleton] using
    finite_site_cutoff_error target coefficient (fun i (_ : Unit) => atom i)
      (fun _ : Unit => cutoff) hε (fun _ => hcutoff)
      (fun ht _ => hkeep ht) (fun ht => by
        simpa only [Finset.univ_unique, Finset.prod_singleton] using herror (ht ()))

theorem forecast_buffered_chart_twist_expansion
    {X Y T : Type*} [Fintype T]
    (q : X → Y) (region : Set X) (hinj : Set.InjOn q region)
    (source cutoff : X → ℂ) (coefficient : T → ℂ) (atom : T → X → ℂ)
    (scale : T → ℂ) (twist : T → Y → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hcutoff : ∀ x ∈ region, ‖cutoff x‖ ≤ 1)
    (hkeep : ∀ x ∈ region, source x ≠ 0 → cutoff x = 1)
    (herror : ∀ x ∈ region, cutoff x ≠ 0 →
      ‖source x - ∑ i, coefficient i * atom i x‖ ≤ ε)
    (htwist : ∀ i y, restrictedComplexChartDensity q region 1
      (fun x => cutoff x * atom i x) y = scale i * twist i y) :
    ∀ y, ‖restrictedComplexChartDensity q region 1 source y -
      ∑ i, (coefficient i * scale i) * twist i y‖ ≤ ε := by
  intro y
  have heq : (∑ i, (coefficient i * scale i) * twist i y) =
      restrictedComplexChartDensity q region 1
        (fun x => ∑ i, coefficient i * (cutoff x * atom i x)) y := by
    rw [restrictedComplexChartDensity_sum q region 1 hinj]
    simp only [htwist, mul_assoc]
  rw [heq]
  by_cases hy : y ∈ q '' region
  · obtain ⟨x, hx, rfl⟩ := hy
    simp only [restrictedComplexChartDensity_apply q region 1 _ hinj hx,
      Complex.ofReal_one, one_mul]
    exact forecast_single_cutoff_error (source x) (cutoff x) coefficient (fun i => atom i x)
      hε (hcutoff x hx) (hkeep x hx) (herror x hx)
  · rw [restrictedComplexChartDensity_zero q region 1 _ hy,
      restrictedComplexChartDensity_zero q region 1 _ hy, sub_self, norm_zero]
    exact hε

theorem forecast_buffered_twist_coefficient_mass {T : Type*} [Fintype T]
    (coefficient scale : T → ℂ) {M H : ℝ} (hH : 0 ≤ H)
    (hmass : (∑ i, ‖coefficient i‖) ≤ M) (hscale : ∀ i, ‖scale i‖ ≤ H) :
    (∑ i, ‖coefficient i * scale i‖) ≤ M * H := by
  calc
    _ = ∑ i, ‖coefficient i‖ * ‖scale i‖ := by simp only [norm_mul]
    _ ≤ ∑ i, ‖coefficient i‖ * H := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hscale i) (norm_nonneg _))
    _ = (∑ i, ‖coefficient i‖) * H := (Finset.sum_mul _ _ _).symm
    _ ≤ M * H := mul_le_mul_of_nonneg_right hmass hH

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem forecastPhysicalBufferedError
    {U V T : Type*} [Fintype T]
    (target : U → ℂ) (coefficient : T → ℂ) (atom : T → U → V → ℂ)
    (cutoff : U → ℝ) (W : T → U → ℂ) (Good : U → V → Prop)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hrange : ∀ u, 0 ≤ cutoff u ∧ cutoff u ≤ 1)
    (hrepresent : ∀ u, cutoff u ≠ 0 → ∃ w, Good u w)
    (hidentity : ∀ t u w, Good u w → (cutoff u : ℂ) * atom t u w = 2 * W t u)
    (hzero : ∀ t u, cutoff u = 0 → W t u = 0)
    (hkeep : ∀ u, target u ≠ 0 → cutoff u = 1)
    (herror : ∀ u w, Good u w → ‖target u - ∑ t, coefficient t * atom t u w‖ ≤ ε) :
    ∀ u, ‖target u - ∑ t, (2 * coefficient t) * W t u‖ ≤ ε := by
  intro u
  by_cases hc : cutoff u = 0
  · have ht : target u = 0 := by
      by_contra hn
      have hk := hkeep u hn
      rw [hc] at hk
      exact zero_ne_one hk
    simpa only [ht, hzero _ _ hc, mul_zero, Finset.sum_const_zero, sub_zero, norm_zero]
      using hε
  · obtain ⟨w, hw⟩ := hrepresent u hc
    have hbound : ‖(cutoff u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrange u).1]
      exact (hrange u).2
    have he := forecast_single_cutoff_error (target u) (cutoff u : ℂ)
      coefficient (fun t => atom t u w) hε hbound
      (fun ht => by rw [hkeep u ht, Complex.ofReal_one]) (fun _ => herror u w hw)
    have hsum : (∑ t, coefficient t * ((cutoff u : ℂ) * atom t u w)) =
        ∑ t, (2 * coefficient t) * W t u := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hidentity t u w hw]
      ring
    rwa [hsum] at he

theorem forecastPhysicalBufferedCoefficientMass
    {T : Type*} [Fintype T] (coefficient : T → ℂ) {mass : ℝ}
    (hmass : (∑ t, ‖coefficient t‖) ≤ mass) :
    (∑ t, ‖(2 : ℂ) * coefficient t‖) ≤ 2 * mass := by
  calc
    _ = ∑ t, 2 * ‖coefficient t‖ := by norm_num [norm_mul]
    _ = 2 * ∑ t, ‖coefficient t‖ := (Finset.mul_sum ..).symm
    _ ≤ 2 * mass := mul_le_mul_of_nonneg_left hmass (by norm_num)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)

variable (density : ((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ) → ℝ)
variable (cap lip : ℝ≥0)
variable (hbound : ∀ y, |density y| ≤ (cap : ℝ)) (hLips : LipschitzWith lip density)

include hR hbound hLips in
theorem exists_forecastDensityBufferedTwist
    {A Site : Type*} [Fintype A]
    {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
    (selected : A → Σ j : Fin m, Fin (n j))
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    {Nmod : ℕ} [NeZero Nmod]
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X Eout short) → ZMod Nmod) ℂ)
    (M : ℕ) [NeZero M] (hM : orderOf χ ∣ M)
    (e : A → ScalarSiteExpansion Site)
    {Tsite Dsite Csite Hsite : A → ℝ} {Lsite : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    (k : ∀ a, (e a).Term) (site : Site)
    (hd : ∀ a, (e a).period (k a) ∣ M)
    (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ) (hτ : 0 < τ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤
      Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (coverDegree : ℕ) [NeZero coverDegree] (hcover : M ∣ coverDegree)
    (bufferRadius : ℝ≥0) (hbuffer : 0 < bufferRadius)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      Cinv j * ‖v‖)
    (hbudget : ∀ j, Cinv j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (bufferRadius : ℝ) * R j)) ≤ 1 / 4) :
    let Lspatial : ℝ≥0 := max ⟨8 / τ, by positivity⟩ 1
    let Lfactor := (lip + Fintype.card A * Lsite) * Lspatial
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * bufferRadius)) * Lcoord
    let Lg := max ((Lfactor * max 1 Lcoord) * max 1 (M : ℝ≥0)) (4 * M)
    let Lout := Lcut * M + Lg
    ∃ mask : AddChar (X → ZMod M) ℂ,
      ∃ F : (∀ j, Fin (n j) ⊕ Eout j → ZMod M) →
        (X → ℝ) × (LayerSamplerAxis I n → ℝ) → ℂ,
      (∀ a, ‖mask a‖ = 1) ∧ (∀ a v, ‖F a v‖ ≤ 1) ∧
      (∀ a, LipschitzWith Lfactor (F a)) ∧
      (∀ (u : X → ℤ) (deck : ∀ j, Eout j → ℤ)
          (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (density
          ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
            forecastNormalizedActiveCoordinates short
              (allocatedFullMixedSiteValue (R := R) U basis w)) : ℂ) *
          star (χ (fun output => (forecastCongruenceOutput (R := ℤ) short u
            (fun j => Sum.elim (w j).2 (deck j)) output : ZMod Nmod))) *
          siteFamilyFactor e k site
            (fun a => ((w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
            (fun a => ((w (selected a).1).2 (selected a).2 : ℝ) /
              basisAxisScale (basis (selected a).1) (selected a).2) =
        (((cap : ℝ) + 1 : ℝ) : ℂ) * star (mask (fun i => (u i : ZMod M))) *
          F (fun j => Sum.elim (fun i => ((w j).2 i : ZMod M))
            (fun i => (deck j i : ZMod M)))
            (fun i => (u i : ℝ) / physicalN i, allocatedFullMixedSiteValue (R := R) U basis w)) ∧
      ∃ twist : NormalizedPolynomialTwist X (Σ j, J j) M M Lout,
        twist.modulus = M ∧ twist.cover = M ∧
        ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ),
          (((cap : ℝ) + 1 : ℝ) : ℂ) * star (mask (fun i => (u i : ZMod M))) *
            forecastBufferedCoveredSiteFactor B U basis S o hb bW
              coverDegree bufferRadius hbuffer M F (fun i => (u i : ℝ) / physicalN i)
              (physicalSingleSiteValue U coverDegree poly hpoly (fun i => (u i : ℝ))) =
          2 * (((cap : ℝ) + 1 : ℝ) : ℂ) * twist.eval physicalN poly u := by
  intro Lspatial Lfactor Lcoord Lcut Lg Lout
  obtain ⟨mask, Fraw, hmask, hFraw, hFrawL, hvalue⟩ :=
    exists_forecastDensityResidueFactor (X := X)
      B U basis hR S density cap lip hbound hLips selected hR1 χ M hM e he k site hd
  let coordinateMap := fun v : (X → ℝ) × (LayerSamplerAxis I n → ℝ) =>
    (forecastNormalizedSpatialCoordinates base physicalN τ v.1, v.2)
  have hcoord : LipschitzWith Lspatial coordinateMap := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    change max (dist (forecastNormalizedSpatialCoordinates base physicalN τ v.1)
      (forecastNormalizedSpatialCoordinates base physicalN τ w.1)) (dist v.2 w.2) ≤ _
    have hleft : 8 / τ ≤ (Lspatial : ℝ) := le_max_left _ _
    have hright : (1 : ℝ) ≤ (Lspatial : ℝ) := le_max_right _ _
    apply max_le
    · have h := (forecastNormalizedSpatialCoordinates_lipschitz base physicalN hτ).dist_le_mul v.1 w.1
      change _ ≤ (8 / τ) * dist v.1 w.1 at h
      exact h.trans (mul_le_mul hleft (le_max_left _ _) dist_nonneg (NNReal.coe_nonneg _))
    · calc
        dist v.2 w.2 ≤ dist v w := le_max_right _ _
        _ = 1 * dist v w := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hright dist_nonneg
  let F := fun label => Fraw label ∘ coordinateMap
  have hFL (label) : LipschitzWith Lfactor (F label) := (hFrawL label).comp hcoord
  have hF (label) (v) : ‖F label v‖ ≤ 1 := hFraw label _
  obtain ⟨twist, hmodulus, htwistcover, htwist⟩ :=
    exists_forecast_buffered_normalized_twist B U basis S o hb bW
      coverDegree bufferRadius hbuffer M hcover hR Cinv hCinv hchart hbudget
      Cforward hforward K hK (fun a => star (mask a))
      (fun a => by rw [norm_star, hmask]) F hFL hF
  refine ⟨mask, F, hmask, hF, hFL, ?_, twist, hmodulus, htwistcover, ?_⟩
  · intro u deck w
    have hsp : forecastNormalizedSpatialCoordinates base physicalN τ
        (fun i => (u i : ℝ) / physicalN i) =
        fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8) := by
      funext a
      exact forecastNormalizedSpatialCoordinates_eval base u physicalN τ a
    dsimp only [F, Function.comp_def, coordinateMap]
    rw [hsp]
    exact hvalue u deck w _
  · intro poly hpoly u
    rw [mul_assoc, htwist physicalN poly hpoly u]
    ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)

variable (density : ((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ) → ℝ)
variable (cap lip : ℝ≥0)
variable (hbound : ∀ y, |density y| ≤ (cap : ℝ)) (hLips : LipschitzWith lip density)

include hR hbound hLips in
theorem exists_forecastDensityBufferedPhysicalAtom
    {A Site : Type*} [Fintype A]
    {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
    (selected : A → Σ j : Fin m, Fin (n j))
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    {Nmod : ℕ} [NeZero Nmod]
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X Eout short) → ZMod Nmod) ℂ)
    (M : ℕ) [NeZero M] (hM : orderOf χ ∣ M)
    (e : A → ScalarSiteExpansion Site)
    {Tsite Dsite Csite Hsite : A → ℝ} {Lsite : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    (k : ∀ a, (e a).Term) (site : Site)
    (hd : ∀ a, (e a).period (k a) ∣ M)
    (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ) (hτ : 0 < τ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤
      Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (bufferRadius : ℝ≥0) (hbuffer : 0 < bufferRadius)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      Cinv j * ‖v‖)
    (hbudget : ∀ j, Cinv j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (bufferRadius : ℝ) * R j)) ≤ 1 / 4) :
    let Lspatial : ℝ≥0 := max ⟨8 / τ, by positivity⟩ 1
    let Lfactor := (lip + Fintype.card A * Lsite) * Lspatial
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * bufferRadius)) * Lcoord
    let Lg := max ((Lfactor * max 1 Lcoord) * max 1 (M : ℝ≥0)) (4 * M)
    let Lout := Lcut * M + Lg
    ∃ twist : NormalizedPolynomialTwist X (Σ j, J j) M M Lout,
      twist.modulus = M ∧ twist.cover = M ∧
      (∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
          (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ),
        (∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (basis j) (hb j)
          (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm (deck j)).val =
            physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
          (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        (allocatedBufferedTorusCutoff (R := R) U basis o bufferRadius hbuffer
          (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) : ℂ) *
          ((density
            ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
              forecastNormalizedActiveCoordinates short
                (allocatedFullMixedSiteValue (R := R) U basis w)) : ℂ) *
            star (χ (fun output => (forecastCongruenceOutput (R := ℤ) short u
              (fun j => Sum.elim (w j).2 (deck j)) output : ZMod Nmod))) *
            siteFamilyFactor e k site
              (fun a => ((w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
              (fun a => ((w (selected a).1).2 (selected a).2 : ℝ) /
                basisAxisScale (basis (selected a).1) (selected a).2)) =
          2 * (((cap : ℝ) + 1 : ℝ) : ℂ) * twist.eval physicalN poly u) ∧
      (∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (_hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ),
        allocatedBufferedTorusCutoff (R := R) U basis o bufferRadius hbuffer
          (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) = 0 →
        twist.eval physicalN poly u = 0) := by
  intro Lspatial Lfactor Lcoord Lcut Lg Lout
  obtain ⟨mask, F, _, _, _, hvalue, twist, hmodulus, hcover, htwist⟩ :=
    exists_forecastDensityBufferedTwist (X := X)
      B U basis hR S density cap lip hbound hLips selected hR1 χ M hM e he k site hd base physicalN τ hτ
      o bW hb Cforward hforward K hK M (dvd_refl M)
      bufferRadius hbuffer Cinv hCinv hchart hbudget
  have hcut (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ) :
      (allocatedBufferedTorusCutoff (R := R) U basis o bufferRadius hbuffer
        (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) : ℂ) =
      allocatedBufferedSiteChartFactor B U basis S o hb bW M bufferRadius hbuffer
        (fun _ => 1) (physicalSingleSiteValue U M poly hpoly (fun i => (u i : ℝ))) := by
    simpa only [physicalSingleSiteValue_ambient] using
      allocatedBufferedTorusCutoff_eq_siteChart U basis o bufferRadius hbuffer
        hR Cinv hCinv hchart hbudget B S hb bW M
        (physicalSingleSiteValue U M poly hpoly (fun i => (u i : ℝ)))
  refine ⟨twist, hmodulus, hcover, ?_, ?_⟩
  · intro poly hpoly u w deck hdeck hquarter
    have hy : (fun j (_ : Unit) => QuotientAddGroup.mk ((M : ℝ)⁻¹ •
        physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j)) =
        physicalSingleSiteValue U M poly hpoly (fun i => (u i : ℝ)) := by
      funext j t
      cases t
      exact (physicalSingleSiteValue_eq_mk U poly hpoly M _ j).symm
    have hbuf := forecastBufferedCoveredSiteFactor_integer_deck
      B U basis S o hb bW M bufferRadius hbuffer F
      (fun i => (u i : ℝ) / physicalN i) w deck
      (physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ))) hdeck hquarter
    dsimp only at hbuf
    rw [hy, ← hcut poly hpoly u] at hbuf
    rw [hvalue u deck w]
    calc
      _ = (((cap : ℝ) + 1 : ℝ) : ℂ) * star (mask (fun i => (u i : ZMod M))) *
          forecastBufferedCoveredSiteFactor B U basis S o hb bW M bufferRadius hbuffer M F
            (fun i => (u i : ℝ) / physicalN i)
            (physicalSingleSiteValue U M poly hpoly (fun i => (u i : ℝ))) := by
        rw [hbuf]
        ring
      _ = _ := htwist poly hpoly u
  · intro poly hpoly u hzero
    have hsite : allocatedBufferedSiteChartFactor B U basis S o hb bW M bufferRadius hbuffer
        (fun _ => 1) (physicalSingleSiteValue U M poly hpoly (fun i => (u i : ℝ))) = 0 := by
      rw [← hcut poly hpoly u, hzero, Complex.ofReal_zero]
    have hbuf := forecastBufferedCoveredSiteFactor_zero_of_cutoff_zero
      B U basis S o hb bW M bufferRadius hbuffer M F
      (fun i => (u i : ℝ) / physicalN i)
      (physicalSingleSiteValue U M poly hpoly (fun i => (u i : ℝ))) hsite
    have ht := htwist poly hpoly u
    rw [hbuf, mul_zero] at ht
    have hH : (2 * (((cap : ℝ) + 1 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (show (2 : ℝ) * ((cap : ℝ) + 1) ≠ 0 by positivity)
    exact (mul_eq_zero.mp ht.symm).resolve_left hH

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)

variable (density : ((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ) → ℝ)
variable (cap lip : ℝ≥0)
variable (hbound : ∀ y, |density y| ≤ (cap : ℝ)) (hLips : LipschitzWith lip density)

noncomputable def forecastDensityNormalizedAtom
    {A Site : Type*} [Fintype A]
    {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
    (selected : A → Σ j : Fin m, Fin (n j))
    {Nmod : ℕ} [NeZero Nmod]
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X Eout short) → ZMod Nmod) ℂ)
    (e : A → ScalarSiteExpansion Site) (k : ∀ a, (e a).Term) (site : Site)
    (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)
    (u : X → ℤ) (deck : ∀ j, Eout j → ℤ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) : ℂ :=
  ((density
    ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
      forecastNormalizedActiveCoordinates short
        (allocatedFullMixedSiteValue (R := R) U basis w)) : ℂ) *
    star (χ (fun output => (forecastCongruenceOutput (R := ℤ) short u
      (fun j => Sum.elim (w j).2 (deck j)) output : ZMod Nmod))) *
    siteFamilyFactor e k site
      (fun a => ((w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
      (fun a => ((w (selected a).1).2 (selected a).2 : ℝ) /
        basisAxisScale (basis (selected a).1) (selected a).2)) /
    (((cap : ℝ) + 1 : ℝ) : ℂ)

include hR hbound hLips in
theorem exists_forecastDensityBufferedNativeExpansion
    {A Site Term : Type*} [Fintype A] [Fintype Term]
    {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
    (selected : A → Σ j : Fin m, Fin (n j))
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    {Nmod : ℕ} [NeZero Nmod]
    (χ : Term → AddChar (Sigma (AllocatedCongruenceRankOutput X Eout short) → ZMod Nmod) ℂ)
    (e : Term → A → ScalarSiteExpansion Site)
    {Tsite Dsite Csite Hsite : Term → A → ℝ} {Lsite : ℝ≥0}
    (he : ∀ t a, (e t a).Bounds (Tsite t a) (Dsite t a) (Csite t a) Lsite (Hsite t a))
    (k : ∀ t a, (e t a).Term) (site : Site)
    (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ) (hτ : 0 < τ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤
      Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (bufferRadius : ℝ≥0) (hbuffer : 0 < bufferRadius)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      Cinv j * ‖v‖)
    (hbudget : ∀ j, Cinv j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (bufferRadius : ℝ) * R j)) ≤ 1 / 4) :
    let Lspatial : ℝ≥0 := max ⟨8 / τ, by positivity⟩ 1
    let Lfactor := (lip + Fintype.card A * Lsite) * Lspatial
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * bufferRadius)) * Lcoord
    let period := fun t => orderOf (χ t) * commonSitePeriod (e t) (k t)
    ∀ {P : ℝ}, 0 ≤ P →
      (∀ t, (period t : ℝ) ≤ Real.exp P) →
      (Lfactor : ℝ) ≤ Real.exp P → (Lcoord : ℝ) ≤ Real.exp P →
      (Lcut : ℝ) ≤ Real.exp P →
    ∃ twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * P + 3)) (Real.exp (3 * P + 3))
        ⟨Real.exp (3 * P + 3), Real.exp_nonneg _⟩,
      (∀ t, (twists t).modulus = period t ∧ (twists t).cover = period t) ∧
      ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (hpoly : ∀ j v, coefficients (poly j) v ∈ U j)
        (coefficient : Term → ℂ) (target : (X → ℤ) → ℂ) (mass ε : ℝ),
        (∑ t, ‖coefficient t‖) ≤ mass → 0 ≤ ε →
        (∀ u, target u ≠ 0 → allocatedBufferedTorusCutoff (R := R) U basis o
          bufferRadius hbuffer
          (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) = 1) →
        (∀ (u : X → ℤ) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ))
          (deck : ∀ j, Eout j → ℤ),
          (∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (basis j) (hb j)
            (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm (deck j)).val =
              physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j) →
          (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
            (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
          ‖target u - ∑ t, coefficient t *
            forecastDensityNormalizedAtom B U basis S density cap selected (χ t) (e t) (k t) site
              base physicalN τ u deck w‖ ≤ ε) →
        (∑ t, ‖(2 : ℂ) * coefficient t‖) ≤ 2 * mass ∧
        ∀ u, ‖target u - ∑ t, ((2 : ℂ) * coefficient t) *
          (twists t).eval physicalN poly u‖ ≤ ε := by
  intro Lspatial Lfactor Lcoord Lcut period P hP hperiod hfactor hcoord hcut
  have hone (t : Term) : ∃ twist : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * P + 3)) (Real.exp (3 * P + 3))
        ⟨Real.exp (3 * P + 3), Real.exp_nonneg _⟩,
      twist.modulus = period t ∧ twist.cover = period t ∧
      (∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
          (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ),
        (∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (basis j) (hb j)
          (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm (deck j)).val =
            physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
          (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        (allocatedBufferedTorusCutoff (R := R) U basis o bufferRadius hbuffer
          (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) : ℂ) *
          forecastDensityNormalizedAtom B U basis S density cap selected (χ t) (e t) (k t) site
            base physicalN τ u deck w = 2 * twist.eval physicalN poly u) ∧
      (∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (_hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ),
        allocatedBufferedTorusCutoff (R := R) U basis o bufferRadius hbuffer
          (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) = 0 →
        twist.eval physicalN poly u = 0) := by
    have hpos : 0 < period t := Nat.mul_pos (zmod_character_order_pos (χ t))
      (commonSitePeriod_pos (e t) (he t) (k t))
    let _ : NeZero (period t) := ⟨hpos.ne'⟩
    obtain ⟨twist, hmod, hcover, hvalue, hzero⟩ :=
      exists_forecastDensityBufferedPhysicalAtom (X := X)
        B U basis hR S density cap lip hbound hLips selected hR1 (χ t) (period t) (dvd_mul_right _ _)
        (e t) (he t) (k t) site
        (fun a => (commonSitePeriod_dvd (e t) (k t) a).trans (dvd_mul_left _ _))
        base physicalN τ hτ o bW hb Cforward hforward K hK
        bufferRadius hbuffer Cinv hCinv hchart hbudget
    have hp' : (period t : ℝ) ≤ Real.exp (3 * P + 3) :=
      (hperiod t).trans (Real.exp_le_exp.mpr (by linarith))
    have hLip := forecastBufferedTwist_lipschitz_exp_bound hP
      (period t) Lfactor Lcoord Lcut (hperiod t) hfactor hcoord hcut
    let result : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * P + 3)) (Real.exp (3 * P + 3))
        ⟨Real.exp (3 * P + 3), Real.exp_nonneg _⟩ :=
      twist.mono hp' hp' (show _ ≤ (⟨Real.exp (3 * P + 3), Real.exp_nonneg _⟩ : ℝ≥0)
        from hLip)
    refine ⟨result, hmod, hcover, ?_, hzero⟩
    intro poly hpoly u w deck hdeck hquarter
    have h := hvalue poly hpoly u w deck hdeck hquarter
    have hH : ((((cap : ℝ) + 1 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (show (cap : ℝ) + 1 ≠ 0 by positivity)
    unfold forecastDensityNormalizedAtom
    rw [← mul_div_assoc, h]
    dsimp only [result, NormalizedPolynomialTwist.eval_mono]
    field_simp
    rfl
  choose twists hmod hcover hvalue hzero using hone
  refine ⟨twists, fun t => ⟨hmod t, hcover t⟩, ?_⟩
  intro poly hpoly coefficient target mass ε hmass hε hkeep herror
  refine ⟨forecastPhysicalBufferedCoefficientMass coefficient hmass, ?_⟩
  let cutoff := fun u : X → ℤ => allocatedBufferedTorusCutoff (R := R) U basis o
    bufferRadius hbuffer
    (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle))
  let Good := fun (u : X → ℤ)
      (v : (∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) × (∀ j, Eout j → ℤ)) =>
    (∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (basis j) (hb j)
      (orthonormalMixedChart (o j) (v.1 j)) + ((bW j).equivFun.symm (v.2 j)).val =
        physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j) ∧
    (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
      (orthonormalMixedChart (o j) (v.1 j)) i| ≤ 1 / 4)
  apply forecastPhysicalBufferedError target coefficient
    (fun t u v => forecastDensityNormalizedAtom B U basis S density cap selected (χ t) (e t) (k t) site base physicalN τ u v.2 v.1)
    cutoff (fun t u => (twists t).eval physicalN poly u) Good hε
  · intro u
    exact allocatedBufferedTorusCutoff_range U basis o bufferRadius hbuffer hR
      Cinv hCinv hchart hbudget _
  · intro u hu
    obtain ⟨w, deck, hd, hq⟩ := exists_forecast_physical_quarter_recovery B U basis S o hb bW
      bufferRadius hbuffer hR Cinv hCinv hchart hbudget poly hpoly
      (fun i => (u i : ℝ)) hu
    exact ⟨(w, deck), hd, hq⟩
  · intro t u v hv
    exact hvalue t poly hpoly u v.1 v.2 hv.1 hv.2
  · intro t u hu
    exact hzero t poly hpoly u hu
  · exact hkeep
  · intro u v hv
    exact herror u v.1 v.2 hv.1 hv.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} [Fintype A] (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

private theorem forecast_density_physical_atom_reassociate (d c f h : ℂ) :
    d * c * f / h = (c * (d / h)) * f := by ring

theorem forecastDensityPhysicalApproximation
    {Term Site : Type*} [Fintype Term]
    (χ : Term → AddChar (Out → ZMod N) ℂ)
    (e : Term → A → ScalarSiteExpansion Site) (k : ∀ t a, (e t a).Term) (site : Site)
    (coefficient : Term → ℂ) (cap : ℝ≥0) {ε : ℝ}
    (herror : ∀ (z : A → ℤ) (out : Out → ZMod N)
        (y : ((Spatial → ℝ) × (Active → ℝ))),
      ‖(density y : ℂ) * (rationalInactiveForecast law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N volume (fun a _ => z a) out : ℂ) -
        ∑ t, coefficient t * ((star (χ t out) * ((density y : ℂ) /
          (((cap : ℝ) + 1 : ℝ) : ℂ))) *
          siteFamilyFactor (e t) (k t) site
            (fun a => (z a : ZMod ((e t a).period (k t a))))
            (fun a => (z a : ℝ) / basisAxisScale (basis (selected a).1) (selected a).2))‖ ≤ ε)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ)
    (hdeck : ∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (basis j) (hb j)
      (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm (deck j)).val =
        physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j)
    (hquarter : ∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
      (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) :
    ‖forecastDensityPhysicalTarget B U basis S density selected sample x active Y N volume
        base physicalN τ o hb bW poly hpoly u -
      ∑ t, coefficient t * forecastDensityNormalizedAtom B U basis S density cap selected
        (χ t) (e t) (k t) site base physicalN τ u deck w‖ ≤ ε := by
  rw [forecastDensityPhysicalTarget_integer_deck B U basis S density selected sample x active Y
    N volume base physicalN τ o hb bW poly hpoly u w deck hdeck hquarter]
  have h := herror (fun a => (w (selected a).1).2 (selected a).2)
    (fun output => (forecastCongruenceOutput (R := ℤ) short u
      (fun j => Sum.elim (w j).2 (deck j)) output : ZMod N))
    ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
      forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis w))
  simpa only [forecastDensityPhysicalDeckSource, forecastDensityNormalizedAtom,
    forecast_density_physical_atom_reassociate] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SpatialAffineFullMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {K X R : Type*} [Fintype K] [CommRing R] [Nontrivial R]

noncomputable def affineFramePolynomial (frame : Option K → X → R) (i : X) : MvPolynomial K R :=
  MvPolynomial.C (frame none i) + ∑ k, MvPolynomial.C (frame (some k) i) * MvPolynomial.X k

theorem affineFramePolynomial_degree (frame : Option K → X → R) (i : X) :
    (affineFramePolynomial frame i).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le (by simp)
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_refl])

theorem affineFramePolynomial_support (frame : Option K → X → R) (i : X) :
    affineFramePolynomial frame i ∈ weightedSupportLE (fun _ : K => 1) 1 := by
  apply (mem_weightedSupportLE_iff _ _ _).mpr
  change (affineFramePolynomial frame i).weightedTotalDegree 1 ≤ 1
  rw [MvPolynomial.weightedTotalDegree_one]
  exact affineFramePolynomial_degree frame i

omit [Nontrivial R] in
@[simp] theorem affineFramePolynomial_eval (frame : Option K → X → R) (y : K → R) (i : X) :
    MvPolynomial.aeval y (affineFramePolynomial frame i) =
      frame none i + ∑ k, frame (some k) i * y k := by
  simp [affineFramePolynomial]

omit [Nontrivial R] in
theorem affineFramePolynomial_map {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S)
    (frame : Option K → X → R) (i : X) :
    MvPolynomial.map φ (affineFramePolynomial frame i) =
      affineFramePolynomial (fun k i => φ (frame k i)) i := by
  simp [affineFramePolynomial]

end Erdos3

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel

open VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators TensorProduct

variable {X K : Type} [Fintype K] {s D E m : ℕ} {A : PolynomialPatch X s (D + E)}

theorem exists_freeze_prepared_affine (F : A.LowestLayerModel m)
    (L : RankPreparationFamily X (Fin D) m)
    (ip : Fin D → MvPolynomial X ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c : Fin D → ℝ) (err : VectorPolynomial X ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + err)
    (frame : Option K → X → ℤ)
    (β : ∀ u, (L u).Coord → MvPolynomial K ℤ)
    (hβ : ∀ u i, (β u i).totalDegree ≤ u.val + 1)
    (center : ∀ u, (L u).Coord → ℝ) (ε : Fin m → ℝ) (hε : ∀ u, 0 ≤ ε u)
    {δ : ℝ} (hδ : 0 ≤ δ) (Ω : Set (K → ℝ))
    (hinteger : ∀ x ∈ Ω, ∃ z : K → ℤ, x = fun i => (z i : ℝ))
    (hsmall : ∀ x ∈ Ω, ∀ u i,
      |VectorPolynomial.eval (fun v => (frame none v : ℝ) + ∑ k, (frame (some k) v : ℝ) * x k)
        (L u).poly i - center u i -
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β u i))| ≤ ε u)
    (herr : ∀ x ∈ Ω, ∀ i,
      |VectorPolynomial.eval (fun v => (frame none v : ℝ) + ∑ k, (frame (some k) v : ℝ) * x k)
        err i| ≤ δ)
    (x₀ : K → ℝ) (hx₀ : x₀ ∈ Ω) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots
      (fun v => (frame none v : ℝ) + ∑ k, (frame (some k) v : ℝ) * x₀ k)).residual bref) ≠ 0)
    (hbudget : (D : ℝ) * (2 * ((∑ u, (Fintype.card (L u).Coord : ℝ) * ε u) + δ)) < 1 / 12) :
    ∃ A' : PolynomialPatch K s E,
      A'.kernel.lip = A.kernel.lip ∧
      (∀ i, A'.weight i = A.weight (i.natAdd D)) ∧
      ∀ x ∈ Ω, dist (A.value
          (fun v => (frame none v : ℝ) + ∑ k, (frame (some k) v : ℝ) * x k)) (A'.value x) ≤
        A.kernel.lip * ((D : ℝ) * (2 * ((∑ u, (Fintype.card (L u).Coord : ℝ) * ε u) + δ))) := by
  let fi := affineFramePolynomial frame
  let f := affineFramePolynomial (fun k v => (frame k v : ℝ))
  have hf : ∀ v, f v ∈ weightedSupportLE (fun _ : K => 1) 1 :=
    affineFramePolynomial_support _
  have hmap : (fun v => MvPolynomial.map (Int.castRingHom ℝ) (fi v)) = f :=
    funext (affineFramePolynomial_map (Int.castRingHom ℝ) frame)
  let L' := L.pullback f
  let ip' := fun i => MvPolynomial.aeval fi (ip i)
  have hip' : ∀ i, (ip' i).totalDegree ≤ m := by
    intro i
    exact (aeval_polynomial_totalDegree_le (ip i) fi (hip i) (affineFramePolynomial_degree frame)).trans_eq
      (Nat.mul_one m)
  have hpull : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) (F.reparam f hf).normalizedOrigin =
      L'.polynomial + integerCoordinates ip' + (1 ⊗ₜ[ℝ] c) + substitute f err := by
    have he := L.pullback_identity
      (VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin) err ip c hprepare fi
    dsimp only at he
    rw [hmap, substitute_ofCoordinates] at he
    have hn : (F.reparam f hf).normalizedOrigin =
        fun i => MvPolynomial.aeval f (F.normalizedOrigin i) :=
      funext (reparam_normalizedOrigin F f hf)
    rw [hn]
    exact he
  have href' : (A.reparam f hf).kernel.value
      (((A.reparam f hf).form.slots x₀).residual bref) ≠ 0 := by
    change A.kernel.value (((A.form.reparam f hf).slots x₀).residual bref) ≠ 0
    rw [PolynomialSlots.reparam_slots]
    simpa only [f, affineFramePolynomial_eval] using href
  obtain ⟨A', hLip, hweight, hval⟩ := (F.reparam f hf).exists_freeze_prepared L' ip' hip' c
    (substitute f err) hpull β hβ center ε hε hδ Ω hinteger
    (by
      intro x hx u i
      change |VectorPolynomial.eval x (substitute f (L u).poly) i - center u i -
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β u i))| ≤ ε u
      rw [eval_substitute]
      simpa only [f, affineFramePolynomial_eval] using hsmall x hx u i)
    (by simpa only [eval_substitute, f, affineFramePolynomial_eval] using herr)
    x₀ hx₀ bref href' hbudget
  refine ⟨A', hLip, hweight, ?_⟩
  intro x hx
  have hv := hval x hx
  rw [PolynomialPatch.reparam_value] at hv
  change dist (A.value (fun v => MvPolynomial.aeval x (f v))) (A'.value x) ≤
    A.kernel.lip * ((D : ℝ) * (2 * ((∑ u, (Fintype.card (L u).Coord : ℝ) * ε u) + δ))) at hv
  simpa only [f, affineFramePolynomial_eval] using hv

end Erdos3.PolynomialPatch.LowestLayerModel

end

section

namespace Erdos3

open scoped BigOperators TensorProduct
open VectorPolynomial

namespace RankPreparationLayer

variable {I J K : Type}

theorem pullback_value [DecidableEq J] (L : RankPreparationLayer I J)
    (f : I → MvPolynomial K ℝ) (x : K → ℝ) :
    (L.pullback f).value x = L.value (fun i => MvPolynomial.aeval (R := ℝ) x (f i)) :=
  congrArg (coordinateCopySum L.label) (eval_substitute f x L.poly)

end RankPreparationLayer

namespace RankPreparationFamily

variable {I J K : Type} {s : ℕ}

@[simp] theorem pullback_potential (L : RankPreparationFamily I J s)
    (f : I → MvPolynomial K ℝ) : (L.pullback f).potential = L.potential := rfl

theorem pullback_value [DecidableEq J] (L : RankPreparationFamily I J s)
    (f : I → MvPolynomial K ℝ) (x : K → ℝ) :
    (L.pullback f).value x = L.value (fun i => MvPolynomial.aeval (R := ℝ) x (f i)) := by
  apply Finset.sum_congr rfl
  intro i _
  exact (L i).pullback_value f x

theorem Sized.pullback {L : RankPreparationFamily I J s} {D t : ℕ}
    (h : L.Sized D t) (f : I → MvPolynomial K ℝ) : (L.pullback f).Sized D t := h

theorem PreparedHeights.pullback {L : RankPreparationFamily I J s} {p : ℝ} {R : ℕ}
    (hL : L.PreparedHeights p R) (f : I → MvPolynomial K ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) : (L.pullback f).PreparedHeights p R :=
  fun i => (hL i).pullback f hf

end RankPreparationFamily

theorem prepared_polynomial_identity_pullback {I J K : Type} [Fintype J] [DecidableEq J]
    {s : ℕ} (P : VectorPolynomial I ℝ (J → ℝ)) (L : RankPreparationFamily I J s)
    (ip : J → MvPolynomial I ℤ) (c : J → ℝ) (E : VectorPolynomial I ℝ (J → ℝ))
    (hid : P = L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + E)
    (f : I → MvPolynomial K ℝ) :
    substitute f P = (L.pullback f).polynomial + substitute f (integerCoordinates ip) +
      (1 ⊗ₜ[ℝ] c) + substitute f E := by
  rw [hid, map_add, map_add, map_add, substitute_tmul, map_one,
    RankPreparationFamily.pullback_polynomial]

theorem affineFramePolynomial_eq_parameter {I K : Type*} [Fintype K]
    (frame : Option K → I → ℝ) :
    affineFramePolynomial frame = affineParameterSubstitution frame := by
  funext i
  rfl

theorem integer_affineFramePolynomial_map {I K : Type*} [Fintype K]
    (frame : Option K → I → ℤ) :
    (fun i => MvPolynomial.map (Int.castRingHom ℝ) (affineFramePolynomial frame i)) =
      affineParameterSubstitution (fun k i => (frame k i : ℝ)) := by
  funext i
  exact affineFramePolynomial_map (Int.castRingHom ℝ) frame i

theorem integer_affineFramePolynomial_aeval_degree {I K : Type*} [Fintype K]
    (frame : Option K → I → ℤ) (p : MvPolynomial I ℤ) {d : ℕ}
    (hp : p.totalDegree ≤ d) :
    (MvPolynomial.aeval (affineFramePolynomial frame) p).totalDegree ≤ d := by
  exact (aeval_polynomial_totalDegree_le p (affineFramePolynomial frame) hp
    (affineFramePolynomial_degree frame)).trans_eq (Nat.mul_one d)

theorem RankPreparationFamily.pullback_affine_identity {I J K : Type}
    [Fintype J] [DecidableEq J] [Fintype K] {s : ℕ}
    (L : RankPreparationFamily I J s) (P E : VectorPolynomial I ℝ (J → ℝ))
    (ip : J → MvPolynomial I ℤ) (c : J → ℝ)
    (hid : P = L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + E)
    (frame : Option K → I → ℤ) :
    let f := affineParameterSubstitution (fun k i => (frame k i : ℝ))
    substitute f P = (L.pullback f).polynomial +
      integerCoordinates (fun j => MvPolynomial.aeval (affineFramePolynomial frame) (ip j)) +
      (1 ⊗ₜ[ℝ] c) + substitute f E := by
  dsimp only
  have h := L.pullback_identity P E ip c hid (affineFramePolynomial frame)
  dsimp only at h
  rw [integer_affineFramePolynomial_map] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {K X : Type*} [Fintype K]

theorem affineFramePolynomial_top_one (frame : Option K → X → ℝ) (x : X) :
    homogeneousComponent 1 (affineFramePolynomial frame x) =
      ∑ k, C (frame (some k) x) * MvPolynomial.X k := by
  rw [affineFramePolynomial, map_add,
    homogeneousComponent_eq_zero 1 (C (frame none x)) (by simp), zero_add,
    map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [homogeneousComponent_C_mul,
    homogeneousComponent_eq_self (isHomogeneous_X ℝ k)]

theorem scaleMvPolynomialAxes_affineFrame_top_one
    (frame : Option K → X → ℝ) (T : K → ℝ) (x : X) :
    scaleMvPolynomialAxes T (homogeneousComponent 1 (affineFramePolynomial frame x)) =
      ∑ k, C (frame (some k) x * T k) * MvPolynomial.X k := by
  apply MvPolynomial.funext
  intro y
  rw [scaleMvPolynomialAxes_eval, affineFramePolynomial_top_one]
  simp only [eval_sum, map_mul, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem scaleMvPolynomialAxes_C_mul {ι : Type*}
    (T : ι → ℝ) (c : ℝ) (p : MvPolynomial ι ℝ) :
    scaleMvPolynomialAxes T (C c * p) = C c * scaleMvPolynomialAxes T p := by
  apply MvPolynomial.funext
  intro y
  simp only [scaleMvPolynomialAxes_eval, map_mul, eval_C]

theorem spatialAffineTop_mass_le
    (frame : Option K → X → ℝ) (T : K → ℝ) (hT : ∀ k, 0 ≤ T k) (x : X) :
    realPolynomialMass
      (scaleMvPolynomialAxes T (homogeneousComponent 1 (affineFramePolynomial frame x))) ≤
        ∑ k, |frame (some k) x| * T k := by
  rw [scaleMvPolynomialAxes_affineFrame_top_one]
  apply (realPolynomialMass_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  have h := realPolynomialMass_C_mul_le (frame (some k) x * T k) (MvPolynomial.X k)
  simpa only [realPolynomialMass_X, mul_one, abs_mul, abs_of_nonneg (hT k)] using h

theorem spatialAffineTop_inv_mul_mass_le
    (frame : Option K → X → ℝ) (T : K → ℝ) (hT : ∀ k, 0 ≤ T k)
    (x : X) (N : ℝ) (hN : 0 < N) :
    realPolynomialMass (C N⁻¹ *
      scaleMvPolynomialAxes T (homogeneousComponent 1 (affineFramePolynomial frame x))) ≤
        N⁻¹ * ∑ k, |frame (some k) x| * T k := by
  apply (realPolynomialMass_C_mul_le _ _).trans
  rw [abs_of_pos (inv_pos.mpr hN)]
  exact mul_le_mul_of_nonneg_left (spatialAffineTop_mass_le frame T hT x)
    (inv_nonneg.mpr hN.le)

theorem spatialAffineTop_scaled_inv_mul_mass_le
    (frame : Option K → X → ℝ) (T : K → ℝ) (hT : ∀ k, 0 ≤ T k)
    (x : X) (N : ℝ) (hN : 0 < N) :
    realPolynomialMass (scaleMvPolynomialAxes T
      (C N⁻¹ * homogeneousComponent 1 (affineFramePolynomial frame x))) ≤
        N⁻¹ * ∑ k, |frame (some k) x| * T k := by
  rw [scaleMvPolynomialAxes_C_mul]
  exact spatialAffineTop_inv_mul_mass_le frame T hT x N hN

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {K X : Type*} [Fintype K]

theorem scaleMvPolynomialAxes_affineFrame_eq_const_add_top
    (frame : Option K → X → ℝ) (T : K → ℝ) (x : X) :
    scaleMvPolynomialAxes T (affineFramePolynomial frame x) =
      C (frame none x) +
        scaleMvPolynomialAxes T
          (homogeneousComponent 1 (affineFramePolynomial frame x)) := by
  apply MvPolynomial.funext
  intro y
  rw [affineFramePolynomial_top_one]
  simp only [scaleMvPolynomialAxes_eval, affineFramePolynomial,
    map_add, eval_C, eval_sum, map_mul, eval_X]

theorem spatialAffineFull_mass_le
    (frame : Option K → X → ℝ) (T : K → ℝ) (hT : ∀ k, 0 ≤ T k) (x : X) :
    realPolynomialMass (scaleMvPolynomialAxes T (affineFramePolynomial frame x)) ≤
      |frame none x| + ∑ k, |frame (some k) x| * T k := by
  rw [scaleMvPolynomialAxes_affineFrame_eq_const_add_top]
  exact (realPolynomialMass_add_le _ _).trans
    (add_le_add (le_of_eq (realPolynomialMass_C _))
      (spatialAffineTop_mass_le frame T hT x))

theorem spatialAffineFull_inv_mul_mass_le
    (frame : Option K → X → ℝ) (T : K → ℝ) (hT : ∀ k, 0 ≤ T k)
    (x : X) (N : ℝ) (hN : 0 < N) :
    realPolynomialMass (C N⁻¹ *
      scaleMvPolynomialAxes T (affineFramePolynomial frame x)) ≤
        |frame none x| / N + N⁻¹ * ∑ k, |frame (some k) x| * T k := by
  apply (realPolynomialMass_C_mul_le _ _).trans
  rw [abs_of_pos (inv_pos.mpr hN)]
  calc
    _ ≤ N⁻¹ * (|frame none x| + ∑ k, |frame (some k) x| * T k) :=
      mul_le_mul_of_nonneg_left (spatialAffineFull_mass_le frame T hT x)
        (inv_nonneg.mpr hN.le)
    _ = _ := by ring

theorem spatialAffineFull_scaled_inv_mul_mass_le
    (frame : Option K → X → ℝ) (T : K → ℝ) (hT : ∀ k, 0 ≤ T k)
    (x : X) (N : ℝ) (hN : 0 < N) :
    realPolynomialMass (scaleMvPolynomialAxes T
      (C N⁻¹ * affineFramePolynomial frame x)) ≤
        |frame none x| / N + N⁻¹ * ∑ k, |frame (some k) x| * T k := by
  rw [scaleMvPolynomialAxes_C_mul]
  exact spatialAffineFull_inv_mul_mass_le frame T hT x N hN

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedLayerScore
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialPatch
open scoped BigOperators

theorem exists_contributing_site_of_pos_score
    {X Ω : Type*} [Fintype Ω] {s d : ℕ}
    (A : PolynomialPatch X s d) (t : Ω → X → ℝ) (score : Ω → ℝ)
    (hscore : 0 < 𝔼 u, score u * A.value (t u)) :
    ∃ u b, A.kernel.value ((A.form.slots (t u)).residual b) ≠ 0 := by
  classical
  by_contra h
  have hz (u : Ω) : A.value (t u) = 0 := by
    have hzero : ∀ b, A.kernel.value ((A.form.slots (t u)).residual b) = 0 := by
      intro b
      by_contra hb
      exact h ⟨u, b, hb⟩
    simp only [value, TriangularSlots.patchValue, hzero, tsum_zero]
  simp [hz] at hscore

namespace LowestLayerModel
open VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

theorem exists_freeze_prepared_score
    {X Ω : Type} [Fintype Ω] {s D E m : ℕ} {A : PolynomialPatch X s (D + E)}
    (F : A.LowestLayerModel m) (L : RankPreparationFamily X (Fin D) m)
    (ip : Fin D → MvPolynomial X ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c : Fin D → ℝ) (err : VectorPolynomial X ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + err)
    (β : ∀ u, (L u).Coord → MvPolynomial X ℤ)
    (hβ : ∀ u i, (β u i).totalDegree ≤ u.val + 1)
    (center : ∀ u, (L u).Coord → ℝ) (ε : Fin m → ℝ) (hε : ∀ u, 0 ≤ ε u)
    {δ σ : ℝ} (hδ : 0 ≤ δ) (hσ : 0 < σ) (domain : Set (X → ℝ))
    (hinteger : ∀ x ∈ domain, ∃ z : X → ℤ, x = fun i => (z i : ℝ))
    (hsmall : ∀ x ∈ domain, ∀ u i, |VectorPolynomial.eval x (L u).poly i - center u i -
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β u i))| ≤ ε u)
    (herr : ∀ x ∈ domain, ∀ i, |VectorPolynomial.eval x err i| ≤ δ)
    (hbudget : (D : ℝ) * (2 * ((∑ u, (Fintype.card (L u).Coord : ℝ) * ε u) + δ)) < 1 / 12)
    (hscoreBudget : A.kernel.lip *
      ((D : ℝ) * (2 * ((∑ u, (Fintype.card (L u).Coord : ℝ) * ε u) + δ))) ≤ σ / 16)
    (t : Ω → X → ℝ) (ht : ∀ u, t u ∈ domain) (score : Ω → ℝ)
    (hscoreBound : ∀ u, |score u| ≤ 1)
    (hscore : σ / 2 ≤ 𝔼 u, score u * A.value (t u)) :
    ∃ A' : PolynomialPatch X s E,
      A'.kernel.lip = A.kernel.lip ∧
      (∀ i, A'.weight i = A.weight (i.natAdd D)) ∧
      7 * σ / 16 ≤ 𝔼 u, score u * A'.value (t u) := by
  obtain ⟨u₀, bref, href⟩ := A.exists_contributing_site_of_pos_score t score
    ((half_pos hσ).trans_le hscore)
  let : Nonempty Ω := ⟨u₀⟩
  obtain ⟨A', hLip, hweight, hclose⟩ := F.exists_freeze_prepared L ip hip c err hprepare
    β hβ center ε hε hδ domain hinteger hsmall herr (t u₀) (ht u₀) bref href hbudget
  refine ⟨A', hLip, hweight, ?_⟩
  have hcompare : (𝔼 u, score u * A.value (t u)) ≤
      (𝔼 u, score u * A'.value (t u)) + σ / 16 := by
    calc
      _ ≤ 𝔼 u, (score u * A'.value (t u) + σ / 16) := by
        apply Finset.expect_le_expect
        intro u _
        exact unit_weight_score_error (hscoreBound u) ((hclose (t u) (ht u)).trans hscoreBudget)
      _ = _ := by rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  linarith

end LowestLayerModel
end Erdos3.PolynomialPatch

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedOriginalSampleCongruenceOutput
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical
open BooleanCubeKernel

variable {m : ℕ} {G X : Type*} [Fintype G]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S

def allocatedOriginalSampleCongruenceProjection
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (j : Fin m) (a : AllocatedDegreeActiveAxis short j) :
    BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ :=
  match a.val with
  | .inl _ => fun _ => 0
  | .inr i => (sample j).2 i

noncomputable def allocatedOriginalSampleDeckValue
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty sides)
    (j : Fin m) (e : E j) : ℤ :=
  MvPolynomial.eval (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
    (modularBoundedCoefficientPolynomial (j.val + 1) (fun d => deck j d e))

theorem allocatedOriginalSampleDeckValue_residue
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (q : ℕ) (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty sides)
    (j : Fin m) :
    coefficientDeckJetMap
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y)
      (fun (_ : Fin m) (_ : Unit) => (∅ : Finset Empty)) q
      (fun j d e => (deck j d e : ZMod q)) j () =
      integerResidueMap (E j) q (allocatedOriginalSampleDeckValue B U basis S deck x y j) := by
  funext e
  simp only [coefficientDeckJetMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
    boundedCoefficientJetMatrix_empty]
  change (∑ d, (boundedSiteMatrix (j.val + 1)
    (fun _ : Unit => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y) () d : ZMod q) *
      (deck j d e : ZMod q)) =
    (allocatedOriginalSampleDeckValue B U basis S deck x y j e : ZMod q)
  simp only [allocatedOriginalSampleDeckValue, modularBoundedCoefficientPolynomial,
    map_sum, MvPolynomial.eval_monomial, Finsupp.prod, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro d _
  exact mul_comm _ _

theorem allocatedOriginalSample_jointResidueOutput_eq_congruence
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (q : ℕ) (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty sides) :
    allocatedJointResidueOutput B U basis S base noise deck
      (allocatedOriginalSampleCongruenceProjection B U basis S sample) q
      (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q y) =
      fun o => (forecastCongruenceOutput (R := ℤ) short
        (base + integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y) noise)
        (fun j => Sum.elim
          (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x y j).2
          (allocatedOriginalSampleDeckValue B U basis S deck x y j)) o : ZMod q) := by
  rw [allocatedJointResidueOutput_actual]
  have hroot : Sum.elim (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ)) =
      allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y := by
    funext v
    simp only [allocatedPhysicalCubeRoot, zero_add]
  rw [hroot]
  funext o
  apply congrArg (fun z : ℤ => (z : ZMod q))
  rcases o with ⟨j, a | e | i⟩
  · exact spatialRankPolynomial_actual_eval base noise a.val _
  · rfl
  · change MvPolynomial.eval _ (modularBoundedCoefficientPolynomial _
      ((sample j).2 i.val)) =
      (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x y j).2 i.val
    exact (allocatedOriginalSamplePhysicalMixedValue_integer B U basis S sample x y j i.val).symm

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedFixedPathSlicedRationalDensityComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype T] [Fintype G] [DecidableEq G] [Fintype X]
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

variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => Spatial × (Output → ℝ)
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

include hR hσ in
theorem allocatedFixedPath_sliced_density_residue_comparison
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (HG : G → ℕ) (hHG : ∀ g, 2 ≤ HG g) (cG : G → ℤ)
    (stepG : ℕ) (hstepG : 0 < stepG)
    (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (e : G ≃ X ⊕ (X ⊕ T))
    (h0 : (fixedSpatialKernelBlock e budget (S.value : ℝ) z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e budget (S.value : ℝ) z true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (step H : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (q : ℕ) [NeZero q]
    (hsizeG : ∀ g, q ≤ HG g)
    (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG g) < 1) (hsize : ∀ j, q ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (hδone : δ ≤ 1) (b : ∀ a : Active, B a.val)
    {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)
    (φ : (G → ZMod q) → (Input → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ rG r, LipschitzWith Kφ (φ rG r)) (hφone : ∀ rG r y, ‖φ rG r y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty (HG g) (by have := hHG g; omega))
    let active := FiniteProbabilityWeights.pi (fun j : Input => integerScalarCubeWeights Empty (H j)
      (by have := hH j; omega))
    let embed := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) g =>
      containedProgressionCubeMap Empty S.value (HG g) stepG (cG g) S.positive (hcontainedG g) (x g)
    let density := fixedSpatialKernelSliceOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) z (fun g => (cG g : ℝ) / S.value)
      (fun g => (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) / S.value) h0 h1
      (fun g => ne_of_gt (fixedSpatialKernelProgression_width_pos S.positive
        (show (0 : ℤ) < stepG by exact_mod_cast hstepG) (hHG g))) hB lower width sample
    ‖kernel.complexMean (fun x => active.complexMean (fun v =>
        φ (fun g => ((cG g + (stepG : ℤ) * (x g none : ℤ) : ℤ) : ZMod q))
          (fun j => ((c j + (step j : ℤ) * (v j none : ℤ) : ℤ) : ZMod q))
          (fixedSpatialKernelMap budget (S.value : ℝ) z
            (fun g => ((cG g : ℝ) + (stepG : ℝ) * (x g none : ℝ)) / S.value),
            allocatedOriginalSampleFullSliceMap B U basis S (embed x) u (fun _ _ => 0) (fun _ _ => 1)
              sample (fun j => ((c j : ℝ) + (step j : ℝ) * (v j none : ℝ)) / S.value)))) -
      (FiniteProbabilityWeights.uniform (Input → ZMod q)).complexMean (fun rA =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          ∫ y, φ (fun g => (cG g : ZMod q) + (stepG : ZMod q) * rG g)
            (fun j => (c j : ZMod q) + (step j : ZMod q) * rA j) y
            ∂realDensityMeasure volume density))‖ ≤
      ((∑ j, (q : ℝ) / H j) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ j, (q : ℝ) / H j + K * ε) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ) + Kφ) * ∑ g, (q : ℝ) / HG g := by
  classical
  intro lower width K kernel active embed density
  have hg (a : Active) (p : B a.val × Fin (degree a.val)) :=
    progression_slice_endpoint_geometry (c ⟨a,p⟩) S.positive (hstep _) (hH _)
      hδ (hsubset _) (hdense _)
  have hid (rG : G → ZMod q) (rA : Input → ZMod q) :
      (∫ y, φ rG rA y ∂realDensityMeasure volume density) =
        ∫ k, ∫ v, φ rG rA
          (fixedSpatialKernelMap budget (S.value : ℝ) z
            (fun g => ((cG g : ℝ) + (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) * k g) / S.value),
            allocatedOriginalSampleLiftMap B U basis S lower width sample v)
          ∂unitBoxMeasure Input ∂unitBoxMeasure G := by
    exact fixedSpatialKernelProgressionForecastDensity_iterated_test_integral B U basis hR hσ S
      e budget (S.value : ℝ) z cG (stepG : ℤ) HG
      (by exact_mod_cast hstepG) hHG h0 h1 hB lower width (half_pos hδ)
      (fun a p => (hg a p).2.1) (fun a p => (hg a p).1) sample hs
      (φ rG rA) (hφ rG rA).continuous.measurable (hφone rG rA)
  simp_rw [hid]
  exact allocatedFixedPath_sliced_joint_residue_comparison B U basis hR hσ S u z hz HG
    (fun g => by have := hHG g; omega) cG stepG hstepG hcontainedG sample hs ht hσbound
    step H c hstep hH hδ hsubset hdense q hsizeG hsmallG hsize hsmall hε hmesh
    hδone b hη A hA htail φ hφ hφone

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype T] [Fintype G] [Fintype X]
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

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => Spatial × (Output → ℝ)
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "Ncrt" => (∏ l, primes l ^ exponent l)
local instance slicedDensityCRTNeZero : NeZero Ncrt :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
variable (HP stepP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (cP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
variable (hinsideP : ∀ j (v : Fin (HP j)), 0 ≤ cP j + (stepP j : ℤ) * v.val ∧
  cP j + (stepP j : ℤ) * v.val < allocatedPrincipalSides B U basis S j)
variable (hHP : ∀ j, 0 < HP j)

variable
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (HG : G → ℕ) (hHG : ∀ g, 2 ≤ HG g) (cG : G → ℤ)
    (stepG : ℕ) (hstepG : 0 < stepG)
    (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (e : G ≃ X ⊕ (X ⊕ T))
    (h0 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) z true).det ≠ 0)
    (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
    (sample : (CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n))
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (H : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℕ) (c : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℤ)
    (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (stepG : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (stepG : ℤ) (H j)).card : ℝ))
    (q : ℕ) [NeZero q]
    (hsizeG : ∀ g, q ≤ HG g)
    (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG g) < 1) (hsize : ∀ j, q ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ _j : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)), (stepG : ℝ) / S.value ≤ ε)
    (hδone : δ ≤ 1) (b : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val)
    {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) (Fintype.card {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)
    {Cidx : Type*} (selected : Cidx → Σ j : Fin m, Fin (n j))
    (hshort : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ) (physicalNoise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U basis S.value) j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hp : ∀ l, (primes l).Prime)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (hqN : q ∣ (∏ l, primes l ^ exponent l)) {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : (Cidx → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      ((Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value))) → ZMod q) → (((Σ _ : X, Unit ⊕ Empty) → ℝ) × ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℂ) {Kφ : ℝ≥0}
    (htest : ∀ grid residue, LipschitzWith Kφ (test grid residue))
    (hbound : ∀ grid residue y, ‖test grid residue y‖ ≤ 1)

noncomputable def allocatedFixedPathSlicedForecastDensity : Domain → ℝ :=
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (stepG : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    fixedSpatialKernelSliceOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) z (fun g => (cG g : ℝ) / S.value)
      (fun g => (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) / S.value) h0 h1
      (fun g => ne_of_gt (fixedSpatialKernelProgression_width_pos S.positive
        (show (0 : ℤ) < stepG by exact_mod_cast hstepG) (hHG g))) hB lower width sample

noncomputable def allocatedFixedPathSlicedRationalFiniteMean : ℂ :=
    let kernel := FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty (HG g) (lt_of_lt_of_le (by decide : 0 < 2) (hHG g)))
    let active := FiniteProbabilityWeights.pi (fun j : Input => integerScalarCubeWeights Empty (H j)
      (lt_of_lt_of_le (by decide : 0 < 2) (hH j)))
    let embed := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) g =>
      containedProgressionCubeMap Empty S.value (HG g) stepG (cG g) S.positive (hcontainedG g) (x g)
    let shortLaw := allocatedInactiveAffineIntervalLaw B U basis S HP stepP cP hinsideP hHP
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let φ := fun u rG rA => test (forecastInactiveShortGrid B U basis S selected coeff u)
      (allocatedJointResidueOutput B U basis S base physicalNoise deck projection q rG
        (allocatedPrincipalResidueJoin B U basis S q u rA))
    shortLaw.complexMean (fun u => kernel.complexMean (fun x => active.complexMean (fun v =>
        φ u (fun g => ((cG g + (stepG : ℤ) * (x g none : ℤ) : ℤ) : ZMod q))
          (fun j => ((c j + (stepG : ℤ) * (v j none : ℤ) : ℤ) : ZMod q))
          (fixedSpatialKernelMap budget (S.value : ℝ) z
            (fun g => ((cG g : ℝ) + (stepG : ℝ) * (x g none : ℝ)) / S.value),
            allocatedOriginalSampleFullSliceMap B U basis S (embed x) u (fun _ _ => 0) (fun _ _ => 1)
              sample (fun j => ((c j : ℝ) + (stepG : ℝ) * (v j none : ℝ)) / S.value)))))

noncomputable def allocatedFixedPathSlicedRationalReferenceMean : ℂ :=
    let density := allocatedFixedPathSlicedForecastDensity B U basis S z HG hHG cG stepG hstepG e h0 h1 hB sample H c
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let poly := allocatedForecastPolynomial short base physicalNoise deck projection

    (∑' grid, 𝔼 residue : Out → ZMod Ncrt,
        ((rationalInactiveForecast
          (principalAffineIntervalLaw B degree (allocatedPrincipalSides B U basis S) HP stepP cP hinsideP hHP)
          (fun _ => crtPolynomialInputLaw primes exponent
            (fun l => padicValNat (primes l) stepG) hcoprime
            (fun l v => ((Sum.elim cG c v : ℤ) : ZMod (primes l ^ exponent l))))
          (forecastInactiveFixedOutput B U basis S selected coeff xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) Ncrt)
          Ncrt gridVolume grid residue / gridVolume : ℝ) : ℂ) *
        ∫ y, test grid (fun j => ZMod.castHom hqN (ZMod q) (residue j)) y
          ∂realDensityMeasure volume density)

noncomputable def allocatedFixedPathSlicedResidueReferenceMean : ℂ :=
    let density := allocatedFixedPathSlicedForecastDensity B U basis S z HG hHG cG stepG hstepG e h0 h1 hB sample H c
    let shortLaw := allocatedInactiveAffineIntervalLaw B U basis S HP stepP cP hinsideP hHP
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let φ := fun u rG rA => test (forecastInactiveShortGrid B U basis S selected coeff u)
      (allocatedJointResidueOutput B U basis S base physicalNoise deck projection q rG
        (allocatedPrincipalResidueJoin B U basis S q u rA))
    shortLaw.complexMean (fun u =>
      (FiniteProbabilityWeights.uniform (Input → ZMod q)).complexMean (fun rA =>
      (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
      ∫ y, φ u (fun g => (cG g : ZMod q) + (stepG : ZMod q) * rG g)
        (fun j => (c j : ZMod q) + (stepG : ZMod q) * rA j) y
        ∂realDensityMeasure volume density)))

include hR hσ hs hshort hp hV in
theorem allocatedFixedPathSlicedResidueReferenceMean_eq :
    allocatedFixedPathSlicedResidueReferenceMean B U basis S HP stepP cP hinsideP hHP z HG hHG cG stepG hstepG e h0 h1 hB sample H c q selected base physicalNoise deck projection test =
    allocatedFixedPathSlicedRationalReferenceMean B U basis S primes exponent HP stepP cP hinsideP hHP z HG hHG cG stepG hstepG e h0 h1 hB sample H c q selected xref base physicalNoise deck projection hcoprime hqN (gridVolume := gridVolume) test := by
  classical
  let density := allocatedFixedPathSlicedForecastDensity B U basis S z HG hHG cG stepG hstepG e h0 h1 hB sample H c
  have href := allocatedAffineFixedPath_joint_crtRationalForecast_reference
    B U basis S HP stepP cP hinsideP hHP primes exponent hR hσ selected hshort sample hs xref
    base physicalNoise deck projection stepG (Nat.ne_of_gt hstepG) (Sum.elim cG c)
    hp hcoprime hqN hV
    (fun grid residue => ∫ y, test grid residue y ∂realDensityMeasure volume density)
  dsimp only [allocatedFixedPathSlicedResidueReferenceMean, allocatedFixedPathSlicedRationalReferenceMean]
  exact href

noncomputable def allocatedFixedPathSlicedComparisonError : ℝ :=
    ((∑ j, (q : ℝ) / H j) +
      (2 * ((2 * scalarCubeGridBoundaryConstant Empty +
          (Kφ * allocatedOriginalSampleFullSliceLip B U basis S t : ℝ≥0) * 2) *
        ∑ j, (q : ℝ) / H j + (Kφ * allocatedOriginalSampleFullSliceLip B U basis S t : ℝ≥0) * ε) + 2 * η)) +
    (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ) + Kφ) * ∑ g, (q : ℝ) / HG g

local notation "comparisonError" => allocatedFixedPathSlicedComparisonError B U basis S HG (t := t) H q (ε := ε) (η := η) (Kφ := Kφ)

omit [∀ j, Fintype (E j)] in
include hR hσ hs ht hσbound hδ hsubset hdense hsizeG hsmallG hsize hsmall hε hmesh hδone b hη hA htail htest hbound hz in
theorem allocatedFixedPath_sliced_finite_reference_comparison :
    ‖allocatedFixedPathSlicedRationalFiniteMean B U basis S HP stepP cP hinsideP hHP z HG hHG cG stepG hcontainedG sample H c hH q selected base physicalNoise deck projection test -
    allocatedFixedPathSlicedResidueReferenceMean B U basis S HP stepP cP hinsideP hHP z HG hHG cG stepG hstepG e h0 h1 hB sample H c q selected base physicalNoise deck projection test‖ ≤
    comparisonError := by
  classical
  unfold allocatedFixedPathSlicedRationalFiniteMean allocatedFixedPathSlicedResidueReferenceMean
  dsimp only
  apply ((allocatedInactiveAffineIntervalLaw B U basis S HP stepP cP hinsideP hHP).norm_complexMean_sub_le
    _ _ (fun _ => comparisonError) ?_).trans_eq
    ((allocatedInactiveAffineIntervalLaw B U basis S HP stepP cP hinsideP hHP).mean_const _)
  intro u _
  exact allocatedFixedPath_sliced_density_residue_comparison B U basis hR hσ S u z hz HG hHG cG
    stepG hstepG hcontainedG e h0 h1 hB sample hs ht hσbound
    (fun _ => stepG) H c (fun _ => hstepG) hH hδ hsubset hdense q hsizeG hsmallG hsize hsmall
    hε hmesh hδone b hη A hA htail
    (fun rG rA => test
      (forecastInactiveShortGrid B U basis S selected (allocatedOriginalSampleInactiveCoefficients B selected sample) u)
      (allocatedJointResidueOutput B U basis S base physicalNoise deck projection q rG
        (allocatedPrincipalResidueJoin B U basis S q u rA)))
    (fun rG rA => htest _ _) (fun rG rA y => hbound _ _ y)

include hR hσ hs ht hσbound hδ hsubset hdense hsizeG hsmallG hsize hsmall hε hmesh hδone b hη hA htail hshort hp hV htest hbound hz in
theorem allocatedFixedPath_sliced_rational_density_comparison :
    ‖allocatedFixedPathSlicedRationalFiniteMean B U basis S HP stepP cP hinsideP hHP z HG hHG cG stepG hcontainedG sample H c hH q selected base physicalNoise deck projection test -
    allocatedFixedPathSlicedRationalReferenceMean B U basis S primes exponent HP stepP cP hinsideP hHP z HG hHG cG stepG hstepG e h0 h1 hB sample H c q selected xref base physicalNoise deck projection hcoprime hqN (gridVolume := gridVolume) test‖ ≤ comparisonError := by
  rw [← allocatedFixedPathSlicedResidueReferenceMean_eq B U basis hR hσ S primes exponent
    HP stepP cP hinsideP hHP z HG hHG cG stepG hstepG e h0 h1 hB sample hs H c q selected
    hshort xref base physicalNoise deck projection hp hcoprime hqN hV test]
  exact allocatedFixedPath_sliced_finite_reference_comparison B U basis hR hσ S HP stepP cP
    hinsideP hHP z hz HG hHG cG stepG hstepG hcontainedG e h0 h1 hB sample hs ht hσbound H c hH
    hδ hsubset hdense q hsizeG hsmallG hsize hsmall hε hmesh hδone b hη A hA htail selected
    base physicalNoise deck projection test htest hbound

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedRecoveredSampleSiteChart
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical BigOperators Matrix

variable {K X : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem affineCoefficientCoverSample_emptyJet
    (root : K → ℤ) (D : Matrix Empty K ℤ) (q : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j a, coefficients (poly j) a ∈ U j)
    (z : Option K × X → ℤ) :
    euclideanCoefficientJetMap U root D (fun _ (_ : Unit) => ∅)
      (affineCoefficientCoverSample U poly hm q (fun k x => (z (k,x) : ℝ))) =
      physicalSingleSiteValue U q poly hm (physicalAffineSite root z) := by
  let f : Option K → X → ℝ := fun k x => (z (k,x) : ℝ)
  have hpoint : (fun x => MvPolynomial.aeval (fun k => (root k : ℝ))
      (affineParameterSubstitution f x)) = physicalAffineSite root z := by
    funext x
    rw [affineParameterSubstitution_eval]
    simp [physicalAffineSite, integerSiteValue, Fintype.sum_option, Finset.sum_apply,
      zsmul_eq_mul, mul_comm, f]
  funext j t
  cases t
  let v := substitute (affineParameterSubstitution f)
    (restrictCoefficients (U j) (poly j) (hm j))
  have hv : DegreeLE (1 : K → ℕ) (j.val + 1) v :=
    degreeLE_substitute_affine (affineParameterSubstitution f)
      (affineParameterSubstitution_degree f) _
      (degreeLE_restrictCoefficients (U j) (poly j) (hm j) (hp j))
  have he := congrFun (siteEvaluation_bounded_coefficients (fun _ : Unit => root) v hv) ()
  change eval (fun k => (root k : ℝ)) v =
    ∑ e, (boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e : ℝ) • coefficients v e.val at he
  dsimp only [v] at he
  rw [eval_substitute, hpoint] at he
  change (euclideanSubspaceTorusEquiv (U j)).symm
    (arrayCoordinateTorus (U j)
      (coefficientBooleanJetTorusMap U root D (fun _ (_ : Unit) => ∅)
        (affineCoefficientCoverSample U poly hm q f) j) ()) = _
  rw [affineCoefficientCoverSample, coefficientBooleanJetTorusMap_mk,
    arrayCoordinateTorus_mk]
  apply congrArg (euclideanSubspaceTorusEquiv (U j)).symm
  apply congrArg (QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit (U j)))
  funext t
  change (∑ e, (boundedCoefficientJetMatrix root D (j.val + 1)
    (fun _ : Unit => ∅) () e : ℝ) •
      ((q : ℝ)⁻¹ • coefficients v e.val)) = _
  simp_rw [boundedCoefficientJetMatrix_empty, smul_comm _ ((q : ℝ)⁻¹)]
  rw [← Finset.smul_sum, ← he]

section Allocated
variable {G : Type*} [Fintype G]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedRecoveredSample_site_chart
    (q : ℕ) [NeZero q]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j a, coefficients (poly j) a ∈ U j)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hbase : canonicalCoefficientSample U b hb o sample =
      affineSampleCoefficientTorus U poly hm (fun k x => (noise (k,x) : ℝ)))
    (hsmall : ∀ a, |coefficientSamplerAmbientPoint U b o sample a| < 1/2)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hread : ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
      coefficientDeckChartEvent U bW b hb o q event
        (affineCoefficientCoverSample U poly hm q (fun k x => (noise (k,x) : ℝ))) ↔
      event (allocatedReadCoefficientChartResidues (fun i => (read i : ZMod q))))
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S))
    (j : Fin m) :
    physicalSingleSiteValue U q poly hm
      (fun z => (integerPhysicalSite (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y) noise z : ℝ)) j () =
      normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) q
        (orthonormalMixedChart (o j) (allocatedOriginalSamplePhysicalMixedValue B U b S sample x y j),
          integerResidueMap (E j) q
            (allocatedOriginalSampleDeckValue B U b S (allocatedReadDeck read) x y j)) := by
  have hprojection : quotientIntegerCover (coefficientIntegerLattice U) q
      (affineCoefficientCoverSample U poly hm q (fun k z => (noise (k,z) : ℝ))) =
      canonicalCoefficientSample U b hb o sample := by
    rw [affineCoefficientCoverSample_projection U poly hm q (NeZero.pos q)]
    exact hbase.symm
  have hjet := coefficientEventRead_jet_chart U bW b hb o
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
    (allocatedPhysicalCubeDirections B U b S x y) (fun _ (_ : Unit) => ∅) q sample
    (affineCoefficientCoverSample U poly hm q (fun k z => (noise (k,z) : ℝ)))
    hprojection hsmall (allocatedReadCoefficientChartResidues (fun i => (read i : ZMod q))) hread
  rw [affineCoefficientCoverSample_emptyJet U _ _ q poly hp hm noise] at hjet
  have h := congrFun (congrFun hjet j) ()
  simp_rw [integerPhysicalSite_cast_apply]
  change _ = normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) q
    (orthonormalMixedChart (o j) (allocatedOriginalSamplePhysicalMixedValue B U b S sample x y j),
      integerResidueMap (E j) q (allocatedOriginalSampleDeckValue B U b S (allocatedReadDeck read) x y j))
  rw [← allocatedOriginalSampleDeckValue_residue B U b S (allocatedReadDeck read) q x y j]
  exact h

theorem allocatedRecoveredSample_site_chart_base
    (q : ℕ) [NeZero q]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j a, coefficients (poly j) a ∈ U j)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hbase : canonicalCoefficientSample U b hb o sample =
      affineSampleCoefficientTorus U poly hm (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base + noise) (k,x) : ℝ)))
    (hsmall : ∀ a, |coefficientSamplerAmbientPoint U b o sample a| < 1/2)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hread : ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
      coefficientDeckChartEvent U bW b hb o q event
        (affineCoefficientCoverSample U poly hm q (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base + noise) (k,x) : ℝ))) ↔
      event (allocatedReadCoefficientChartResidues (fun i => (read i : ZMod q))))
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S))
    (j : Fin m) :
    physicalSingleSiteValue U q poly hm
      (fun z => (base z + integerPhysicalSite (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y) noise z : ℝ)) j () =
      normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) q
        (orthonormalMixedChart (o j) (allocatedOriginalSamplePhysicalMixedValue B U b S sample x y j),
          integerResidueMap (E j) q
            (allocatedOriginalSampleDeckValue B U b S (allocatedReadDeck read) x y j)) := by
  simpa only [integerPhysicalSite_baseTranslation_add, Pi.add_apply, Int.cast_add] using
    allocatedRecoveredSample_site_chart U B bW b hb o S q poly hp hm
      (integerBaseTranslation (K := LayerSamplerVariables G I n B) base + noise) sample hbase hsmall read hread x y j

end Allocated
end Erdos3.VectorPolynomial

end

end OAI
end

