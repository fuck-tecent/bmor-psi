import Conjectures.Erdos.ProgressionsPort.G0107
import Conjectures.Erdos.ProgressionsPort.G0108

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSiteSpatialPrimitiveBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

def allocatedSiteSpatialMassLog {A : Type*} [Semiring A] (D w v : A) : A :=
  coefficientMajorantMassLog D + D * w + v

theorem allocatedSiteSpatialMassLog_nonneg {D w v : ℝ}
    (hD : 0 ≤ D) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    0 ≤ allocatedSiteSpatialMassLog D w v := by
  have hbase := coefficientMajorantMassLog_nonneg hD
  unfold allocatedSiteSpatialMassLog
  positivity

theorem allocatedSiteSpatialMass_exp_bound {m : ℕ} (O Q J : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (Q j)] [∀ j, Fintype (J j)]
    (C : Fin m → ℝ≥0) (period M N : ℕ) (CM Cf : ℝ≥0)
    {D w v : ℝ} (hD : 0 ≤ D) (hw : 0 ≤ w) (hm : (m : ℝ) ≤ D)
    (hO : ∀ j, (Fintype.card (O j) : ℝ) ≤ D)
    (hQ : ∀ j, (Fintype.card (Q j) : ℝ) ≤ D)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ D)
    (hM : (M : ℝ) ≤ D) (hN : (N : ℝ) ≤ D)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp D)
    (hperiod : (period : ℝ) ≤ Real.exp (D ^ 2))
    (hCM : (CM : ℝ) ≤ Real.exp w) (hCf : (Cf : ℝ) ≤ Real.exp v) :
    ((Real.toNNReal (coefficientDeckPeriodCap O Q period) * CM ^ M * Cf : ℝ≥0) : ℝ) *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^ N ≤
      Real.exp (allocatedSiteSpatialMassLog D w v) := by
  have hbase := coefficientMajorantMassFactor_exp_bound O Q J C period N
    hD hm hO hQ hJ hN hC hperiod
  have hmask := pow_le_exp_mul_of_le_exp CM.coe_nonneg hCM hw M hM
  simp only [NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal _ (coefficientDeckPeriodCap_nonneg O Q period)]
  calc
    _ = (coefficientDeckPeriodCap O Q period *
        (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^ N) *
        (CM : ℝ) ^ M * Cf := by ring
    _ ≤ Real.exp (coefficientMajorantMassLog D) * Real.exp (D * w) * Real.exp v :=
      mul_le_mul (mul_le_mul hbase hmask (pow_nonneg CM.coe_nonneg M) (Real.exp_pos _).le)
        hCf Cf.coe_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = Real.exp (allocatedSiteSpatialMassLog D w v) := by
      rw [← Real.exp_add, ← Real.exp_add]
      rfl

theorem allocatedSiteSpatial_error_budget {H L E δ δFourier ε : ℝ}
    (hH0 : 0 ≤ H) (hH : H ≤ Real.exp L)
    (hδ : δ ≤ physicalIdealErrorShare E L)
    (hδFourier : δFourier ≤ physicalIdealErrorShare E 1)
    (hε : ε ≤ physicalIdealErrorShare E 1) :
    δ * H + 2 * δFourier + ε ≤ Real.exp (-E) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp 0 := by norm_num
  have h := physicalIdeal_three_errors_le (a := H) (b := 2) (c := 1 / 2)
    (V := L) (W := 1) (K := 0) hH0 (by norm_num) (by norm_num) hH htwo hhalf
    hδ hδFourier (by simpa only [add_zero] using hε)
  convert h using 1
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

noncomputable def allocatedSitePrimitiveTolerance (m : ℕ) (p w v E : ℝ) : ℝ :=
  physicalIdealErrorShare E (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p) w v)

theorem allocatedSitePrimitiveTolerance_pos (m : ℕ) (p w v E : ℝ) :
    0 < allocatedSitePrimitiveTolerance m p w v E :=
  physicalIdealErrorShare_pos _ _

theorem allocatedSitePrimitiveTolerance_le_one (m : ℕ) {p w v E : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    allocatedSitePrimitiveTolerance m p w v E ≤ 1 :=
  physicalIdealErrorShare_le_one hE
    (allocatedSiteSpatialMassLog_nonneg (allocatedComparisonDimension_bounds m hp).1 hw hv)

theorem allocatedSitePrimitiveTolerance_inv (m : ℕ) (p w v E : ℝ) :
    (allocatedSitePrimitiveTolerance m p w v E)⁻¹ =
      Real.exp (E + allocatedSiteSpatialMassLog (allocatedComparisonDimension m p) w v + 3) :=
  physicalIdealErrorShare_inv _ _

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedSiteSpatialMass_primitive_bound
    {α : Type*} [Fintype α] (rows : ∀ j, O j → Finset α)
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (M period : ℕ) (hperiod : period ≤ M ^ (m + 1)) (CM Cf : ℝ≥0) (C : Fin m → ℝ≥0)
    {p w v : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hM : (M : ℝ) ≤ Real.exp p) (hC : ∀ j, (C j : ℝ) ≤ Real.exp p)
    (hCM : (CM : ℝ) ≤ Real.exp w) (hCf : (Cf : ℝ) ≤ Real.exp v) :
    ((Real.toNNReal (coefficientDeckPeriodCap O Q period) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf : ℝ≥0) : ℝ) *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) ≤
      Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p) w v) := by
  let D := allocatedComparisonDimension m p
  have hd := allocatedComparisonDimensions_of_primitive B rows hq hinj hp hvars hI hn
  obtain ⟨hD, hmD, hpD, _⟩ := allocatedComparisonDimension_bounds m hp
  have hQD (j : Fin m) : (Fintype.card (Q j) : ℝ) ≤ D :=
    (Nat.cast_le.mpr (coefficientLatticeBasis_card_le U b hb bW j)).trans ((hJ j).trans hpD)
  have hper : (period : ℝ) ≤ Real.exp (D ^ 2) := by
    calc
      _ ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hperiod
      _ ≤ Real.exp p ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = Real.exp ((m + 1 : ℕ) * p) := (Real.exp_nat_mul p (m + 1)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        simpa only [pow_two] using mul_le_mul hmD hpD hp hD)
  exact allocatedSiteSpatialMass_exp_bound O Q J C period _ _ CM Cf hd.nonneg hw
    hd.degree hd.rows hQD (fun j => (hJ j).trans hpD) hd.axes hd.outputs
    (fun j => (hC j).trans (Real.exp_le_exp.mpr hpD)) hper hCM hCf

theorem allocatedSiteSpatial_primitive_error_budget
    {α : Type*} [Fintype α] (rows : ∀ j, O j → Finset α)
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (M period : ℕ) (hperiod : period ≤ M ^ (m + 1)) (CM Cf : ℝ≥0) (C : Fin m → ℝ≥0)
    {p w v E δ δFourier ε : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hM : (M : ℝ) ≤ Real.exp p) (hC : ∀ j, (C j : ℝ) ≤ Real.exp p)
    (hCM : (CM : ℝ) ≤ Real.exp w) (hCf : (Cf : ℝ) ≤ Real.exp v)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p w v E)
    (hδFourier : δFourier ≤ physicalIdealErrorShare E 1)
    (hε : ε ≤ physicalIdealErrorShare E 1) :
    δ * ((Real.toNNReal (coefficientDeckPeriodCap O Q period) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf : ℝ≥0) : ℝ) *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) + 2 * δFourier + ε ≤
      Real.exp (-E) := by
  have hmass := allocatedSiteSpatialMass_primitive_bound B U b rows hq hinj hb bW M period
    hperiod CM Cf C hp hw hvars hI hn hJ hM hC hCM hCf
  have herr := allocatedSiteSpatial_error_budget (by positivity) hmass hδ hδFourier hε
  simpa only [mul_assoc] using herr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedSiteErrorFourierBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

noncomputable def allocatedSiteErrorFourierInput {A : Type*} [Semiring A]
    (m : ℕ) (p w v : A) : A :=
  let T := allocatedSiteErrorPrimitiveLog m p w v
  T + allocatedErrorKernelLog T

noncomputable def allocatedSiteErrorFourierOutput {A : Type*} [Semiring A]
    (m : ℕ) (p w v : A) : A :=
  let L := allocatedSiteErrorFourierInput m p w v
  p + 2 * L * (2 * L + 2) ^ 4 + L + (2 * L + 2) ^ 4

theorem allocatedSiteErrorFourier_budgets (m : ℕ) {p w v : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    let T := allocatedSiteErrorPrimitiveLog m p w v
    let L := allocatedSiteErrorFourierInput m p w v
    let P := allocatedSiteErrorFourierOutput m p w v
    0 ≤ L ∧ p ≤ L ∧ T ≤ L ∧ allocatedErrorKernelLog T ≤ L ∧ p ≤ P ∧
      (2 * L + 2) ^ 4 ≤ P ∧ 2 * L * (2 * L + 2) ^ 4 + L ≤ P := by
  have hT := (allocatedSiteErrorPrimitiveLog_bounds m hp hw hv).1
  have hpT := (allocatedSiteErrorPrimitiveLog_bounds m hp hw hv).2.1
  have hlog := allocatedErrorKernelLog_nonneg hT
  have hL : 0 ≤ allocatedSiteErrorFourierInput m p w v := add_nonneg hT hlog
  have hf : 0 ≤ (2 * allocatedSiteErrorFourierInput m p w v + 2) ^ 4 := by positivity
  have hc : 0 ≤ 2 * allocatedSiteErrorFourierInput m p w v *
      (2 * allocatedSiteErrorFourierInput m p w v + 2) ^ 4 :=
    mul_nonneg (mul_nonneg (by norm_num) hL) hf
  refine ⟨hL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change p ≤ allocatedSiteErrorPrimitiveLog m p w v +
      allocatedErrorKernelLog (allocatedSiteErrorPrimitiveLog m p w v)
    linarith
  · exact le_add_of_nonneg_right hlog
  · exact le_add_of_nonneg_left hT
  all_goals dsimp only [allocatedSiteErrorFourierOutput]; linarith

theorem exists_allocatedSiteErrorFourierOutput_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p →
      allocatedSiteErrorFourierOutput m p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedSiteErrorFourierOutput m Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedSiteErrorFourierOutput, allocatedSiteErrorFourierInput,
    allocatedSiteErrorPrimitiveLog, allocatedErrorPrimitiveLog, allocatedErrorKernelLog,
    allocatedComparisonDimension, Polynomial.eval₂_pow] using hbound p hp

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedSiteErrorPrimitive_fourier_budget
    {α : Type*} [Fintype α] (rows : ∀ j, O j → Finset α)
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (M period : ℕ) (hperiod : period ≤ M ^ (m + 1))
    (η CM Cf : ℝ≥0) (C V : Fin m → ℝ≥0) {p w v δ : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hη : η ≤ 1) (hM : (M : ℝ) ≤ Real.exp p) (hS : (S.value : ℝ) ≤ Real.exp p)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp p) (hV : ∀ j, (V j : ℝ) ≤ Real.exp p)
    (hCM : (CM : ℝ) ≤ Real.exp w) (hCf : (Cf : ℝ) ≤ Real.exp v)
    (hδ : δ⁻¹ ≤ Real.exp p) :
    let L := allocatedSiteErrorFourierInput m p w v
    let P := allocatedSiteErrorFourierOutput m p w v
    let A := Real.toNNReal (coefficientDeckPeriodCap O Q period) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    0 ≤ L ∧ p ≤ P ∧ (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ L ∧ δ⁻¹ ≤ Real.exp L ∧
      (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp L ∧
      Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P ∧
      Real.exp (2 * L * (2 * L + 2) ^ 4) *
        allocatedErrorKernelCap B U b S (O := O) η A V ≤ Real.exp P := by
  obtain ⟨hamb, hcap, hlip⟩ := allocatedSiteErrorPrimitive_constants B U b S rows hq hinj hb bW
    M period hperiod η CM Cf C V hp hw hv hvars hI hn hJ hη hM hS hC hV hCM hCf
  obtain ⟨hL, hpL, hTL, hlogL, hpP, hfreq, hcoeff⟩ := allocatedSiteErrorFourier_budgets m hp hw hv
  have he := Real.exp_le_exp.mpr hlogL
  refine ⟨hL, hpP, hamb.trans hTL, hδ.trans (Real.exp_le_exp.mpr hpL), hlip.trans he,
    Real.exp_le_exp.mpr hfreq, ?_⟩
  calc
    _ ≤ Real.exp (2 * allocatedSiteErrorFourierInput m p w v *
        (2 * allocatedSiteErrorFourierInput m p w v + 2) ^ 4) *
        Real.exp (allocatedSiteErrorFourierInput m p w v) :=
      mul_le_mul_of_nonneg_left (hcap.trans he) (Real.exp_pos _).le
    _ = Real.exp (2 * allocatedSiteErrorFourierInput m p w v *
        (2 * allocatedSiteErrorFourierInput m p w v + 2) ^ 4 +
        allocatedSiteErrorFourierInput m p w v) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hcoeff

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedFixedReferenceMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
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
variable (modulus : ℕ)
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

noncomputable def allocatedRefinedReferenceErrorProfile (η : ℝ) :=
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    fun u r => restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u (reference u r) rows Kcov d z.1 z.2 *
        (η / coefficientScale))

noncomputable def allocatedRefinedReferenceErrorWindowMass (η : ℝ) :=
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let F := allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells
    let error := allocatedRefinedReferenceErrorProfile B U b hR hσ S x rows X modulus q reference hb o bW d η
    fun u r => ∑ t : cells × spatialWindow (α := Fin dim) H 4,
      selectedResidueCellWeight q cells V t.1 * error u r (point (F u r t.1 t.2.val)) / A

noncomputable def allocatedRefinedReferenceErrorMass (η : ℝ) : ℝ :=
    (frozen).mean (fun u =>
      ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).mean
        (allocatedRefinedReferenceErrorWindowMass (τ := τ) (ξ := ξ) (W := W)
          B U b hR hσ S x rows X modulus q reference hb o bW d N base cells point η u)) / Z

theorem allocatedRefinedReferenceErrorMass_le (η Etail : ℝ) (hZ : 0 ≤ Z)
    (hbound : ∀ u r, allocatedRefinedReferenceErrorWindowMass (τ := τ) (ξ := ξ) (W := W)
      B U b hR hσ S x rows X modulus q reference hb o bW d N base cells point η u r ≤ Etail) :
    allocatedRefinedReferenceErrorMass (τ := τ) (ξ := ξ) (W := W)
      B U b hR hσ S x rows X modulus q reference hb o bW d N base cells point Z η ≤ Etail / Z := by
  unfold allocatedRefinedReferenceErrorMass
  apply div_le_div_of_nonneg_right _ hZ
  calc
    _ ≤ (frozen).mean (fun _ => Etail) := by
      apply FiniteProbabilityWeights.mean_mono
      intro u
      exact (FiniteProbabilityWeights.mean_mono _ (hbound u)).trans_eq
        (FiniteProbabilityWeights.mean_const _ Etail)
    _ = Etail := FiniteProbabilityWeights.mean_const _ Etail

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G]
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
variable (modulus : ℕ)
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

include hW hτ hξ hN hmass in
theorem allocatedRefinedReferenceSpatialMass_le (η C : ℝ)
    (hRefined : 0 < residueRefinedPeriod modulus q)
    (hlengths : ∀ t, (Fintype.card (Fin dim) + 1) * residueRefinedPeriod modulus q ≤
      principalAxisLength (fun a => ¬grid a) sides t)
    (hvolume : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i)
    (hZ : 0 < Z) (hg : ∀ y z, 0 ≤ g y z)
    (hcompare : ∀ u r z,
      |(allocatedLongResidueWeights B U b S (residueRefinedPeriod modulus q) hRefined r hlengths).mean
          (fun v => g (principalAxisJoin grid u v) z) -
        allocatedRefinedReferenceProfile B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d u r z| ≤
      allocatedRefinedReferenceErrorProfile B U b hR hσ S x rows X modulus q reference hb o bW d η u r z)
    (hprojected : ∀ u r v,
      (allocatedLongResidueWeights B U b S (residueRefinedPeriod modulus q) hRefined r hlengths).weight v ≠ 0 →
      ∀ a : cells,
      (∑ z ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
        g (principalAxisJoin grid u v) (point
          (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r a z))) ≤
        C * (∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
          (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i)) :
    allocatedRefinedReferenceSpatialMass (τ := τ) (ξ := ξ) (W := W)
      B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d N base cells point Z ≤
      C / Z + allocatedRefinedReferenceErrorMass (τ := τ) (ξ := ξ) (W := W)
        B U b hR hσ S x rows X modulus q reference hb o bW d N base cells point Z η := by
  let H := trimmedSpatialRootScale τ N q
  let T := trimmedSpatialSlopeScale W τ N q
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
  let index := cells × spatialWindow (α := Fin dim) H 4
  let F := allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells
  let profile := allocatedRefinedReferenceProfile B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d
  let error := allocatedRefinedReferenceErrorProfile B U b hR hσ S x rows X modulus q reference hb o bW d η
  let weights := fun r => allocatedLongResidueWeights B U b S (residueRefinedPeriod modulus q) hRefined r hlengths
  let localMass := fun u r => ∑ t : index, selectedResidueCellWeight q cells V t.1 *
    |profile u r (point (F u r t.1 t.2.val))| / A
  let localError := fun u r => ∑ t : index, selectedResidueCellWeight q cells V t.1 *
    error u r (point (F u r t.1 t.2.val)) / A
  have hV : ∀ z, 0 < V z := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
  have hlocal (u) (r) : localMass u r ≤ C + localError u r := by
    have hm (v) (hv : (weights r).weight v ≠ 0) :
        (∑ t : index, (selectedResidueCellWeight q cells V t.1 / A) *
          g (principalAxisJoin grid u v) (point (F u r t.1 t.2.val))) ≤ C := by
      apply partition_weighted_mass_le
        (fun a : cells => selectedResidueCellWeight q cells V a)
        (fun a (z : spatialWindow (α := Fin dim) H 4) =>
          g (principalAxisJoin grid u v) (point (F u r a z.val)))
        (fun a => selectedResidueCellWeight_nonneg q cells V a)
        (selectedResidueCellWeight_sum q cells V hV hmass) hvolume
      intro a
      rw [← Finset.sum_subtype (spatialWindow (α := Fin dim) H 4)
        (fun _ => Iff.rfl) (fun z => g (principalAxisJoin grid u v) (point (F u r a z)))]
      exact hprojected u r v hv a
    have h := (weights r).weighted_proxy_abs_mass_le
      (fun t : index => selectedResidueCellWeight q cells V t.1 / A)
      (fun v (t : index) => g (principalAxisJoin grid u v) (point (F u r t.1 t.2.val)))
      (fun t : index => profile u r (point (F u r t.1 t.2.val)))
      (fun t : index => error u r (point (F u r t.1 t.2.val)))
      (fun t => div_nonneg (selectedResidueCellWeight_nonneg q cells V t.1) hvolume.le)
      (fun v t => hg _ _) (fun t => hcompare u r _) hm
    simpa only [localMass, localError, div_mul_eq_mul_div] using h
  let inner := (allocatedLongTupleWeights (α := Fin dim) B U b S).fiberLaw
    (principalResidueLabel (residueRefinedPeriod modulus q))
  have hi (u) : inner.mean (localMass u) ≤ C + inner.mean (localError u) := by
    have h := inner.mean_mono (hlocal u)
    simpa only [inner.mean_add, inner.mean_const] using h
  have ho := (allocatedFrozenTupleWeights (α := Fin dim) B U b S).mean_mono hi
  simp only [FiniteProbabilityWeights.mean_add, FiniteProbabilityWeights.mean_const] at ho
  have h := div_le_div_of_nonneg_right ho hZ.le
  change (allocatedFrozenTupleWeights (α := Fin dim) B U b S).mean
      (fun u => inner.mean (localMass u)) / Z ≤ C / Z +
    (allocatedFrozenTupleWeights (α := Fin dim) B U b S).mean
      (fun u => inner.mean (localError u)) / Z
  simpa only [add_div] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G]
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
variable (modulus : ℕ)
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

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (hσ1 : ∀ j, σ j ≤ 1) (Cchart : Fin m → ℝ) (hCchart : ∀ j, 0 ≤ Cchart j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cchart j * ‖v‖)
variable (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cchart 1 j)
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (hg : ∀ w, Continuous (g w)) (hg0 : ∀ w z, 0 ≤ g w z)
variable (hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
    (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
    (euclideanCoefficientJetMap U
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x w)
      (allocatedPhysicalCubeDirections B U b S x w) rows) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))

include hW hτ hξ hN hmass hCchart hchart hsmall hg hg0 hlaw in
theorem allocatedRefinedReferenceSpatialMass_of_density (η Etail : ℝ)
    (hq : ∀ t, 0 < q t) (hZ : 0 < Z)
    (hRefined : 0 < residueRefinedPeriod modulus q)
    (hlengths : ∀ t, (Fintype.card (Fin dim) + 1) * residueRefinedPeriod modulus q ≤
      principalAxisLength (fun a => ¬grid a) sides t)
    (href : ∀ u r, principalResidueLabel (residueRefinedPeriod modulus q) (reference u r) = r)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hresidue : ∀ u r v,
      (allocatedLongResidueWeights B U b S (residueRefinedPeriod modulus q) hRefined r hlengths).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue u r j)
    (hpoint : ∀ u r z,
      |(allocatedLongResidueWeights B U b S (residueRefinedPeriod modulus q) hRefined r hlengths).mean
        (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a) *
          allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA modulus (residue u r) z| ≤ η)
    (hprojected : ∀ y y₀ (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q),
      (∑ v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
        g y (point (physicalResidueReconstruction
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
          (allocatedPhysicalCubeDirections B U b S x y₀) base
          (boundedColumnResidueRepresentative q a) q v))) ≤
        (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) *
          (∏ t, ∏ _i : Unit ⊕ Fin dim, trimmedSpatialRootScale τ N q t))
    (htail : ∀ u r, allocatedRefinedReferenceErrorWindowMass (τ := τ) (ξ := ξ) (W := W)
      B U b hR hσ S x rows X modulus q reference hb o bW d N base cells point η u r ≤ Etail) :
    allocatedRefinedReferenceSpatialMass (τ := τ) (ξ := ξ) (W := W)
      B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d N base cells point Z ≤
      (coarseReferenceMassConstant dim X W S.value + Etail) / Z := by
  have hvolume : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i := by
    apply Finset.prod_pos
    intro t _
    apply Finset.prod_pos
    intro i _
    have hs := trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)
    exact physicalSpatialOutputScale_pos (Fin dim) hs.1 hs.2 (Nat.cast_pos.mpr S.positive) i
  have hcompare (u) (r) (z) :
      |(allocatedLongResidueWeights B U b S (residueRefinedPeriod modulus q) hRefined r hlengths).mean
          (fun v => g (principalAxisJoin grid u v) z) -
        allocatedRefinedReferenceProfile B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d u r z| ≤
      allocatedRefinedReferenceErrorProfile B U b hR hσ S x rows X modulus q reference hb o bW d η u r z := by
    exact allocatedPhysicalDensityFamily_refined_comparison B U b hR hσ S x u rows s hA
      hb o hσ1 Cchart hCchart hchart hsmall bW d μ ν
      (fun v => g (principalAxisJoin grid u v))
      (fun v => hg _) (fun v => hg0 _) (fun v => hlaw _)
      (residueRefinedPeriod modulus q) hRefined r hlengths (reference u r) (href u r)
      modulus ⟨∏ t, q t, rfl⟩ hperiod (residue u r) (hresidue u r) (hpoint u r) z
  have hmassBound := allocatedRefinedReferenceSpatialMass_le
    B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d g N hN
    hW hτ hξ base cells hmass point Z η (coarseReferenceMassConstant dim X W S.value)
    hRefined hlengths hvolume hZ hg0 hcompare
    (by
      intro u r v _ a
      have h := hprojected (principalAxisJoin grid u v) (principalAxisJoin grid u (reference u r)) a.val
      rw [physicalSpatial_uniform_volume (trimmedSpatialRootScale τ N q)
        (trimmedSpatialSlopeScale W τ N q) (Nat.cast_ne_zero.mpr S.positive.ne')
        (fun t => trimmedSpatial_scale_ratio hW N q t)] at h
      simpa only [coarseReferenceMassConstant, Fintype.card_fin, mul_assoc,
        allocatedRefinedReferenceReconstruction] using h)
  have he := allocatedRefinedReferenceErrorMass_le B U b hR hσ S x rows X modulus q reference
    hb o bW d N base cells point Z η Etail hZ.le htail
  calc
    _ ≤ coarseReferenceMassConstant dim X W S.value / Z +
        allocatedRefinedReferenceErrorMass (τ := τ) (ξ := ξ) (W := W)
          B U b hR hσ S x rows X modulus q reference hb o bW d N base cells point Z η := hmassBound
    _ ≤ coarseReferenceMassConstant dim X W S.value / Z + Etail / Z := add_le_add le_rfl he
    _ = _ := (add_div _ _ _).symm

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
variable (modulus : ℕ)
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

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (hσ1 : ∀ j, σ j ≤ 1) (Cchart : Fin m → ℝ) (hCchart : ∀ j, 0 ≤ Cchart j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cchart j * ‖v‖)
variable (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cchart 1 j)
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (hg : ∀ w, Continuous (g w)) (hg0 : ∀ w z, 0 ≤ g w z)
variable (hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
    (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
    (euclideanCoefficientJetMap U
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x w)
      (allocatedPhysicalCubeDirections B U b S x w) rows) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))

include hM hx hσ1 hW hτ hξ hN hmass hCchart hchart hsmall hg hg0 hlaw in
theorem allocatedRefinedReferenceSpatialMass_of_fixed_pivots (η Etail : ℝ)
    (hdim : Fintype.card (Fin dim) ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1)
    {P E T : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B (Fin dim) O P E T) ≤ S.value)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
    (hbound : (residueRefinedPeriod modulus q : ℝ) ≤ Real.exp T)
    (hq : ∀ t, 0 < q t) (hZ : 0 < Z)
    (hRefined : 0 < residueRefinedPeriod modulus q)
    (hlengths : ∀ t, (Fintype.card (Fin dim) + 1) * residueRefinedPeriod modulus q ≤
      principalAxisLength (fun a => ¬grid a) sides t)
    (href : ∀ u r, principalResidueLabel (residueRefinedPeriod modulus q) (reference u r) = r)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hresidue : ∀ u r v,
      (allocatedLongResidueWeights B U b S (residueRefinedPeriod modulus q) hRefined r hlengths).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue u r j)
    (hprojected : ∀ y y₀ (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q),
      (∑ v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
        g y (point (physicalResidueReconstruction
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
          (allocatedPhysicalCubeDirections B U b S x y₀) base
          (boundedColumnResidueRepresentative q a) q v))) ≤
        (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) *
          (∏ t, ∏ _i : Unit ⊕ Fin dim, trimmedSpatialRootScale τ N q t))
    (htail : ∀ u r, allocatedRefinedReferenceErrorWindowMass (τ := τ) (ξ := ξ) (W := W)
      B U b hR hσ S x rows X modulus q reference hb o bW d N base cells point η u r ≤ Etail) :
    allocatedRefinedReferenceSpatialMass (τ := τ) (ξ := ξ) (W := W)
      B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d N base cells point Z ≤
      (coarseReferenceMassConstant dim X W S.value + Etail) / Z := by
  classical
  apply allocatedRefinedReferenceSpatialMass_of_density B U b hR hσ S x rows X
    modulus s hA q reference residue hb o bW d g N hN hW hτ hξ base cells hmass point Z
    hσ1 Cchart hCchart hchart hsmall μ ν hg hg0 hlaw η Etail hq hZ
    hRefined hlengths href hperiod hresidue
  · intro u r z
    exact allocatedFixedKernel_refined_pointwise B U b hR hσ S x rows
      hM selection hx hdim hinj hrows hσ1 hP hE hT hη hη1 hMP hRP hRi hσi hcount hηE hlarge
      modulus hperiod s hA hi (residueRefinedPeriod modulus q) hRefined hbound u r hlengths
      (residue u r) (hresidue u r) z
  · exact hprojected
  · exact htail

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedReferenceErrorWindowBound
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable (m dim : ℕ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

theorem exists_allocated_reference_error_window_bound :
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
    (modulus : ℕ) [NeZero modulus]
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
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
    (η : ℝ≥0) {δf L : ℝ} (_hδf : 0 < δf) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex jets J) : ℝ) ≤ L) (_hδL : δf⁻¹ ≤ Real.exp L),
    let A := Real.toNNReal (coefficientDeckPeriodCap jets Q modulus)
    (allocatedErrorKernelLip B U b S (O := jets) η A C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedErrorKernelCap B U b S (O := jets) η A V ≤ Real.exp P →
    let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / S.value) ^ dim) ^ Fintype.card X
    let Merr := (η : ℝ) * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1)
    ∀ u r, allocatedRefinedReferenceErrorWindowMass (τ := τ) (ξ := ξ) (W := W)
      B U b hR hσ S x jetRows X modulus q reference hb o bW d N base cells
      (physicalCubeEuclideanSample U d p hm) (η : ℝ) u r ≤ Vsp * (Merr + 2 * δf + ε) := by
  obtain ⟨K, hK, htail⟩ := exists_allocated_weighted_error_tail m dim
  refine ⟨K, hK, ?_⟩
  intro G _ _ I _ n B _ J _ U b R σ hR hσ S x _ hb o Q _ bW d _ C V hC hV ν _ _
    modulus _ hperiod X _ _ q hq reference N hN W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift
    base cells hmass p hp hm P Rrank ε hP hX hdim hτP hstride hε hεP hsize hrank hRank
    η δf L hδf hL hamb hδL A hLip hfreqP hcoeffP Vsp Merr u r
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
  have hscale : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i :=
    Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
      physicalSpatialOutputScale_pos (Fin dim) (hH t) (hT t) (Nat.cast_pos.mpr S.positive) i))
  have h := htail hP hX hdim U (probabilityAddHaar _) ν p hp hm d q hq
    (Real.exp_pos P).le le_rfl hτ hε hτP hεP hstride (fun t => (N t : ℝ)) hsize hrank hRank
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y) (allocatedPhysicalCubeDirections B U b S x y)
    base cells Vs (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass H T hH hT
    (Nat.cast_pos.mpr S.positive) (trimmedSpatial_scale_ratio hW N q)
    (fun t => (hgeo t).2.1) (fun t => (hgeo t).2.2.1) (fun t => (hgeo t).2.2.2)
    (fun _ => (1 : ℂ)) zero_le_one (by intro w hw; simp) (fun _ => (1 : ℂ)) (by intro w; simp)
    B b S o hR hσ x u (reference u r) jetRows hb bW modulus hperiod
    η C V hC hV hδf hL hamb hδL hLip hfreqP hcoeffP
  dsimp only at h
  simp only [one_mul] at h
  unfold allocatedRefinedReferenceErrorWindowMass allocatedRefinedReferenceErrorProfile
    allocatedRefinedReferenceReconstruction
  dsimp only
  convert h using 1
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_one, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (selectedResidueCellWeight_nonneg q cells Vs t.1), abs_of_pos hscale]
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedIdealCoverErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def allocatedSiteConstructionLog {A : Type*} [Semiring A]
    (m : ℕ) (p w v E T : A) : A :=
  let D := allocatedComparisonDimension m p
  allocatedNaturalSiteLog D +
    uniformProductAccuracyLog D T
      (allocatedSitePointToleranceLog D (E + allocatedSiteSpatialMassLog D w v + 3)) + T + 2

theorem allocatedSiteConstructionLog_bounds (m : ℕ) {p w v E T : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    let D := allocatedComparisonDimension m p
    let L := allocatedSiteConstructionLog m p w v E T
    0 ≤ L ∧ allocatedNaturalSiteLog D ≤ L ∧
      uniformProductAccuracyLog D T
        (allocatedSitePointToleranceLog D (E + allocatedSiteSpatialMassLog D w v + 3)) + T + 2 ≤ L := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hn := allocatedNaturalSiteLog_nonneg hD
  have hm := allocatedSiteSpatialMassLog_nonneg hD hw hv
  have he := allocatedSitePointToleranceLog_nonneg hD (by positivity : 0 ≤ E + allocatedSiteSpatialMassLog (allocatedComparisonDimension m p) w v + 3)
  have hu := uniformProductAccuracyLog_nonneg hD hT he
  dsimp only [allocatedSiteConstructionLog]
  refine ⟨by positivity, ?_, ?_⟩ <;> linarith

theorem exists_allocatedSiteConstructionLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p →
      allocatedSiteConstructionLog m p p p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ :=
    allocatedSiteConstructionLog m Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedSiteConstructionLog, allocatedComparisonDimension,
    allocatedNaturalSiteLog, uniformProductAccuracyLog, allocatedSitePointToleranceLog,
    allocatedSiteFamilyWindowLog, allocatedSiteAxisWindowLog, allocatedSiteCoefficientLog,
    allocatedSiteSpatialMassLog, coefficientMajorantMassLog, Polynomial.eval₂_pow] using hbound p hp

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

theorem allocatedSiteWindow_primitive_bounds
    (hq : Fintype.card α ≤ m + 1) {p : ℝ} (hp : 0 ≤ p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    let D := allocatedComparisonDimension m p
    (Fintype.card (Σ j : Fin m, Fin (n j)) : ℝ) ≤ D ∧
      allocatedSiteFamilyWindowVolume (G := G) B rowSets ≤ Real.exp (allocatedSiteFamilyWindowLog D) ∧
      ∀ a : Σ j : Fin m, Fin (n j),
        (allocatedGridTorusFactor B α a : ℝ) ≤ Real.exp (D ^ 2 + 2 * D + 8) ∧
        allocatedNaturalSiteRadius (G := G) B a.1 a.2 (rowSets a.1) + 1 / 4 ≤
          Real.exp (allocatedNaturalSiteLog D) ∧
        allocatedSiteCoefficientRadius (G := G) B rowSets a ≤ Real.exp (allocatedSiteCoefficientLog D) := by
  have hd := allocatedComparisonDimensions_of_primitive B
    (O := fun j => (rowSets j : Type _)) (fun _ => Subtype.val) hq
    (fun _ => Subtype.val_injective) hp hvars hI hn
  exact ⟨allocatedIntegerAxes_card_le B rowSets hd,
    allocatedSiteFamilyWindowVolume_exp_bound B rowSets hd,
    fun a => ⟨allocatedGridTorusFactor_exp_bound B rowSets hd a.1 a.2,
      allocatedNaturalSiteRadius_exp_bound B rowSets hd a.1 a.2,
      allocatedSiteCoefficientRadius_exp_bound B rowSets hd a⟩⟩

theorem allocatedSiteConstruction_primitive_budget
    (hq : Fintype.card α ≤ m + 1) {p w v E T P : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) (hT : 0 ≤ T) (hP : 1 ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hcap : allocatedGridFamilyCap B (fun a => rowSets a.1) P + 1 ≤ Real.exp T) :
    let δ := allocatedSitePrimitiveTolerance m p w v E
    let L := allocatedSiteConstructionLog m p w v E T
    ∀ a : Σ j : Fin m, Fin (n j),
      allocatedNaturalSiteRadius (G := G) B a.1 a.2 (rowSets a.1) + 1 / 4 ≤ Real.exp L ∧
      ((uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j)))
        (allocatedGridFamilyCap B (fun a => rowSets a.1) P + 1)
        (allocatedSitePointTolerance (G := G) B rowSets δ) / 2) /
          (allocatedGridPointCap B P a (rowSets a.1) + 1))⁻¹ ≤ Real.exp L := by
  let D := allocatedComparisonDimension m p
  let δ := allocatedSitePrimitiveTolerance m p w v E
  have hd := allocatedComparisonDimensions_of_primitive B
    (O := fun j => (rowSets j : Type _)) (fun _ => Subtype.val) hq
    (fun _ => Subtype.val_injective) hp hvars hI hn
  have hδ := allocatedSitePrimitiveTolerance_pos m p w v E
  have hδinv : δ⁻¹ ≤ Real.exp (E + allocatedSiteSpatialMassLog D w v + 3) :=
    (allocatedSitePrimitiveTolerance_inv m p w v E).le
  have hpoint := allocatedSitePointTolerance_inverse_exp_bound B rowSets hd hδ hδinv
  have hpointpos := (allocatedSitePointTolerance_spec (G := G) B rowSets hδ).1
  have hmass := allocatedSiteSpatialMassLog_nonneg hd.nonneg hw hv
  have hpointlog := allocatedSitePointToleranceLog_nonneg hd.nonneg
    (by positivity : 0 ≤ E + allocatedSiteSpatialMassLog D w v + 3)
  obtain ⟨_, hLsite, hLproduct⟩ := allocatedSiteConstructionLog_bounds m hp hw hv hE hT
  have hfamily := allocatedGridFamilyCap_nonneg B (fun a => rowSets a.1) hP
  dsimp only
  intro a
  refine ⟨(allocatedNaturalSiteRadius_exp_bound B rowSets hd a.1 a.2).trans
    (Real.exp_le_exp.mpr hLsite), ?_⟩
  have hlocal := allocatedGridPointCap_one_le B hP a (rowSets a.1)
  have hlocalFamily := allocatedGridPointCap_le_family B (fun a => rowSets a.1) hP a
  have hhalf := uniformProductHalfAccuracy_inverse_exp_bound
    (Fintype.card (Σ j : Fin m, Fin (n j))) (by positivity)
    (by linarith : 0 ≤ allocatedGridPointCap B P a (rowSets a.1))
    (by linarith : allocatedGridPointCap B P a (rowSets a.1) ≤
      allocatedGridFamilyCap B (fun a => rowSets a.1) P + 1)
    hpointpos hd.nonneg hT hpointlog (allocatedIntegerAxes_card_le B rowSets hd) hcap hpoint
  exact hhalf.trans (Real.exp_le_exp.mpr hLproduct)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedIdealCoverErrorLog {A : Type*} [Semiring A]
    (m : ℕ) (p : A) : A :=
  allocatedSiteErrorFourierOutput m p p (allocatedIdealProfileLog m p p) + p +
    allocatedSiteSpatialMassLog (allocatedComparisonDimension m p) p
      (allocatedIdealProfileLog m p p) + 3 +
    allocatedSiteConstructionLog m p p (allocatedIdealProfileLog m p p) p p

theorem allocatedIdealCoverErrorLog_controls (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ allocatedIdealCoverErrorLog m p ∧
      allocatedSiteErrorFourierOutput m p p (allocatedIdealProfileLog m p p) ≤
        allocatedIdealCoverErrorLog m p ∧
      allocatedSiteConstructionLog m p p (allocatedIdealProfileLog m p p) p p ≤
        allocatedIdealCoverErrorLog m p ∧
      (allocatedSitePrimitiveTolerance m p p (allocatedIdealProfileLog m p p) p)⁻¹ ≤
        Real.exp (allocatedIdealCoverErrorLog m p) := by
  have hv := allocatedIdealProfileLog_nonneg m hp hp
  have hF := hp.trans (allocatedSiteErrorFourier_budgets m hp hp hv).2.2.2.2.1
  have hm := allocatedSiteSpatialMassLog_nonneg (allocatedComparisonDimension_bounds m hp).1 hp hv
  have hc := (allocatedSiteConstructionLog_bounds m hp hp hv hp hp).1
  unfold allocatedIdealCoverErrorLog
  refine ⟨by positivity, by linarith, by linarith, ?_⟩
  rw [allocatedSitePrimitiveTolerance_inv]
  apply Real.exp_le_exp.mpr
  linarith

theorem exists_allocatedIdealCoverErrorLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → allocatedIdealCoverErrorLog m p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedIdealCoverErrorLog m Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedIdealCoverErrorLog, allocatedSiteErrorFourierOutput,
    allocatedSiteErrorFourierInput, allocatedSiteErrorPrimitiveLog, allocatedErrorPrimitiveLog,
    allocatedErrorKernelLog, allocatedIdealProfileLog, allocatedComparisonDimension,
    allocatedSiteSpatialMassLog, coefficientMajorantMassLog, allocatedSiteConstructionLog,
    allocatedNaturalSiteLog, uniformProductAccuracyLog, allocatedSitePointToleranceLog,
    allocatedSiteFamilyWindowLog, allocatedSiteAxisWindowLog, allocatedSiteCoefficientLog,
    Polynomial.eval₂_pow]
    using hbound p hp

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedSiteSpectrumBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

def allocatedGridTorusLog {A : Type*} [Semiring A] (D : A) : A := D ^ 2 + 2 * D + 8

def allocatedSpectrumScaleLog {A : Type*} [Semiring A] (D : A) : A :=
  D * (allocatedGridTorusLog D + 1)

def allocatedSpectrumCardEnvelope {A : Type*} [Semiring A] (m : ℕ) (D p : A) : A :=
  ∑ j : Fin m, ∑ k : Fin (2 ^ (m + 1) + 1),
    positiveSpectrumCardLog j.val k.val ((layerTailDegree m + 2) * k.val)
      p (allocatedGridTorusLog D) (allocatedSpectrumScaleLog D) 0

def allocatedSpectrumFrequencyEnvelope {A : Type*} [Semiring A] (m : ℕ) (D p E : A) : A :=
  ∑ j : Fin m, ∑ k : Fin (2 ^ (m + 1) + 1),
    positiveRetainedFrequencyLog j.val k.val ((layerTailDegree m + 2) * k.val)
      p (allocatedGridTorusLog D) (allocatedSpectrumScaleLog D) E

def allocatedGridFamilyLog {A : Type*} [Semiring A] (m : ℕ) (D p : A) : A :=
  D + D * (allocatedSpectrumCardEnvelope m D p + 1) + 1

theorem allocatedSpectrumScaleLogs_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ allocatedGridTorusLog D ∧ 0 ≤ allocatedSpectrumScaleLog D := by
  unfold allocatedSpectrumScaleLog allocatedGridTorusLog
  exact ⟨by positivity, by positivity⟩

theorem allocatedSpectrumCardEnvelope_nonneg (m : ℕ) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) :
    0 ≤ allocatedSpectrumCardEnvelope m D p := by
  obtain ⟨hT, hW⟩ := allocatedSpectrumScaleLogs_nonneg hD
  exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ =>
    (positiveRetainedLogs_nonneg j.val k.val ((layerTailDegree m + 2) * k.val)
      hp hT hW (le_refl (0 : ℝ))).2.1))

theorem allocatedSpectrumFrequencyEnvelope_nonneg (m : ℕ) {D p E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E) :
    0 ≤ allocatedSpectrumFrequencyEnvelope m D p E := by
  obtain ⟨hT, hW⟩ := allocatedSpectrumScaleLogs_nonneg hD
  exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ =>
    (positiveRetainedLogs_nonneg j.val k.val ((layerTailDegree m + 2) * k.val)
      hp hT hW hE).2.2))

theorem allocatedGridFamilyLog_nonneg (m : ℕ) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) :
    0 ≤ allocatedGridFamilyLog m D p := by
  have hC := allocatedSpectrumCardEnvelope_nonneg m hD hp
  unfold allocatedGridFamilyLog
  positivity

theorem allocatedSpectrumCardEnvelope_member (m : ℕ) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p)
    (j : Fin m) (k : ℕ) (hk : k ≤ 2 ^ (m + 1)) :
    positiveSpectrumCardLog j.val k ((layerTailDegree m + 2) * k)
        p (allocatedGridTorusLog D) (allocatedSpectrumScaleLog D) 0 ≤
      allocatedSpectrumCardEnvelope m D p := by
  obtain ⟨hT, hW⟩ := allocatedSpectrumScaleLogs_nonneg hD
  have hn (a : Fin m) (b : Fin (2 ^ (m + 1) + 1)) :
      0 ≤ positiveSpectrumCardLog a.val b.val ((layerTailDegree m + 2) * b.val)
        p (allocatedGridTorusLog D) (allocatedSpectrumScaleLog D) 0 :=
    (positiveRetainedLogs_nonneg _ _ _ hp hT hW (le_refl (0 : ℝ))).2.1
  have hinner := Finset.single_le_sum (fun b _ => hn j b)
    (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 ^ (m + 1) + 1)))
  exact hinner.trans (Finset.single_le_sum
    (fun a _ => Finset.sum_nonneg (fun b _ => hn a b)) (Finset.mem_univ j))

theorem allocatedSpectrumFrequencyEnvelope_member (m : ℕ) {D p E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (j : Fin m) (k : ℕ) (hk : k ≤ 2 ^ (m + 1)) :
    positiveRetainedFrequencyLog j.val k ((layerTailDegree m + 2) * k)
        p (allocatedGridTorusLog D) (allocatedSpectrumScaleLog D) E ≤
      allocatedSpectrumFrequencyEnvelope m D p E := by
  obtain ⟨hT, hW⟩ := allocatedSpectrumScaleLogs_nonneg hD
  have hn (a : Fin m) (b : Fin (2 ^ (m + 1) + 1)) :
      0 ≤ positiveRetainedFrequencyLog a.val b.val ((layerTailDegree m + 2) * b.val)
        p (allocatedGridTorusLog D) (allocatedSpectrumScaleLog D) E :=
    (positiveRetainedLogs_nonneg _ _ _ hp hT hW hE).2.2
  have hinner := Finset.single_le_sum (fun b _ => hn j b)
    (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 ^ (m + 1) + 1)))
  exact hinner.trans (Finset.single_le_sum
    (fun a _ => Finset.sum_nonneg (fun b _ => hn a b)) (Finset.mem_univ j))

theorem finiteBooleanRows_card_le {α : Type*} [Fintype α] (rows : Finset (Finset α))
    {m : ℕ} (hq : Fintype.card α ≤ m + 1) : rows.card ≤ 2 ^ (m + 1) := by
  have hc : rows.card ≤ 2 ^ Fintype.card α := by
    simpa only [Fintype.card_finset] using rows.card_le_univ
  exact hc.trans (Nat.pow_le_pow_right (by norm_num) hq)

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)

include h

theorem allocatedSpectrum_scales (a : Σ j : Fin m, Fin (n j)) :
    (allocatedGridTorusFactor B α a : ℝ) ≤ Real.exp (allocatedGridTorusLog D) ∧
      (2 * (allocatedGridTorusFactor B α a : ℝ)) ^ (rowSets a.1).card ≤
        Real.exp (allocatedSpectrumScaleLog D) := by
  have ht := allocatedGridTorusFactor_exp_bound B rowSets h a.1 a.2
  have hT := (allocatedSpectrumScaleLogs_nonneg h.nonneg).1
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbase : 2 * (allocatedGridTorusFactor B α a : ℝ) ≤ Real.exp (allocatedGridTorusLog D + 1) :=
    (mul_le_mul htwo ht (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_comm]; rfl)
  have hrows : ((rowSets a.1).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using h.rows a.1
  exact ⟨ht, pow_le_exp_mul_of_le_exp (by positivity) hbase (by positivity) _ hrows⟩

theorem allocatedGridPointCap_exp_bound (hq : Fintype.card α ≤ m + 1) {P p : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p) (a : Σ j : Fin m, Fin (n j)) :
    allocatedGridPointCap B P a (rowSets a.1) ≤ Real.exp (allocatedSpectrumCardEnvelope m D p + 1) := by
  obtain ⟨hV, hW⟩ := allocatedSpectrum_scales B rowSets h a
  obtain ⟨hT, hScale⟩ := allocatedSpectrumScaleLogs_nonneg h.nonneg
  have hc := positiveModerateSpectrumCardBudget_exp_bound a.1.val (rowSets a.1).card
    ((layerTailDegree m + 2) * (rowSets a.1).card) hP (Nat.cast_nonneg _) (by positivity)
    (by norm_num : (0 : ℝ) < 1) hp hT hScale (le_refl (0 : ℝ)) hPp hV hW
    (by norm_num : (1 : ℝ)⁻¹ ≤ Real.exp 0)
  have henv := allocatedSpectrumCardEnvelope_member m h.nonneg hp a.1 (rowSets a.1).card
    (finiteBooleanRows_card_le (rowSets a.1) hq)
  have hplus := one_add_le_exp_succ (allocatedSpectrumCardEnvelope_nonneg m h.nonneg hp)
    (hc.trans (Real.exp_le_exp.mpr henv))
  change _ + 1 ≤ _
  rw [add_comm]
  exact hplus

theorem allocatedGridFamilyCap_exp_bound (hq : Fintype.card α ≤ m + 1) {P p : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p) :
    allocatedGridFamilyCap B (fun a => rowSets a.1) P + 1 ≤ Real.exp (allocatedGridFamilyLog m D p) := by
  have hC := allocatedSpectrumCardEnvelope_nonneg m h.nonneg hp
  have hD := h.nonneg
  have hs := sum_le_exp_of_card_and_uniform_bound
    (fun a => allocatedGridPointCap B P a (rowSets a.1)) (by positivity : 0 ≤ allocatedSpectrumCardEnvelope m D p + 1)
    (allocatedIntegerAxes_card_le B rowSets h) (allocatedGridPointCap_exp_bound B rowSets h hq hP hp hPp)
  have hplus := one_add_le_exp_succ
    (by positivity : 0 ≤ D + D * (allocatedSpectrumCardEnvelope m D p + 1)) hs
  rw [add_comm]
  exact hplus

theorem allocatedGridRetainedFrequency_exp_bound (hq : Fintype.card α ≤ m + 1) {P p ε E : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p) (hε : 0 < ε) (hE : 0 ≤ E)
    (hεE : ε⁻¹ ≤ Real.exp E) (a : Σ j : Fin m, Fin (n j)) :
    positiveRetainedFrequencyBound a.1.val (rowSets a.1).card P (allocatedGridTorusFactor B α a)
      (positiveModerateRetainedBias a.1.val (rowSets a.1).card
        ((layerTailDegree m + 2) * (rowSets a.1).card) P (allocatedGridTorusFactor B α a)
        ((2 * (allocatedGridTorusFactor B α a : ℝ)) ^ (rowSets a.1).card) ε) ≤
      Real.exp (allocatedSpectrumFrequencyEnvelope m D p E) := by
  obtain ⟨hV, hW⟩ := allocatedSpectrum_scales B rowSets h a
  obtain ⟨hT, hScale⟩ := allocatedSpectrumScaleLogs_nonneg h.nonneg
  have hf := positiveRetainedFrequencyBound_exp_bound a.1.val (rowSets a.1).card
    ((layerTailDegree m + 2) * (rowSets a.1).card) hP (Nat.cast_nonneg _) (by positivity) hε
    hp hT hScale hE hPp hV hW hεE
  exact hf.trans (Real.exp_le_exp.mpr (allocatedSpectrumFrequencyEnvelope_member m h.nonneg hp hE
    a.1 (rowSets a.1).card (finiteBooleanRows_card_le (rowSets a.1) hq)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

def allocatedInactiveTorusLog {A : Type*} [Semiring A] (D : A) : A := D ^ 2 + 3 * D + 9

def allocatedInactiveScaleLog {A : Type*} [Semiring A] (D : A) : A :=
  D * allocatedInactiveTorusLog D

def allocatedInactiveSpectrumLog {A : Type*} [Semiring A] (m : ℕ) (D p E : A) : A :=
  ∑ j : Fin m, ∑ k : Fin (2 ^ (m + 1) + 1),
    uniformRetainedComplexityLog j.val k.val ((j.val + 1) * k.val)
      p (allocatedInactiveTorusLog D) (allocatedInactiveScaleLog D) E

noncomputable def allocatedInactiveSpectrumPrimitiveLog {A : Type*} [Semiring A]
    (m : ℕ) (p E : A) : A :=
  allocatedInactiveSpectrumLog m (allocatedComparisonDimension m p) p E

theorem allocatedInactiveScaleLogs_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ allocatedInactiveTorusLog D ∧ 0 ≤ allocatedInactiveScaleLog D := by
  unfold allocatedInactiveScaleLog allocatedInactiveTorusLog
  exact ⟨by positivity, by positivity⟩

theorem allocatedInactiveSpectrumLog_nonneg (m : ℕ) {D p E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E) :
    0 ≤ allocatedInactiveSpectrumLog m D p E := by
  obtain ⟨hV, hW⟩ := allocatedInactiveScaleLogs_nonneg hD
  exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ =>
    (uniformRetainedComplexityLog_bounds j.val k.val ((j.val + 1) * k.val) hp hV hW hE).1))

theorem allocatedInactiveSpectrumLog_member (m : ℕ) {D p E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (j : Fin m) (k : ℕ) (hk : k ≤ 2 ^ (m + 1)) :
    uniformRetainedComplexityLog j.val k ((j.val + 1) * k)
        p (allocatedInactiveTorusLog D) (allocatedInactiveScaleLog D) E ≤
      allocatedInactiveSpectrumLog m D p E := by
  obtain ⟨hV, hW⟩ := allocatedInactiveScaleLogs_nonneg hD
  have hn (a : Fin m) (b : Fin (2 ^ (m + 1) + 1)) :
      0 ≤ uniformRetainedComplexityLog a.val b.val ((a.val + 1) * b.val)
        p (allocatedInactiveTorusLog D) (allocatedInactiveScaleLog D) E :=
    (uniformRetainedComplexityLog_bounds _ _ _ hp hV hW hE).1
  have hinner := Finset.single_le_sum (fun b _ => hn j b)
    (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 ^ (m + 1) + 1)))
  exact hinner.trans (Finset.single_le_sum
    (fun a _ => Finset.sum_nonneg (fun b _ => hn a b)) (Finset.mem_univ j))

theorem exists_allocatedInactiveSpectrumPrimitiveLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p →
      allocatedInactiveSpectrumPrimitiveLog m p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedInactiveSpectrumPrimitiveLog m Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedInactiveSpectrumPrimitiveLog, allocatedInactiveSpectrumLog,
    allocatedComparisonDimension, allocatedInactiveTorusLog, allocatedInactiveScaleLog,
    uniformRetainedComplexityLog, uniformSpectrumSizeLog, uniformSpectrumCardLog,
    uniformRetainedFrequencyLog, uniformRetainedDenominatorLog, uniformRetainedBiasLog,
    uniformBlockAccuracyLog, majorArcSpectrumLog, majorArcCoverLog, majorArcLengthLog,
    majorArcBiasLog, majorArcErrorLog, majorArcLocalizationLog,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow] using hbound p hp

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)

include h

theorem allocatedInactiveSpectrum_scales (a : Σ j : Fin m, Fin (n j)) :
    let V := (blockTorusFactor (Fintype.card α) (a.1.val + 1)
      (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 2 : ℝ) * 2 ^ (a.1.val + 2)
    V ≤ Real.exp (allocatedInactiveTorusLog D) ∧
      V ^ (rowSets a.1).card ≤ Real.exp (allocatedInactiveScaleLog D) := by
  have hD := h.nonneg
  have hblock := blockJetScaleBound_four_exp (Fintype.card α) (a.1.val + 1)
    (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) hD h.cube (h.layer_degree B a.1)
    (allocatedIntegerBlock_card_le B rowSets h a.1 a.2)
  have h24 : blockJetScaleBound (Fintype.card α) (a.1.val + 1)
      (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 2 ≤
      blockJetScaleBound (Fintype.card α) (a.1.val + 1)
        (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 4 := by
    unfold blockJetScaleBound
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have ht : (blockTorusFactor (Fintype.card α) (a.1.val + 1)
      (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 2 : ℝ) ≤ Real.exp (D ^ 2 + 2 * D + 8) := by
    have hraw := blockTorusFactor_upper (Fintype.card α) (a.1.val + 1)
      (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) (by norm_num : (0 : ℝ) ≤ 2)
    have hupper := two_mul_add_three_exp_bound
      (by positivity : 0 ≤ D ^ 2 + 2 * D + 4) hblock
    have hupper' : 2 * blockJetScaleBound (Fintype.card α) (a.1.val + 1)
        (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 4 + 3 ≤ Real.exp (D ^ 2 + 2 * D + 8) :=
      hupper.trans_eq (by congr 1; ring)
    linarith only [hraw, h24, hupper']
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hdegree : ((a.1.val + 2 : ℕ) : ℝ) ≤ D + 1 := by
    have hdeg := h.layer_degree B a.1
    push_cast at hdeg ⊢
    linarith
  have hcost : (2 : ℝ) ^ (a.1.val + 2) ≤ Real.exp (D + 1) := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (a.1.val + 2) hdegree
  have hV : (blockTorusFactor (Fintype.card α) (a.1.val + 1)
      (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 2 : ℝ) * 2 ^ (a.1.val + 2) ≤
      Real.exp (allocatedInactiveTorusLog D) := by
    have hh := (mul_le_mul ht hcost (by positivity) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
    exact hh.trans_eq (by unfold allocatedInactiveTorusLog; congr 1; ring)
  have hrows : ((rowSets a.1).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using h.rows a.1
  exact ⟨hV, pow_le_exp_mul_of_le_exp (by positivity) hV
    (allocatedInactiveScaleLogs_nonneg hD).1 (rowSets a.1).card hrows⟩

theorem allocatedInactiveSpectrum_exp_bounds (hq : Fintype.card α ≤ m + 1) {P p ε E : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (a : Σ j : Fin m, Fin (n j)) :
    let k := (rowSets a.1).card
    let t := (a.1.val + 1) * k
    let V := (blockTorusFactor (Fintype.card α) (a.1.val + 1)
      (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 2 : ℝ) * 2 ^ (a.1.val + 2)
    let ζ := uniformBlockRetainedBias a.1.val k t P V (V ^ k) ε
    let Λ := allocatedInactiveSpectrumLog m D p E
    uniformSpectrumAbsoluteCap a.1.val k t P V (V ^ k) + 1 ≤ Real.exp Λ ∧
      uniformSpectrumSizeConstant a.1.val k t P V (V ^ k) /
        ε ^ max (majorArcSpectrumExponent a.1.val k) (majorArcLengthExponent a.1.val * t) ≤ Real.exp Λ ∧
      2 * majorArcCoverConstant a.1.val k P V / ζ ^ majorArcCoverExponent a.1.val k ≤ Real.exp Λ ∧
      uniformCharacterDenominatorBound a.1.val k t P V (V ^ k) ζ ≤ Real.exp Λ := by
  obtain ⟨hV, hW⟩ := allocatedInactiveSpectrum_scales B rowSets h a
  obtain ⟨hv, hw⟩ := allocatedInactiveScaleLogs_nonneg h.nonneg
  obtain ⟨hcap, hcard, hfreq, hden⟩ := uniformRetainedComplexity_exp_bounds a.1.val
    (rowSets a.1).card ((a.1.val + 1) * (rowSets a.1).card)
    hP (by positivity) (by positivity) hε hε1 hp hv hw hE hPp hV hW hεE
  have henv := Real.exp_le_exp.mpr (allocatedInactiveSpectrumLog_member m h.nonneg hp hE
    a.1 (rowSets a.1).card (finiteBooleanRows_card_le (rowSets a.1) hq))
  exact ⟨hcap.trans henv, hcard.trans henv, hfreq.trans henv, hden.trans henv⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

noncomputable def allocatedSiteSpectrumCapLog {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  allocatedGridFamilyLog m (allocatedComparisonDimension m p) p

noncomputable def allocatedSiteSpectrumInput {A : Type*} [Semiring A] (m : ℕ) (p w v E : A) : A :=
  allocatedSiteConstructionLog m p w v E (allocatedSiteSpectrumCapLog m p)

noncomputable def allocatedSiteSpectrumFrequencyLog {A : Type*} [Semiring A]
    (m : ℕ) (p w v E : A) : A :=
  allocatedSpectrumFrequencyEnvelope m (allocatedComparisonDimension m p) p
    (allocatedSiteSpectrumInput m p w v E)

noncomputable def allocatedSiteSpectrumLog {A : Type*} [Semiring A] (m : ℕ) (p w v E : A) : A :=
  allocatedSiteSpectrumInput m p w v E + allocatedSiteSpectrumFrequencyLog m p w v E +
    2 * allocatedComparisonDimension m p + 13

theorem allocatedSiteSpectrumLog_bounds (m : ℕ) {p w v E : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    0 ≤ allocatedSiteSpectrumCapLog m p ∧ 0 ≤ allocatedSiteSpectrumInput m p w v E ∧
      0 ≤ allocatedSiteSpectrumFrequencyLog m p w v E ∧ 0 ≤ allocatedSiteSpectrumLog m p w v E ∧
      allocatedSiteSpectrumInput m p w v E ≤ allocatedSiteSpectrumLog m p w v E ∧
      allocatedSiteSpectrumFrequencyLog m p w v E + 2 * allocatedComparisonDimension m p + 13 ≤
        allocatedSiteSpectrumLog m p w v E := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hC : 0 ≤ allocatedSiteSpectrumCapLog m p := allocatedGridFamilyLog_nonneg m hD hp
  have hI : 0 ≤ allocatedSiteSpectrumInput m p w v E :=
    (allocatedSiteConstructionLog_bounds m hp hw hv hE hC).1
  have hF : 0 ≤ allocatedSiteSpectrumFrequencyLog m p w v E :=
    allocatedSpectrumFrequencyEnvelope_nonneg m hD hp hI
  refine ⟨hC, hI, hF, ?_, ?_, ?_⟩
  all_goals unfold allocatedSiteSpectrumLog; linarith

theorem exists_allocatedSiteSpectrumLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → allocatedSiteSpectrumLog m p p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ :=
    allocatedSiteSpectrumLog m Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedSiteSpectrumLog, allocatedSiteSpectrumInput, allocatedSiteSpectrumCapLog,
    allocatedSiteSpectrumFrequencyLog, allocatedSpectrumFrequencyEnvelope, allocatedGridFamilyLog,
    allocatedSpectrumCardEnvelope, allocatedGridTorusLog, allocatedSpectrumScaleLog,
    positiveRetainedFrequencyLog, positiveSpectrumCardLog, positiveRetainedBiasLog,
    positiveModerateAccuracyLog, positiveModerateSpectrumLog, positiveModerateCoverLog,
    positiveModerateLengthLog, majorArcCoverLog, majorArcErrorLog, majorArcLengthLog,
    majorArcLocalizationLog, majorArcBiasLog, allocatedSiteConstructionLog, allocatedComparisonDimension,
    allocatedNaturalSiteLog, uniformProductAccuracyLog, allocatedSitePointToleranceLog,
    allocatedSiteFamilyWindowLog, allocatedSiteAxisWindowLog, allocatedSiteCoefficientLog,
    allocatedSiteSpatialMassLog, coefficientMajorantMassLog, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_pow] using hbound p hp

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

theorem allocatedSiteSpectrum_primitive_budget
    (hq : Fintype.card α ≤ m + 1) {p w v E P : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) (hP : 1 ≤ P) (hPp : P ≤ Real.exp p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    let δ := allocatedSitePrimitiveTolerance m p w v E
    let halfAccuracy := uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j)))
      (allocatedGridFamilyCap B (fun a => rowSets a.1) P + 1)
      (allocatedSitePointTolerance (G := G) B rowSets δ) / 2
    let frequency := fun a : Σ j : Fin m, Fin (n j) => Real.toNNReal
      (positiveRetainedFrequencyBound a.1.val (rowSets a.1).card P (allocatedGridTorusFactor B α a)
        (positiveModerateRetainedBias a.1.val (rowSets a.1).card ((layerTailDegree m + 2) * (rowSets a.1).card)
          P (allocatedGridTorusFactor B α a) ((2 * (allocatedGridTorusFactor B α a : ℝ)) ^ (rowSets a.1).card)
          halfAccuracy))
    let Λ := allocatedSiteSpectrumLog m p w v E
    ∀ a : Σ j : Fin m, Fin (n j),
      allocatedNaturalSiteRadius (G := G) B a.1 a.2 (rowSets a.1) + 1 / 4 ≤ Real.exp Λ ∧
      (halfAccuracy / (allocatedGridPointCap B P a (rowSets a.1) + 1))⁻¹ ≤ Real.exp Λ ∧
      (((CircleFourier.characterLipConstant * ((rowSets a.1).card * frequency a) + 4) *
        (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) : ℝ) ≤ Real.exp Λ := by
  let D := allocatedComparisonDimension m p
  let δ := allocatedSitePrimitiveTolerance m p w v E
  let halfAccuracy := uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j)))
    (allocatedGridFamilyCap B (fun a => rowSets a.1) P + 1)
    (allocatedSitePointTolerance (G := G) B rowSets δ) / 2
  let frequency := fun a : Σ j : Fin m, Fin (n j) => Real.toNNReal
    (positiveRetainedFrequencyBound a.1.val (rowSets a.1).card P (allocatedGridTorusFactor B α a)
      (positiveModerateRetainedBias a.1.val (rowSets a.1).card ((layerTailDegree m + 2) * (rowSets a.1).card)
        P (allocatedGridTorusFactor B α a) ((2 * (allocatedGridTorusFactor B α a : ℝ)) ^ (rowSets a.1).card)
        halfAccuracy))
  have hd := allocatedComparisonDimensions_of_primitive B
    (O := fun j => (rowSets j : Type _)) (fun _ => Subtype.val) hq
    (fun _ => Subtype.val_injective) hp hvars hI hn
  obtain ⟨hT, hInput, hF, _, hInputΛ, hFreqΛ⟩ := allocatedSiteSpectrumLog_bounds m hp hw hv hE
  have hcap := allocatedGridFamilyCap_exp_bound B rowSets hd hq hP hp hPp
  have hsite := allocatedSiteConstruction_primitive_budget B rowSets hq hp hw hv hE hT hP hvars hI hn hcap
  have hδ := allocatedSitePrimitiveTolerance_pos m p w v E
  have hpoint := (allocatedSitePointTolerance_spec (G := G) B rowSets hδ).1
  have hfamily := allocatedGridFamilyCap_nonneg B (fun a => rowSets a.1) hP
  have hhalf : 0 < halfAccuracy := div_pos
    (uniformProductAccuracy_spec _ (by positivity) hpoint).1 (by norm_num)
  dsimp only
  intro a
  have hlocal := hsite a
  have hcap0 : 0 ≤ allocatedGridPointCap B P a (rowSets a.1) :=
    zero_le_one.trans (allocatedGridPointCap_one_le B hP a (rowSets a.1))
  have hhalfInv : halfAccuracy⁻¹ ≤ Real.exp (allocatedSiteSpectrumInput m p w v E) := by
    calc
      _ ≤ (halfAccuracy / (allocatedGridPointCap B P a (rowSets a.1) + 1))⁻¹ := by
        have hstep : halfAccuracy⁻¹ ≤
            (allocatedGridPointCap B P a (rowSets a.1) + 1) * halfAccuracy⁻¹ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show (1 : ℝ) ≤ allocatedGridPointCap B P a (rowSets a.1) + 1 by linarith)
            (inv_nonneg.mpr hhalf.le)
        have heq : (halfAccuracy / (allocatedGridPointCap B P a (rowSets a.1) + 1))⁻¹ =
            (allocatedGridPointCap B P a (rowSets a.1) + 1) * halfAccuracy⁻¹ :=
          (inv_div _ _).trans (div_eq_mul_inv _ _)
        exact hstep.trans_eq heq.symm
      _ ≤ _ := hlocal.2
  have hf := allocatedGridRetainedFrequency_exp_bound B rowSets hd hq hP hp hPp hhalf hInput hhalfInv a
  have hfrequency : (frequency a : ℝ) ≤ Real.exp (allocatedSiteSpectrumFrequencyLog m p w v E) :=
    coe_toNNReal_le_exp hf
  have hrow : ((rowSets a.1).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using hd.rows a.1
  have hrowexp : ((rowSets a.1).card : ℝ) ≤ Real.exp D :=
    hrow.trans (by linarith [Real.add_one_le_exp D])
  have hchar : (CircleFourier.characterLipConstant : ℝ) ≤ Real.exp 8 := by
    rw [CircleFourier.coe_characterLipConstant]
    linarith [Real.pi_lt_four, Real.add_one_le_exp (8 : ℝ)]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ Fintype.card α ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (Fintype.card α) hd.cube
  have hrowFreq := (mul_le_mul hrowexp hfrequency (frequency a).coe_nonneg (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hprod := (mul_le_mul hchar hrowFreq (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hD := hd.nonneg
  have hplus := add_le_exp_add_one
    (by positivity : 0 ≤ 8 + (D + allocatedSiteSpectrumFrequencyLog m p w v E))
    (by norm_num : (0 : ℝ) ≤ 4) hprod
    (show (4 : ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp (4 : ℝ)])
  have htotal := (mul_le_mul hplus hpow (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have htotal' : ((CircleFourier.characterLipConstant : ℝ) *
      ((rowSets a.1).card * (frequency a : ℝ)) + 4) * (2 : ℝ) ^ Fintype.card α ≤
      Real.exp (allocatedSiteSpectrumFrequencyLog m p w v E + 2 * D + 13) :=
    htotal.trans_eq (by congr 1; ring)
  refine ⟨hlocal.1.trans (Real.exp_le_exp.mpr hInputΛ),
    hlocal.2.trans (Real.exp_le_exp.mpr hInputΛ), ?_⟩
  have hout := htotal'.trans (Real.exp_le_exp.mpr hFreqΛ)
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_pow] using hout

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedOriginalSampleForecastMeanRiemann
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

noncomputable def allocatedOriginalSampleForecastSource (sample : Sample) : Measure Domain :=
  (sigmaAxisMeasure (fun _ : X => Measure.map
    (canonicalSpatialKernelMap s root D (W := W) (L := L))
    (realDensityMeasure volume (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ Empty))))).prod
      ((unitBoxMeasure Input).map (allocatedOriginalSampleLiftMap B U basis S lower width sample))

variable (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)

include hR hσ hδ hw hl in
theorem allocatedOriginalSampleForecastSource_ae_density
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W) :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
      allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L) B U basis S s root D lower width sample =
        realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
          B U basis S s root D hp hW hL hB lower width sample) := by
  filter_upwards [allocatedSampleRestrictedProfileNoise_short_ae_abs_le B U basis hR hσ S]
    with sample hr
  have he := allocatedFixedPathForecastDensity_image_law (X := X)
    B short R σ s root D hp hW hL (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
    zero_lt_one hroot (by simp only [Matrix.det_isEmpty, abs_one, le_refl])
  simpa only [allocatedOriginalSampleForecastSource, allocatedOriginalSampleForecastDensity,
    allocatedOriginalSampleLiftMap_eq_fixedPath B U basis S lower width hR hσ sample] using he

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

include hδ hw hl in
theorem allocatedOriginalSampleForecastSource_density_of_supported
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W) :
    allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample =
      realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
        B U basis S s root D hp hW hL hB lower width sample) := by
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have he := allocatedFixedPathForecastDensity_image_law (X := X)
    B short R σ s root D hp hW hL (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
    zero_lt_one hroot (by simp only [Matrix.det_isEmpty, abs_one, le_refl])
  simpa only [allocatedOriginalSampleForecastSource, allocatedOriginalSampleForecastDensity,
    allocatedOriginalSampleLiftMap_eq_fixedPath B U basis S lower width hR hσ sample] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

noncomputable def canonicalZeroSpatialLaw
    {X Zsp : Type*} [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ) (W L : ℝ) :
    Measure ((Σ _ : X, Unit ⊕ Empty) → ℝ) :=
  sigmaAxisMeasure (fun _ : X => Measure.map
    (canonicalSpatialKernelMap s root D (W := W) (L := L))
    (realDensityMeasure volume (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ Empty))))

theorem canonicalZeroSpatialLaw_eq_density
    {X Zsp : Type*} [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L) :
    canonicalZeroSpatialLaw (X := X) s root D W L =
      realDensityMeasure volume
        (canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL) :=
  canonicalZeroSpatialJointDensity_image_law s root D hp hW hL

theorem canonicalZeroSpatialLaw_probability
    {X Zsp : Type*} [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L) :
    IsProbabilityMeasure (canonicalZeroSpatialLaw (X := X) s root D W L) := by
  rw [canonicalZeroSpatialLaw_eq_density s root D hp hW hL]
  have hd := canonicalZeroSpatialJointDensity_probability_data (X := X) s root D hp hW hL
  exact realDensityMeasure_probability volume _ hd.2.1 hd.1 hd.2.2

namespace VectorPolynomial

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))

variable (lower width : ∀ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

theorem allocatedOriginalSampleLiftMap_fixed_measurable (sample : Sample) :
    Measurable (allocatedOriginalSampleLiftMap B U basis S lower width sample) :=
  Measurable.of_uncurry_left (f := allocatedOriginalSampleLiftMap B U basis S lower width)
    (x := sample) (allocatedOriginalSampleLiftMap_measurable B U basis S lower width)

variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

include hp hW hL in
theorem allocatedOriginalSampleForecastSource_probability (sample : Sample) :
    IsProbabilityMeasure (allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample) := by
  let :=  canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  let : IsProbabilityMeasure ((unitBoxMeasure Input).map
      (allocatedOriginalSampleLiftMap B U basis S lower width sample)) :=
    inferInstance
  change IsProbabilityMeasure ((canonicalZeroSpatialLaw (X := X) s root D W L).prod _)
  infer_instance

include hp hW hL in
theorem allocatedOriginalSampleForecastSource_integral
    (sample : Sample) (φ : Domain → ℂ) (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C) :
    (∫ p, φ p ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample) =
      ∫ z, ∫ x, φ (z, allocatedOriginalSampleLiftMap B U basis S lower width sample x)
        ∂unitBoxMeasure Input ∂canonicalZeroSpatialLaw (X := X) s root D W L := by
  let :=  canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  exact probability_prod_map_integral (canonicalZeroSpatialLaw (X := X) s root D W L)
    (unitBoxMeasure Input) (allocatedOriginalSampleLiftMap B U basis S lower width sample)
    (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample) φ hφ hC

include hp hW hL in
theorem allocatedOriginalSampleForecastSource_real_integral
    (sample : Sample) (φ : Domain → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C) :
    (∫ p, φ p ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample) =
      ∫ z, ∫ x, φ (z, allocatedOriginalSampleLiftMap B U basis S lower width sample x)
        ∂unitBoxMeasure Input ∂canonicalZeroSpatialLaw (X := X) s root D W L := by
  let :=  canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  exact probability_prod_map_real_integral (canonicalZeroSpatialLaw (X := X) s root D W L)
    (unitBoxMeasure Input) (allocatedOriginalSampleLiftMap B U basis S lower width sample)
    (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample) φ hφ hC

omit [Fintype X] in
theorem allocatedOriginalSampleForecastPartial_measurable
    (sample : Sample) (φ : Domain → ℂ) (hφ : Measurable φ) :
    Measurable (fun z => ∫ x, φ (z, allocatedOriginalSampleLiftMap B U basis S lower width sample x)
      ∂unitBoxMeasure Input) := by
  exact probability_partial_map_integral_measurable (unitBoxMeasure Input)
    (allocatedOriginalSampleLiftMap B U basis S lower width sample)
    (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample) φ hφ

omit [Fintype X] in
theorem allocatedOriginalSampleForecastPartial_norm_le
    (sample : Sample) (φ : Domain → ℂ) {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C)
    (z : Spatial → ℝ) :
    ‖∫ x, φ (z, allocatedOriginalSampleLiftMap B U basis S lower width sample x)
      ∂unitBoxMeasure Input‖ ≤ C := by
  exact probability_partial_map_integral_norm_le (unitBoxMeasure Input)
    (allocatedOriginalSampleLiftMap B U basis S lower width sample) φ hC z

include hp hW hL in
theorem allocatedOriginalSampleForecastPartial_integrable
    (sample : Sample) (φ : Domain → ℂ) (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C) :
    Integrable (fun z => ∫ x, φ (z, allocatedOriginalSampleLiftMap B U basis S lower width sample x)
      ∂unitBoxMeasure Input) (canonicalZeroSpatialLaw (X := X) s root D W L) := by
  let :=  canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  exact probability_partial_map_integral_integrable (canonicalZeroSpatialLaw (X := X) s root D W L)
    (unitBoxMeasure Input) (allocatedOriginalSampleLiftMap B U basis S lower width sample)
    (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample) φ hφ hC

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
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

theorem allocatedOriginalSampleForecastSource_progression_density
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (sample : Sample)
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
    :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample =
    realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
      B U basis S s root D hp hW hL hB lower width sample) := by
  intro lower width
  have hgeom (j : Input) := progression_slice_endpoint_geometry (c j) S.positive
    (hstep j) (hH j) hδ (hsubset j) (hdense j)
  exact allocatedOriginalSampleForecastSource_density_of_supported (X := X) B U basis hR hσ S
    s root D hp hW hL hB lower width (half_pos hδ)
    (fun a p => (hgeom ⟨a, p⟩).2.1) (fun a p => (hgeom ⟨a, p⟩).1) sample hs hroot

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))

variable (lower width : ∀ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

include hp hW hL in
theorem allocatedOriginalSampleForecastExpectation_eq_iterated
    (φ : Sample × Domain → ℂ) (hφ : Measurable φ)
    (hφ1 : ∀ p, ‖φ p‖ ≤ 1) (sample : Sample) :
    (∫ z, φ (sample, z) ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample) =
      ∫ z, ∫ x, φ (sample, (z, allocatedOriginalSampleLiftMap B U basis S lower width sample x))
        ∂unitBoxMeasure Input ∂canonicalZeroSpatialLaw (X := X) s root D W L := by
  exact allocatedOriginalSampleForecastSource_integral B U basis S lower width s root D hp hW hL
    sample (fun z => φ (sample, z))
    (hφ.comp (measurable_const.prodMk measurable_id)) (fun z => hφ1 (sample, z))

include hp hW hL in
theorem allocatedOriginalSampleForecastExpectation_norm_le
    (φ : Sample × Domain → ℂ) (hφ1 : ∀ p, ‖φ p‖ ≤ 1) (sample : Sample) :
    ‖∫ z, φ (sample, z) ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample‖ ≤ 1 := by
  let := allocatedOriginalSampleForecastSource_probability (X := X)
    B U basis S lower width s root D hp hW hL sample
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample)
    (ae_of_all _ (fun z => hφ1 (sample, z)))

include hp hW hL in
theorem allocatedOriginalSampleFiniteExpectation_measurable
    {T : Type*} [Fintype T] (p : FiniteProbabilityWeights T) (input : T → Input → ℝ)
    (φ : Sample × Domain → ℂ) (hφ : Measurable φ) :
    Measurable (fun sample => ∫ z, p.complexMean (fun t =>
      φ (sample, (z, allocatedOriginalSampleLiftMap B U basis S lower width sample (input t))))
      ∂canonicalZeroSpatialLaw (X := X) s root D W L) := by
  let := canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  exact genericSampleFiniteExpectation_measurable
    (canonicalZeroSpatialLaw (X := X) s root D W L) p input
    (fun q : Sample × (Input → ℝ) => allocatedOriginalSampleLiftMap B U basis S lower width q.1 q.2)
    (allocatedOriginalSampleLiftMap_measurable B U basis S lower width) φ hφ

include hp hW hL in
theorem allocatedOriginalSampleFiniteExpectation_norm_le
    {T : Type*} [Fintype T] (p : FiniteProbabilityWeights T) (input : T → Input → ℝ)
    (φ : Sample × Domain → ℂ) (hφ1 : ∀ q, ‖φ q‖ ≤ 1) (sample : Sample) :
    ‖∫ z, p.complexMean (fun t =>
      φ (sample, (z, allocatedOriginalSampleLiftMap B U basis S lower width sample (input t))))
      ∂canonicalZeroSpatialLaw (X := X) s root D W L‖ ≤ 1 := by
  let := canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  exact genericSampleFiniteExpectation_norm_le
    (canonicalZeroSpatialLaw (X := X) s root D W L) p input
    (fun q : Sample × (Input → ℝ) => allocatedOriginalSampleLiftMap B U basis S lower width q.1 q.2)
    φ hφ1 sample

include hp hW hL in
theorem allocatedOriginalSampleForecastExpectation_measurable
    (φ : Sample × Domain → ℂ) (hφ : Measurable φ) (hφ1 : ∀ p, ‖φ p‖ ≤ 1) :
    Measurable (fun sample => ∫ z, φ (sample, z)
      ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
        B U basis S s root D lower width sample) := by
  let := canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  have h := genericSampleDoubleExpectation_measurable
    (canonicalZeroSpatialLaw (X := X) s root D W L) (unitBoxMeasure Input)
    (fun q : Sample × (Input → ℝ) => allocatedOriginalSampleLiftMap B U basis S lower width q.1 q.2)
    (allocatedOriginalSampleLiftMap_measurable B U basis S lower width) φ hφ
  convert h using 1
  funext sample
  exact allocatedOriginalSampleForecastExpectation_eq_iterated B U basis S lower width
    s root D hp hW hL φ hφ hφ1 sample

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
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

theorem allocatedOriginalSampleForecast_contained_residue_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (sample : Sample)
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
    (φ : (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℝ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    |(∫ z, (containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).mean
        (fun v => φ (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ y ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
        B U basis S s root D lower width sample| ≤
      (2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε := by
  classical
  intro lower width K
  let := canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  rw [allocatedOriginalSampleForecastSource_real_integral B U basis S lower width
    s root D hp hW hL sample φ hφ.continuous.measurable hφone]
  apply finiteProbability_tensor_comparison
    (canonicalZeroSpatialLaw (X := X) s root D W L) _ (unitBoxMeasure Input) _ _
    (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample)
    φ hφ.continuous.measurable hφone
  intro z
  have hφz : LipschitzWith Kφ (fun y : Output → ℝ => φ (z, y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hφ.dist_le_mul (z, x) (z, y)
  exact allocatedOriginalSampleLift_contained_residue_riemann_of_supported
    B U basis hR hσ S sample hs step H c hstep hH hδ hsubset hdense
    q hq residue hsize hsmall hε hmesh (fun y => φ (z, y)) hφz (fun y => hφone (z, y))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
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

theorem allocatedOriginalSampleForecast_contained_residue_complex_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (sample : Sample)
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
    (φ : (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℂ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    ‖(∫ z, (containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).complexMean
        (fun v => φ (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ y ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
        B U basis S s root D lower width sample‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε) := by
  classical
  intro lower width K
  let μ := canonicalZeroSpatialLaw (X := X) s root D W L
  let ν := allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
    B U basis S s root D lower width sample
  let p := containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
    (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
    (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)
  let F := allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1) sample
  let f := fun (z : (Σ _ : X, Unit ⊕ Empty) → ℝ)
      (v : PrincipalIntegerTuples activeB activeDegree Empty (fun _ => S.value)) =>
    φ (z, F (fun j => (v j none : ℝ) / S.value))
  let : IsProbabilityMeasure μ := canonicalZeroSpatialLaw_probability s root D hp hW hL
  let : IsProbabilityMeasure ν := allocatedOriginalSampleForecastSource_probability
    B U basis S lower width s root D hp hW hL sample
  have hiφ : Integrable φ ν :=
    Integrable.mono' (integrable_const (1 : ℝ)) hφ.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hφone)
  have hif : Integrable (fun z => p.complexMean (f z)) μ := by
    apply p.complexMean_integrable μ f
    intro v
    apply Integrable.mono' (integrable_const (1 : ℝ))
      (hφ.continuous.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => hφone _)
  have hφre : LipschitzWith Kφ (fun y => (φ y).re) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using hφ.dist_le_mul x y)
  have hφim : LipschitzWith Kφ (fun y => (φ y).im) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using hφ.dist_le_mul x y)
  have hre := allocatedOriginalSampleForecast_contained_residue_riemann
    B U basis hR hσ S s root D hp hW hL sample hs step H c hstep hH hδ hsubset hdense
    q hq residue hsize hsmall hε hmesh (fun y => (φ y).re) hφre
    (fun y => (Complex.abs_re_le_norm (φ y)).trans (hφone y))
  have him := allocatedOriginalSampleForecast_contained_residue_riemann
    B U basis hR hσ S s root D hp hW hL sample hs step H c hstep hH hδ hsubset hdense
    q hq residue hsize hsmall hε hmesh (fun y => (φ y).im) hφim
    (fun y => (Complex.abs_im_le_norm (φ y)).trans (hφone y))
  have hfre : (∫ z, p.complexMean (f z) ∂μ).re =
      ∫ z, p.mean (fun v => (f z v).re) ∂μ := by
    simpa only [RCLike.re_eq_complex_re, FiniteProbabilityWeights.complexMean_re] using
      (integral_re hif).symm
  have hfim : (∫ z, p.complexMean (f z) ∂μ).im =
      ∫ z, p.mean (fun v => (f z v).im) ∂μ := by
    simpa only [RCLike.im_eq_complex_im, FiniteProbabilityWeights.complexMean_im] using
      (integral_im hif).symm
  have hνre : (∫ y, φ y ∂ν).re = ∫ y, (φ y).re ∂ν := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hiφ).symm
  have hνim : (∫ y, φ y ∂ν).im = ∫ y, (φ y).im ∂ν := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hiφ).symm
  change ‖(∫ z, p.complexMean (f z) ∂μ) - ∫ y, φ y ∂ν‖ ≤ _
  calc
    _ ≤ |((∫ z, p.complexMean (f z) ∂μ) - ∫ y, φ y ∂ν).re| +
        |((∫ z, p.complexMean (f z) ∂μ) - ∫ y, φ y ∂ν).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ j, (q : ℝ) / H j + K * ε) +
        ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ j, (q : ℝ) / H j + K * ε) := by
      apply add_le_add
      · rw [Complex.sub_re, hfre, hνre]
        exact hre
      · rw [Complex.sub_im, hfim, hνim]
        exact him
    _ = _ := by ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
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

theorem allocatedOriginalSampleForecast_contained_residue_ae_complex_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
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
    (φ : Sample → (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ sample, LipschitzWith Kφ (φ sample))
    (hφone : ∀ sample y, ‖φ sample y‖ ≤ 1) :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    ‖(∫ z, (containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).complexMean
        (fun v => φ sample (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ sample y ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
        B U basis S s root D lower width sample‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε) := by
  filter_upwards [allocatedCoefficientSource_supported B U basis hR hσ S] with sample hs
  exact allocatedOriginalSampleForecast_contained_residue_complex_riemann B U basis hR hσ S
    s root D hp hW hL sample hs step H c hstep hH hδ hsubset hdense
    q hq residue hsize hsmall hε hmesh (φ sample) (hφ sample) (hφone sample)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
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

theorem allocatedOriginalSampleForecast_contained_residue_mean_complex_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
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
    (φ : Sample × (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℂ)
    (hφm : Measurable φ) {Kφ : ℝ≥0}
    (hφ : ∀ sample, LipschitzWith Kφ (fun y => φ (sample, y)))
    (hφone : ∀ p, ‖φ p‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    (∫ sample, ‖(∫ z, (containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).complexMean
        (fun v => φ (sample, (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value))))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ (sample, y) ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
        B U basis S s root D lower width sample‖
        ∂allocatedCoefficientSource B U basis hR hσ S) ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε) := by
  classical
  intro lower width K
  let μ := allocatedCoefficientSource B U basis hR hσ S
  let : IsProbabilityMeasure μ := allocatedCoefficientSource_probability B U basis hR hσ S
  let p := containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
    (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
    (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)
  let input := fun (v : PrincipalIntegerTuples activeB activeDegree Empty (fun _ => S.value))
    (j : Input) => (v j none : ℝ) / S.value
  let actual := fun sample => ∫ z, p.complexMean (fun v =>
    φ (sample, (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
      sample (input v)))) ∂canonicalZeroSpatialLaw (X := X) s root D W L
  let forecast := fun sample => ∫ y, φ (sample, y)
    ∂allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample
  let bound := 2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
    ∑ j, (q : ℝ) / H j + K * ε)
  have hactual : Measurable actual :=
    allocatedOriginalSampleFiniteExpectation_measurable B U basis S
      (fun _ _ => 0) (fun _ _ => 1) s root D hp hW hL p input φ hφm
  have hforecast : Measurable forecast :=
    allocatedOriginalSampleForecastExpectation_measurable B U basis S lower width
      s root D hp hW hL φ hφm hφone
  have herror : Measurable (fun sample => ‖actual sample - forecast sample‖) :=
    (hactual.sub hforecast).norm
  have hbound : ∀ᵐ sample ∂μ, ‖actual sample - forecast sample‖ ≤ bound :=
    allocatedOriginalSampleForecast_contained_residue_ae_complex_riemann
      B U basis hR hσ S s root D hp hW hL step H c hstep hH hδ hsubset hdense
      q hq residue hsize hsmall hε hmesh (fun sample y => φ (sample, y)) hφ
      (fun sample y => hφone (sample, y))
  have hi : Integrable (fun sample => ‖actual sample - forecast sample‖) μ := by
    apply Integrable.mono' (integrable_const bound) herror.aestronglyMeasurable
    filter_upwards [hbound] with sample hs
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hs
  change (∫ sample, ‖actual sample - forecast sample‖ ∂μ) ≤ bound
  calc
    _ ≤ ∫ _sample, bound ∂μ := integral_mono_ae hi (integrable_const bound) hbound
    _ = bound := by simp only [integral_const, probReal_univ, one_smul]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CanonicalZeroSpatialInputLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

theorem canonicalZeroSpatialInputSource_sigma {X : Type*} [Fintype X]
    (I : X → Type*) [∀ x, Fintype (I x)] :
    unitCoefficientSource (Σ x, I x) =
      sigmaAxisMeasure (fun x => unitCoefficientSource (I x)) := by
  symm
  simp only [unitCoefficientSource]
  rw [sigmaAxisMeasure_density]
  · congr 1
    funext u
    exact (Fintype.prod_sigma (fun a : Σ x, I x => smoothProbabilityProfile (u a))).symm
  · intro x
    exact (smoothProductProfile_contDiff _).continuous.integrable_of_hasCompactSupport
      (smoothProductProfile_compact _)
  · intro x u
    exact (smoothProductProfile_range _ _).1

theorem unitCoefficientSource_split (J I : Type*) [Fintype J] [Fintype I] :
    (unitCoefficientSource (J ⊕ I)).map
        (fun u => ((fun j => u (.inl j)), (fun i => u (.inr i)))) =
      realDensityMeasure volume (smoothSplitProfile J I) := by
  have h := realDensityMeasure_map_equiv
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ I => ℝ)) volume
    (smoothProductProfile (J ⊕ I))
  rw [(volume_measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ I => ℝ)).map_eq] at h
  exact h.trans (by congr 1; funext p; exact (smoothSplitProfile_join J I p).symm)

variable {X Zsp : Type*} [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ) (W L : ℝ)

noncomputable def canonicalZeroSpatialInputIndex :
    (UnselectedColumn s ⊕ (Unit ⊕ Empty)) ≃ Option Zsp where
  toFun := Sum.elim (fun j => some j.val) (Sum.elim (fun _ => none) Empty.elim)
  invFun := fun j => match j with
    | none => .inr (.inl ())
    | some j => .inl ⟨j, by rintro ⟨i, hi⟩; exact Empty.elim i⟩
  left_inv := by
    intro i
    rcases i with j | (u | e)
    · rfl
    · cases u; rfl
    · exact Empty.elim e
  right_inv := by intro j; cases j <;> rfl

noncomputable def canonicalZeroSpatialInputMap
    (u : Option Zsp × X → ℝ) (a : Σ _ : X, Unit ⊕ Empty) : ℝ :=
  canonicalSpatialKernelMap s root D (W := W) (L := L)
    ((fun j => u (some j.val, a.1)),
      (fun i => match i with | .inl _ => u (none, a.1) | .inr e => Empty.elim e)) a.2

theorem canonicalZeroSpatialKernelMap_measurable :
    Measurable (canonicalSpatialKernelMap s root D (W := W) (L := L)) := by
  unfold canonicalSpatialKernelMap
  exact ((matrixSupCLM _).continuous.measurable.comp measurable_snd).add
    ((matrixSupCLM _).continuous.measurable.comp measurable_fst)

omit [Fintype X] in
theorem canonicalZeroSpatialInputMap_measurable :
    Measurable (canonicalZeroSpatialInputMap (X := X) s root D W L) := by
  apply Measurable.of_eval
  intro a
  apply (measurable_pi_apply a.2).comp
  apply (canonicalZeroSpatialKernelMap_measurable s root D W L).comp
  apply Measurable.prodMk
  · exact Measurable.of_eval (fun j => measurable_pi_apply (some j.val, a.1))
  · apply Measurable.of_eval
    intro i
    cases i with
    | inl u => exact measurable_pi_apply (none, a.1)
    | inr e => exact Empty.elim e

noncomputable def canonicalZeroSpatialFlatIndex :
    (Option Zsp × X) ≃ (Σ _ : X, UnselectedColumn s ⊕ (Unit ⊕ Empty)) where
  toFun := fun p => ⟨p.2, (canonicalZeroSpatialInputIndex s).symm p.1⟩
  invFun := fun a => (canonicalZeroSpatialInputIndex s a.2, a.1)
  left_inv := by intro p; simp
  right_inv := by intro a; simp

theorem canonicalZeroSpatialInputMap_law :
    (realDensityMeasure volume (smoothProductProfile (Option Zsp × X))).map
        (canonicalZeroSpatialInputMap (X := X) s root D W L) =
      canonicalZeroSpatialLaw (X := X) s root D W L := by
  let split := fun u : UnselectedColumn s ⊕ (Unit ⊕ Empty) → ℝ =>
    ((fun j => u (.inl j)), (fun i => u (.inr i)))
  let site := canonicalSpatialKernelMap s root D (W := W) (L := L) ∘ split
  have hsplit : Measurable split := by fun_prop
  have hsite : Measurable site :=
    (canonicalZeroSpatialKernelMap_measurable s root D W L).comp hsplit
  have hlaw : (unitCoefficientSource (UnselectedColumn s ⊕ (Unit ⊕ Empty))).map site =
      (realDensityMeasure volume (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ Empty))).map
        (canonicalSpatialKernelMap s root D (W := W) (L := L)) := by
    rw [show site = canonicalSpatialKernelMap s root D (W := W) (L := L) ∘ split from rfl,
      ← Measure.map_map (canonicalZeroSpatialKernelMap_measurable s root D W L) hsplit,
      unitCoefficientSource_split]
  let e := canonicalZeroSpatialFlatIndex (X := X) s
  let reindex := fun u : Option Zsp × X → ℝ => u ∘ e.symm
  have hr : Measurable reindex := by fun_prop
  have hs : Measurable (sigmaAxisSampler (fun _ : X => site)) :=
    sigmaAxisSampler_measurable _ (fun _ => hsite)
  have he : canonicalZeroSpatialInputMap (X := X) s root D W L =
      sigmaAxisSampler (fun _ : X => site) ∘ reindex := by
    funext u a
    rfl
  rw [he, ← Measure.map_map hs hr]
  change ((unitCoefficientSource (Option Zsp × X)).map (fun u => u ∘ e.symm)).map _ = _
  rw [unitCoefficientSource_reindex e, canonicalZeroSpatialInputSource_sigma,
    sigmaAxisSampler_image_law _ _ (fun _ => hsite)]
  simp_rw [hlaw]
  rfl

theorem canonicalZeroSpatialInputMap_integral_complex
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ) (hφ : Measurable φ) :
    (∫ y, φ y ∂canonicalZeroSpatialLaw (X := X) s root D W L) =
      ∫ u, (smoothProductProfile (Option Zsp × X) u : ℂ) *
        φ (canonicalZeroSpatialInputMap (X := X) s root D W L u) := by
  rw [← canonicalZeroSpatialInputMap_law s root D W L,
    integral_map (canonicalZeroSpatialInputMap_measurable s root D W L).aemeasurable
      hφ.aestronglyMeasurable,
    realDensityMeasure_integral_complex volume _
      (smoothProductProfile_contDiff _).continuous.measurable
      (fun u => (smoothProductProfile_range _ u).1)]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedOriginalSampleForecastDensityRiemann
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory

theorem forecast_real_integral_error_transport {Y : Type*} [MeasurableSpace Y]
    {μ ν : Measure Y} (h : μ = ν) (φ : Y → ℝ) {a ε : ℝ}
    (ha : |a - ∫ y, φ y ∂μ| ≤ ε) : |a - ∫ y, φ y ∂ν| ≤ ε := by
  cases h
  exact ha

theorem forecast_complex_integral_error_transport {Y : Type*} [MeasurableSpace Y]
    {μ ν : Measure Y} (h : μ = ν) (φ : Y → ℂ) {a : ℂ} {ε : ℝ}
    (ha : ‖a - ∫ y, φ y ∂μ‖ ≤ ε) : ‖a - ∫ y, φ y ∂ν‖ ≤ ε := by
  cases h
  exact ha

end Erdos3

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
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

theorem allocatedOriginalSampleForecastDensity_contained_residue_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (sample : Sample)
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
    (φ : (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℝ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    |(∫ z, (containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).mean
        (fun v => φ (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ y ∂realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
        B U basis S s root D hp hW hL hB lower width sample)| ≤
      (2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε := by
  classical
  intro lower width K
  have he := allocatedOriginalSampleForecastSource_progression_density (X := X) B U basis hR hσ S
    s root D hp hW hL hB hroot sample hs step H c hstep hH hδ hsubset hdense
  have hc := allocatedOriginalSampleForecast_contained_residue_riemann B U basis hR hσ S
    s root D hp hW hL sample hs step H c hstep hH hδ hsubset hdense
    q hq residue hsize hsmall hε hmesh φ hφ hφone
  exact forecast_real_integral_error_transport he φ hc

theorem allocatedOriginalSampleForecastDensity_contained_residue_complex_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (sample : Sample)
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
    (φ : (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℂ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    ‖(∫ z, (containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).complexMean
        (fun v => φ (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ y ∂realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
        B U basis S s root D hp hW hL hB lower width sample)‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε) := by
  classical
  intro lower width K
  have he := allocatedOriginalSampleForecastSource_progression_density (X := X) B U basis hR hσ S
    s root D hp hW hL hB hroot sample hs step H c hstep hH hδ hsubset hdense
  have hc := allocatedOriginalSampleForecast_contained_residue_complex_riemann B U basis hR hσ S
    s root D hp hW hL sample hs step H c hstep hH hδ hsubset hdense
    q hq residue hsize hsmall hε hmesh φ hφ hφone
  exact forecast_complex_integral_error_transport he φ hc

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedNarrowSpatialCanonicalComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical

variable {X Zsp : Type*} [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ) (W L : ℝ)

omit [Fintype X] in
theorem canonicalZeroSpatialInputMap_apply (hW : 0 ≤ W)
    (u : Option Zsp × X → ℝ) (x : X) :
    canonicalZeroSpatialInputMap s root D W L u ⟨x, Sum.inl ()⟩ =
      u (none, x) + (∑ j, (root j : ℝ) * u (some j, x)) / (1 + W) := by
  have hsum := selectedColumn_sum s (fun j => (root j : ℝ) * u (some j, x))
  simp only [Fintype.sum_empty, zero_add] at hsum
  unfold canonicalZeroSpatialInputMap canonicalSpatialKernelMap
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, normalizedIntegerPivot_entry,
    normalizedIntegerColumns_entry_div, Fintype.sum_sum_type, Fintype.sum_empty,
    add_zero, Fintype.sum_unique, selectedSpatialPivot, rootDifferenceMatrix, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq,
    selectedSpatialFreeColumns, Matrix.of_apply, anisotropicSpatialScale,
    physicalSpatialOutputScale, Sum.elim_inl, Int.cast_one, one_mul,
    div_self (by linarith : (1 + W : ℝ) ≠ 0)]
  congr 1
  rw [← hsum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem canonicalZeroSpatialInputMap_lipschitz (hW : 0 ≤ W)
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W) :
    LipschitzWith 2 (canonicalZeroSpatialInputMap (X := X) s root D W L) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨x, a⟩
  cases a with
  | inr e => exact Empty.elim e
  | inl a =>
    cases a
    rw [Real.dist_eq, canonicalZeroSpatialInputMap_apply s root D W L hW,
      canonicalZeroSpatialInputMap_apply s root D W L hW]
    have hsum : |∑ j, (root j : ℝ) * (u (some j, x) - v (some j, x))| ≤
        W * dist u v := by
      calc
        _ ≤ ∑ j, |(root j : ℝ) * (u (some j, x) - v (some j, x))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |(root j : ℝ)| * dist u v := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (show |u (some j, x) - v (some j, x)| ≤ dist u v from
              (Real.dist_eq _ _).symm ▸ dist_le_pi_dist u v (some j, x))
            (abs_nonneg _)
        _ = (∑ j, |(root j : ℝ)|) * dist u v := (Finset.sum_mul _ _ _).symm
        _ ≤ W * dist u v := mul_le_mul_of_nonneg_right hroot dist_nonneg
    have hden : 0 < 1 + W := by linarith
    have hdiv : |(∑ j, (root j : ℝ) * (u (some j, x) - v (some j, x))) /
        (1 + W)| ≤ dist u v := by
      rw [abs_div, abs_of_pos hden]
      apply (div_le_iff₀ hden).mpr
      exact hsum.trans (by nlinarith [dist_nonneg (x := u) (y := v)])
    have heq : u (none, x) + (∑ j, (root j : ℝ) * u (some j, x)) / (1 + W) -
        (v (none, x) + (∑ j, (root j : ℝ) * v (some j, x)) / (1 + W)) =
        (u (none, x) - v (none, x)) +
          (∑ j, (root j : ℝ) * (u (some j, x) - v (some j, x))) / (1 + W) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      ring
    rw [heq]
    have hcoord : |u (none, x) - v (none, x)| ≤ dist u v :=
      (Real.dist_eq _ _).symm ▸ dist_le_pi_dist u v (none, x)
    exact (abs_add_le _ _).trans (by norm_num; linarith)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {X G T : Type*} [Fintype X] [Fintype G] [DecidableEq G] [Fintype T]
variable (s : Empty ↪ G) (root : G → ℤ) (D : Matrix Empty G ℤ) (W L : ℝ)
variable (e : (Option G × X) ↪ T)

theorem canonicalZeroSpatialInputProjection_law :
    (unitCoefficientSource T).map
      (fun u => canonicalZeroSpatialInputMap s root D W L (u ∘ e)) =
      canonicalZeroSpatialLaw (X := X) s root D W L := by
  change (unitCoefficientSource T).map
    (canonicalZeroSpatialInputMap s root D W L ∘ (fun u => u ∘ e)) = _
  rw [← Measure.map_map (canonicalZeroSpatialInputMap_measurable s root D W L)
    (unitCoefficientProjection_measurable e), unitCoefficientSource_marginal]
  exact canonicalZeroSpatialInputMap_law s root D W L

theorem canonicalZeroSpatialInputProjection_integral_complex
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ) (hφ : Measurable φ) :
    (∫ u, φ (canonicalZeroSpatialInputMap s root D W L (u ∘ e)) ∂unitCoefficientSource T) =
      ∫ y, φ y ∂canonicalZeroSpatialLaw s root D W L := by
  rw [← canonicalZeroSpatialInputProjection_law s root D W L e]
  symm
  exact integral_map_of_stronglyMeasurable
    ((canonicalZeroSpatialInputMap_measurable s root D W L).comp
      (unitCoefficientProjection_measurable e)) hφ.stronglyMeasurable

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

def canonicalZeroSpatialKernelEmbedding (G N X : Type*) :
    Option G × X ↪ Option (G ⊕ N) × X where
  toFun := fun p => (Option.map Sum.inl p.1, p.2)
  inj' := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    cases a <;> cases b <;> simp_all

@[simp] theorem canonicalZeroSpatialKernelEmbedding_apply (G N X : Type*)
    (p : Option G × X) :
    canonicalZeroSpatialKernelEmbedding G N X p = (Option.map Sum.inl p.1, p.2) := rfl

def canonicalZeroSpatialNarrowInput {G N X : Type*} (ξ : ℝ)
    (u : Option (G ⊕ N) × X → ℝ) : Option (G ⊕ N) × X → ℝ :=
  fun a => match a.1 with
    | some (.inr _) => ξ * u a
    | _ => u a

@[simp] theorem canonicalZeroSpatialNarrowInput_none {G N X : Type*} (ξ : ℝ)
    (u : Option (G ⊕ N) × X → ℝ) (x : X) :
    canonicalZeroSpatialNarrowInput ξ u (none, x) = u (none, x) := rfl

@[simp] theorem canonicalZeroSpatialNarrowInput_inl {G N X : Type*} (ξ : ℝ)
    (u : Option (G ⊕ N) × X → ℝ) (g : G) (x : X) :
    canonicalZeroSpatialNarrowInput ξ u (some (.inl g), x) = u (some (.inl g), x) := rfl

@[simp] theorem canonicalZeroSpatialNarrowInput_inr {G N X : Type*} (ξ : ℝ)
    (u : Option (G ⊕ N) × X → ℝ) (n : N) (x : X) :
    canonicalZeroSpatialNarrowInput ξ u (some (.inr n), x) = ξ * u (some (.inr n), x) := rfl

theorem canonicalZeroSpatialNarrowInput_measurable {G N X : Type*} (ξ : ℝ) :
    Measurable (canonicalZeroSpatialNarrowInput (G := G) (N := N) (X := X) ξ) := by
  apply Measurable.of_eval
  rintro ⟨a, x⟩
  rcases a with _ | (g | n)
  · exact measurable_pi_apply (none, x)
  · exact measurable_pi_apply (some (Sum.inl g : G ⊕ N), x)
  · exact measurable_const.mul (measurable_pi_apply (some (Sum.inr n : G ⊕ N), x))

theorem canonicalZeroSpatialNarrowInput_kernel {G N X : Type*} (ξ : ℝ)
    (u : Option (G ⊕ N) × X → ℝ) :
    canonicalZeroSpatialNarrowInput ξ u ∘ canonicalZeroSpatialKernelEmbedding G N X =
      u ∘ canonicalZeroSpatialKernelEmbedding G N X := by
  funext a
  rcases a with ⟨a, x⟩
  cases a <;> rfl

variable {G N X : Type*} [Fintype G] [DecidableEq G]
  [Fintype N] [DecidableEq N] [Fintype X]
variable (s : Empty ↪ G) (sf : Empty ↪ (G ⊕ N))
  (root : G → ℤ) (principal : N → ℤ)
  (D : Matrix Empty G ℤ) (Df : Matrix Empty (G ⊕ N) ℤ) (W L : ℝ)

omit [Fintype X] in
theorem canonicalZeroSpatialPrincipal_difference (hW : 0 ≤ W)
    (u : Option (G ⊕ N) × X → ℝ) (x : X) :
    canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L u ⟨x, .inl ()⟩ -
        canonicalZeroSpatialInputMap s root D W L
          (u ∘ canonicalZeroSpatialKernelEmbedding G N X) ⟨x, .inl ()⟩ =
      (∑ n, (principal n : ℝ) * u (some (.inr n), x)) / (1 + W) := by
  rw [canonicalZeroSpatialInputMap_apply sf _ Df W L hW,
    canonicalZeroSpatialInputMap_apply s root D W L hW]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, canonicalZeroSpatialKernelEmbedding_apply,
    Option.map_none, Option.map_some]
  ring

theorem canonicalZeroSpatialPrincipal_norm_le (hW : 0 ≤ W)
    (u : Option (G ⊕ N) × X → ℝ) (hu : ‖u‖ ≤ 1) :
    ‖canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L u -
        canonicalZeroSpatialInputMap s root D W L
          (u ∘ canonicalZeroSpatialKernelEmbedding G N X)‖ ≤
      (∑ n, |(principal n : ℝ)|) / (1 + W) := by
  have hden : 0 < 1 + W := by linarith
  have hbound : 0 ≤ (∑ n, |(principal n : ℝ)|) / (1 + W) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hden.le
  apply (pi_norm_le_iff_of_nonneg hbound).mpr
  rintro ⟨x, a⟩
  cases a with
  | inr e => exact Empty.elim e
  | inl a =>
    cases a
    rw [Pi.sub_apply, canonicalZeroSpatialPrincipal_difference s sf root principal D Df W L hW,
      Real.norm_eq_abs, abs_div, abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    calc
      _ ≤ ∑ n, |(principal n : ℝ) * u (some (.inr n), x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n, |(principal n : ℝ)| := by
        apply Finset.sum_le_sum
        intro n _
        rw [abs_mul]
        have hn : |u (some (.inr n), x)| ≤ 1 :=
          (Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm u (some (.inr n), x)).trans hu
        exact mul_le_of_le_one_right (abs_nonneg _) hn

theorem canonicalZeroSpatialPrincipal_test_error (hW : 0 ≤ W)
    (u : Option (G ⊕ N) × X → ℝ) (hu : ‖u‖ ≤ 1)
    {A : ℝ≥0} (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    (hφ : LipschitzWith A φ) :
    ‖φ (canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L u) -
        φ (canonicalZeroSpatialInputMap s root D W L
          (u ∘ canonicalZeroSpatialKernelEmbedding G N X))‖ ≤
      (A : ℝ) * ((∑ n, |(principal n : ℝ)|) / (1 + W)) := by
  rw [← dist_eq_norm]
  apply (hφ.dist_le_mul _ _).trans
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    (canonicalZeroSpatialPrincipal_norm_le s sf root principal D Df W L hW u hu) A.coe_nonneg

omit [DecidableEq G] [DecidableEq N] in
theorem canonicalZeroSpatialNarrowInput_lipschitz (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    LipschitzWith 1 (canonicalZeroSpatialNarrowInput (G := G) (N := N) (X := X) ξ) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  rintro ⟨a, x⟩
  rcases a with _ | (g | n)
  · exact dist_le_pi_dist u v (none, x)
  · exact dist_le_pi_dist u v (some (.inl g), x)
  · simp only [canonicalZeroSpatialNarrowInput_inr, Real.dist_eq, ← mul_sub,
      abs_mul, abs_of_nonneg hξ0]
    exact (mul_le_mul_of_nonneg_left (show |u (some (.inr n), x) -
      v (some (.inr n), x)| ≤ dist u v from
        (Real.dist_eq _ _).symm ▸ dist_le_pi_dist u v (some (.inr n), x)) hξ0).trans
      (mul_le_of_le_one_left dist_nonneg hξ1)

omit [Fintype X] in
theorem canonicalZeroSpatialNarrowPrincipal_difference (hW : 0 ≤ W) (ξ : ℝ)
    (u : Option (G ⊕ N) × X → ℝ) :
    canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L
        (canonicalZeroSpatialNarrowInput ξ u) -
      canonicalZeroSpatialInputMap s root D W L
        (u ∘ canonicalZeroSpatialKernelEmbedding G N X) =
    ξ • (canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L u -
      canonicalZeroSpatialInputMap s root D W L
        (u ∘ canonicalZeroSpatialKernelEmbedding G N X)) := by
  ext ⟨x, a⟩
  cases a with
  | inr e => exact Empty.elim e
  | inl a =>
    cases a
    have h := canonicalZeroSpatialPrincipal_difference s sf root principal D Df W L hW
      (canonicalZeroSpatialNarrowInput ξ u) x
    rw [canonicalZeroSpatialNarrowInput_kernel] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h, canonicalZeroSpatialPrincipal_difference s sf root principal D Df W L hW]
    simp only [canonicalZeroSpatialNarrowInput_inr]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring

theorem canonicalZeroSpatialNarrowPrincipal_norm_le (hW : 0 ≤ W) (ξ : ℝ) (hξ0 : 0 ≤ ξ)
    (u : Option (G ⊕ N) × X → ℝ) (hu : ‖u‖ ≤ 1) :
    ‖canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L
        (canonicalZeroSpatialNarrowInput ξ u) -
      canonicalZeroSpatialInputMap s root D W L
        (u ∘ canonicalZeroSpatialKernelEmbedding G N X)‖ ≤
      ξ * ((∑ n, |(principal n : ℝ)|) / (1 + W)) := by
  rw [canonicalZeroSpatialNarrowPrincipal_difference s sf root principal D Df W L hW ξ,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hξ0]
  exact mul_le_mul_of_nonneg_left
    (canonicalZeroSpatialPrincipal_norm_le s sf root principal D Df W L hW u hu) hξ0

theorem canonicalZeroSpatialNarrowPrincipal_test_error (hW : 0 ≤ W) (ξ : ℝ) (hξ0 : 0 ≤ ξ)
    (u : Option (G ⊕ N) × X → ℝ) (hu : ‖u‖ ≤ 1)
    {A : ℝ≥0} (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    (hφ : LipschitzWith A φ) :
    ‖φ (canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L
        (canonicalZeroSpatialNarrowInput ξ u)) -
      φ (canonicalZeroSpatialInputMap s root D W L
        (u ∘ canonicalZeroSpatialKernelEmbedding G N X))‖ ≤
      (A : ℝ) * (ξ * ((∑ n, |(principal n : ℝ)|) / (1 + W))) := by
  rw [← dist_eq_norm]
  apply (hφ.dist_le_mul _ _).trans
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    (canonicalZeroSpatialNarrowPrincipal_norm_le s sf root principal D Df W L hW ξ hξ0 u hu)
    A.coe_nonneg

end Erdos3

end

section

namespace Erdos3

open MeasureTheory BooleanCubeKernel
open scoped BigOperators NNReal Classical

variable {X G : Type*} [Fintype X] [Fintype G] [DecidableEq G]

theorem selectedCanonicalZeroSpatial_complex_quadrature
    (s : Empty ↪ G) (root : G → ℤ) (D : Matrix Empty G ℤ) (W L : ℝ)
    (hW : 0 ≤ W) (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (r : ColumnResiduePattern (Option G) X modulus)
    (V : Option G × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus {r} V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ z, (modulus z.2 : ℝ) / V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option G × X) *
      ((Fintype.card (Option G × X) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    {A : ℝ≥0} (hLip : LipschitzWith A φ) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus {r} V hV hZ z).toReal : ℂ) *
        φ (canonicalZeroSpatialInputMap s root D W L (fun k => (z k : ℝ) / V k))) -
      ∫ y, φ y ∂canonicalZeroSpatialLaw s root D W L‖ ≤
      4 * (4 : ℝ) ^ Fintype.card (Option G × X) *
        (2 * (A : ℝ) + 2 * ((Fintype.card (Option G × X) : ℝ) * probabilityProfileLipschitz)) * δ := by
  rw [canonicalZeroSpatialInputMap_integral_complex s root D W L φ hLip.continuous.measurable]
  have he := selectedResidueSmoothPMF_singleton_complex_quadrature modulus hmodulus r V hV hZ
    hδ hδ1 hmesh hsmall (φ ∘ canonicalZeroSpatialInputMap s root D W L)
    (hLip.comp (canonicalZeroSpatialInputMap_lipschitz s root D W L hW hroot))
    (fun u => hφ _)
  simpa only [Function.comp_apply, NNReal.coe_mul, NNReal.coe_ofNat, mul_comm (A : ℝ) 2] using he

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators

theorem canonicalZeroSpatialInputMap_physicalSite
    {X Zsp : Type*} [Fintype Zsp] [DecidableEq Zsp]
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    {W : ℝ} (hW : 0 ≤ W) (L τ : ℝ) (N : X → ℕ)
    (z : Option Zsp × X → ℤ) (x : X) :
    canonicalZeroSpatialInputMap s root D W L
      (fun k => (z k : ℝ) / trimmedSpatialWidths W τ N k) ⟨x, Sum.inl ()⟩ =
      (integerPhysicalSite root z x : ℝ) / (τ * (N x : ℝ) / 8) := by
  have hb : (1 + W : ℝ) ≠ 0 := by linarith
  have hn : trimmedSpatialWidths (K := Zsp) W τ N (none, x) = τ * (N x : ℝ) / 8 := by
    simp only [trimmedSpatialWidths, centeredSpatialWidths]
    ring
  have hs (j : Zsp) : trimmedSpatialWidths W τ N (some j, x) =
      (τ * (N x : ℝ) / 8) / (1 + W) := by
    simp only [trimmedSpatialWidths, centeredSpatialWidths, one_mul, div_div]
    ring
  rw [canonicalZeroSpatialInputMap_apply s root D W L hW]
  simp only [integerPhysicalSite, Int.cast_add, Int.cast_sum, Int.cast_mul, hn, hs,
    add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [div_div_eq_mul_div]
  by_cases ht : τ * (N x : ℝ) / 8 = 0
  · simp only [ht, div_zero, mul_zero, zero_div]
  · field_simp

theorem canonicalZeroSpatialNarrowInput_normalized
    {G J X : Type*} {ξ : ℝ} (hξ : ξ ≠ 0) (W τ : ℝ) (N : X → ℕ)
    (z : Option (G ⊕ J) × X → ℤ) :
    canonicalZeroSpatialNarrowInput ξ
      (fun k => (z k : ℝ) / narrowTrimmedSpatialWidths W τ ξ N k) =
      fun k => (z k : ℝ) / trimmedSpatialWidths W τ N k := by
  funext k
  rcases k with ⟨_ | (g | j), x⟩
  · rfl
  · rfl
  · simp only [canonicalZeroSpatialNarrowInput, narrowTrimmedSpatialWidths]
    by_cases hw : trimmedSpatialWidths (K := G ⊕ J) W τ N (some (Sum.inr j), x) = 0
    · simp only [hw, mul_zero, div_zero]
    · field_simp

theorem canonicalZeroSpatialNarrowInputMap_physicalSite
    {G J X : Type*} [Fintype G] [Fintype J] [DecidableEq G] [DecidableEq J]
    (s : Empty ↪ (G ⊕ J)) (root : G ⊕ J → ℤ) (D : Matrix Empty (G ⊕ J) ℤ)
    {W ξ : ℝ} (hW : 0 ≤ W) (hξ : ξ ≠ 0) (L τ : ℝ) (N : X → ℕ)
    (z : Option (G ⊕ J) × X → ℤ) (x : X) :
    canonicalZeroSpatialInputMap s root D W L
      (canonicalZeroSpatialNarrowInput ξ
        (fun k => (z k : ℝ) / narrowTrimmedSpatialWidths W τ ξ N k)) ⟨x, Sum.inl ()⟩ =
      (integerPhysicalSite root z x : ℝ) / (τ * (N x : ℝ) / 8) := by
  rw [canonicalZeroSpatialNarrowInput_normalized hξ W τ N z]
  exact canonicalZeroSpatialInputMap_physicalSite s root D hW L τ N z x

end Erdos3

end

section

namespace Erdos3

open MeasureTheory BooleanCubeKernel
open scoped BigOperators NNReal Classical

variable {G N X : Type*} [Fintype G] [DecidableEq G]
  [Fintype N] [DecidableEq N] [Fintype X]
variable (s : Empty ↪ G) (sf : Empty ↪ (G ⊕ N))
  (root : G → ℤ) (principal : N → ℤ)
  (D : Matrix Empty G ℤ) (Df : Matrix Empty (G ⊕ N) ℤ) (W L : ℝ)

omit [DecidableEq G] [DecidableEq N] in
theorem canonicalZeroSpatialPrincipal_mass_ratio_le_one (hW : 0 ≤ W)
    (hbudget : (∑ k : G ⊕ N, |((Sum.elim root principal k : ℤ) : ℝ)|) ≤ W) :
    (∑ n, |(principal n : ℝ)|) / (1 + W) ≤ 1 := by
  have hroot0 : 0 ≤ ∑ g, |(root g : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hbudget
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + W)).mpr
  linarith

theorem canonicalZeroSpatialNarrow_integral_error
    (hW : 0 ≤ W) (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {A : ℝ≥0} (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    (hLip : LipschitzWith A φ) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    ‖(∫ u, (smoothProductProfile (Option (G ⊕ N) × X) u : ℂ) *
        φ (canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L
          (canonicalZeroSpatialNarrowInput ξ u))) -
      ∫ y, φ y ∂canonicalZeroSpatialLaw s root D W L‖ ≤
      (A : ℝ) * (ξ * ((∑ n, |(principal n : ℝ)|) / (1 + W))) := by
  let μ := unitCoefficientSource (Option (G ⊕ N) × X)
  let f := fun u : Option (G ⊕ N) × X → ℝ =>
    φ (canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L
      (canonicalZeroSpatialNarrowInput ξ u))
  let g := fun u : Option (G ⊕ N) × X → ℝ =>
    φ (canonicalZeroSpatialInputMap s root D W L
      (u ∘ canonicalZeroSpatialKernelEmbedding G N X))
  have hfmeas : Measurable f := hLip.continuous.measurable.comp
    ((canonicalZeroSpatialInputMap_measurable sf (Sum.elim root principal) Df W L).comp
      (canonicalZeroSpatialNarrowInput_lipschitz ξ hξ0 hξ1).continuous.measurable)
  have hgmeas : Measurable g := hLip.continuous.measurable.comp
    ((canonicalZeroSpatialInputMap_measurable s root D W L).comp
      (unitCoefficientProjection_measurable (canonicalZeroSpatialKernelEmbedding G N X)))
  have hf : Integrable f μ := ⟨hfmeas.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun u => hφ _))⟩
  have hg : Integrable g μ := ⟨hgmeas.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun u => hφ _))⟩
  have hfint : (∫ u, f u ∂μ) = ∫ u,
      (smoothProductProfile (Option (G ⊕ N) × X) u : ℂ) * f u :=
    realDensityMeasure_integral_complex volume _
      (smoothProductProfile_contDiff _).continuous.measurable
      (fun u => (smoothProductProfile_range _ u).1) f
  have hgint : (∫ u, g u ∂μ) = ∫ y, φ y ∂canonicalZeroSpatialLaw s root D W L :=
    canonicalZeroSpatialInputProjection_integral_complex s root D W L
      (canonicalZeroSpatialKernelEmbedding G N X) φ hLip.continuous.measurable
  change ‖(∫ u, (smoothProductProfile (Option (G ⊕ N) × X) u : ℂ) * f u) - _‖ ≤ _
  rw [← hfint, ← hgint, ← integral_sub hf hg]
  have he : ∀ᵐ u ∂μ, ‖f u - g u‖ ≤
      (A : ℝ) * (ξ * ((∑ n, |(principal n : ℝ)|) / (1 + W))) := by
    filter_upwards [unitCoefficientSource_norm_le (Option (G ⊕ N) × X)] with u hu
    exact canonicalZeroSpatialNarrowPrincipal_test_error s sf root principal D Df W L
      hW ξ hξ0 u hu φ hLip
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const he

theorem selectedCanonicalZeroSpatial_narrow_principal_comparison
    (hW : 0 ≤ W)
    (hbudget : (∑ k : G ⊕ N, |((Sum.elim root principal k : ℤ) : ℝ)|) ≤ W)
    (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (r : ColumnResiduePattern (Option (G ⊕ N)) X modulus)
    (V : Option (G ⊕ N) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus {r} V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ z, (modulus z.2 : ℝ) / V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option (G ⊕ N) × X) *
      ((Fintype.card (Option (G ⊕ N) × X) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    {A : ℝ≥0} (hLip : LipschitzWith A φ) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus {r} V hV hZ z).toReal : ℂ) *
        φ (canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L
          (canonicalZeroSpatialNarrowInput ξ (fun k => (z k : ℝ) / V k)))) -
      ∫ y, φ y ∂canonicalZeroSpatialLaw s root D W L‖ ≤
      4 * (4 : ℝ) ^ Fintype.card (Option (G ⊕ N) × X) *
        (2 * (A : ℝ) + 2 * ((Fintype.card (Option (G ⊕ N) × X) : ℝ) * probabilityProfileLipschitz)) * δ +
      (A : ℝ) * ξ := by
  let F := fun u : Option (G ⊕ N) × X → ℝ =>
    canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L
      (canonicalZeroSpatialNarrowInput ξ u)
  have hF : LipschitzWith 2 F := by
    simpa only [F, Function.comp_def, mul_one] using
      (canonicalZeroSpatialInputMap_lipschitz sf (Sum.elim root principal) Df W L hW hbudget).comp
        (canonicalZeroSpatialNarrowInput_lipschitz ξ hξ0 hξ1)
  have hquad := selectedResidueSmoothPMF_singleton_complex_quadrature modulus hmodulus r V hV hZ
    hδ hδ1 hmesh hsmall (φ ∘ F) (hLip.comp hF) (fun u => hφ _)
  simp only [Function.comp_apply, NNReal.coe_mul, NNReal.coe_ofNat, mul_comm (A : ℝ) 2] at hquad
  have hpert := canonicalZeroSpatialNarrow_integral_error s sf root principal D Df W L
    hW ξ hξ0 hξ1 φ hLip hφ
  have hratio := canonicalZeroSpatialPrincipal_mass_ratio_le_one root principal W hW hbudget
  have he : (A : ℝ) * (ξ * ((∑ n, |(principal n : ℝ)|) / (1 + W))) ≤ (A : ℝ) * ξ := by
    calc
      _ ≤ (A : ℝ) * (ξ * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hratio hξ0) A.coe_nonneg
      _ = _ := by rw [mul_one]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hquad (hpert.trans he))

theorem selectedNarrowPhysicalSpatial_canonical_comparison
    (hW : 0 ≤ W)
    (hbudget : (∑ k : G ⊕ N, |((Sum.elim root principal k : ℤ) : ℝ)|) ≤ W)
    (τ ξ : ℝ) (hτ : 0 < τ) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (box : X → ℕ) (hbox : ∀ x, 0 < box x)
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (r : ColumnResiduePattern (Option (G ⊕ N)) X modulus)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus {r} (narrowTrimmedSpatialWidths W τ ξ box) z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ z : Option (G ⊕ N) × X,
      (modulus z.2 : ℝ) / narrowTrimmedSpatialWidths W τ ξ box z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option (G ⊕ N) × X) *
      ((Fintype.card (Option (G ⊕ N) × X) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    {A : ℝ≥0} (hLip : LipschitzWith A φ) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus {r} (narrowTrimmedSpatialWidths W τ ξ box)
        (narrowTrimmedSpatialWidths_pos hW hτ hξ box hbox) hZ z).toReal : ℂ) *
        φ (fun o : Σ _ : X, Unit ⊕ Empty =>
          (integerPhysicalSite (Sum.elim root principal) z o.1 : ℝ) / (τ * (box o.1 : ℝ) / 8))) -
      ∫ y, φ y ∂canonicalZeroSpatialLaw s root D W L‖ ≤
      4 * (4 : ℝ) ^ Fintype.card (Option (G ⊕ N) × X) *
        (2 * (A : ℝ) + 2 * ((Fintype.card (Option (G ⊕ N) × X) : ℝ) * probabilityProfileLipschitz)) * δ +
      (A : ℝ) * ξ := by
  let sf : Empty ↪ (G ⊕ N) := ⟨Empty.elim, fun e => Empty.elim e⟩
  let Df : Matrix Empty (G ⊕ N) ℤ := fun e => Empty.elim e
  have he (z : Option (G ⊕ N) × X → ℤ) :
      canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L
        (canonicalZeroSpatialNarrowInput ξ
          (fun k => (z k : ℝ) / narrowTrimmedSpatialWidths W τ ξ box k)) =
      fun o : Σ _ : X, Unit ⊕ Empty =>
        (integerPhysicalSite (Sum.elim root principal) z o.1 : ℝ) / (τ * (box o.1 : ℝ) / 8) := by
    funext o
    rcases o with ⟨x, a⟩
    cases a with
    | inr e => exact Empty.elim e
    | inl a =>
      cases a
      exact canonicalZeroSpatialNarrowInputMap_physicalSite sf (Sum.elim root principal) Df
        hW hξ.ne' L τ box z x
  have h := selectedCanonicalZeroSpatial_narrow_principal_comparison s sf root principal D Df W L
    hW hbudget ξ hξ.le hξ1 modulus hmodulus r (narrowTrimmedSpatialWidths W τ ξ box)
    (narrowTrimmedSpatialWidths_pos hW hτ hξ box hbox) hZ hδ hδ1 hmesh hsmall φ hLip hφ
  simpa only [he] using h

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "principal" => PrincipalTupleIndex B (layerSamplerDegree I n)
local notation "vars" => LayerSamplerVariables G I n B
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

variable (s : Empty ↪ G) (x : G → IntegerScalarCubeBox Empty S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S))
variable (τ ξ : ℝ) (box : X → ℕ)

local notation "widths" => narrowTrimmedSpatialWidths (G := G) (J := principal) budget τ ξ box
local notation "root" => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y

theorem allocatedNarrowPhysicalSpatial_canonical_comparison
    (hτ : 0 < τ) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hbox : ∀ t, 0 < box t)
    (modulus : X → ℕ) (hmodulus : ∀ t, 0 < modulus t)
    (r : ColumnResiduePattern (Option vars) X modulus)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus {r} widths z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ z : Option vars × X, (modulus z.2 : ℝ) / widths z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option vars × X) *
      ((Fintype.card (Option vars × X) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    {A : ℝ≥0} (hLip : LipschitzWith A φ) (hφ : ∀ z, ‖φ z‖ ≤ 1) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus {r} widths
        (narrowTrimmedSpatialWidths_pos (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0))
          hτ hξ box hbox) hZ z).toReal : ℂ) *
        φ (fun o : Σ _ : X, Unit ⊕ Empty =>
          (integerPhysicalSite root z o.1 : ℝ) / (τ * (box o.1 : ℝ) / 8))) -
      ∫ z, φ z ∂canonicalZeroSpatialLaw s (fun g => (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) budget (S.value : ℝ)‖ ≤
      4 * (4 : ℝ) ^ Fintype.card (Option vars × X) *
        (2 * (A : ℝ) + 2 * ((Fintype.card (Option vars × X) : ℝ) * probabilityProfileLipschitz)) * δ +
      (A : ℝ) * ξ := by
  classical
  have hr : root = Sum.elim (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ)) := by
    funext k
    simp only [allocatedPhysicalCubeRoot, zero_add]
  have hbudget : (∑ k : vars,
      |((Sum.elim (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ)) k : ℤ) : ℝ)|) ≤ budget := by
    simpa only [hr] using allocatedPhysicalCube_root_sum B U basis S (fun _ => 0) x y
  have he := selectedNarrowPhysicalSpatial_canonical_comparison s
    (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ))
    (scalarCubeDifferenceMatrix x) budget (S.value : ℝ)
    (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)) hbudget
    τ ξ hτ hξ hξ1 box hbox modulus hmodulus r hZ hδ hδ1 hmesh hsmall φ hLip hφ
  simpa only [hr] using he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedPeriodicGridQuadrature
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators NNReal
variable {J : Type*} [Fintype J]

noncomputable def translatedGridMass (g : (J → ℝ) → ℝ) (center T : J → ℝ) : ℝ :=
  (∑' k : J → ℤ, g (fun j => ((k j : ℝ) - center j) / T j)) / (∏ j, T j)

theorem translatedGridMass_nonneg (g : (J → ℝ) → ℝ) (center T : J → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hT : ∀ j, 0 < T j) :
    0 ≤ translatedGridMass g center T :=
  div_nonneg (tsum_nonneg (fun _ => hg _)) (Finset.prod_nonneg (fun j _ => (hT j).le))

theorem translatedGridMass_error (g : (J → ℝ) → ℝ) {L : ℝ≥0}
    (hLip : LipschitzWith L g) (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, 1 / T j ≤ δ) (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    |translatedGridMass g center T - ∫ x, g x| ≤
      (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ :=
  rectangularLattice_quadrature g hLip center T hT hR hδ hδ1 hmesh hsupport

theorem translatedGridMass_le (g : (J → ℝ) → ℝ) {L : ℝ≥0}
    (hLip : LipschitzWith L g) (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, 1 / T j ≤ δ) (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    translatedGridMass g center T ≤ (∫ x, g x) +
      (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ := by
  have h := (le_abs_self _).trans (translatedGridMass_error g hLip center T hT
    hR hδ hδ1 hmesh hsupport)
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem rationalInactiveForecast_zero_off_image {I A Z J : Type*}
    [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    (gridVolume : ℝ) (z : Z) (hz : z ∉ Finset.univ.image gridPoint) (b : J → ZMod N) :
    rationalInactiveForecast inactive active gridPoint Y N gridVolume z b = 0 := by
  rw [rationalInactiveForecast,
    inactive.fiberMean_eq_zero_of_not_mem_image gridPoint _ z hz, mul_zero]

theorem rationalInactiveForecast_divisor_test_summable {I A Z J : Type*}
    [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ)
    {q N : ℕ} [NeZero N] [NeZero q] (hq : q ∣ N)
    (gridVolume : ℝ) (test : Z → (J → ZMod q) → ℂ) :
    Summable (fun z => 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b / gridVolume : ℝ) : ℂ) *
        test z (fun j => ZMod.castHom hq (ZMod q) (b j))) := by
  apply (hasSum_sum_of_ne_finset_zero (s := Finset.univ.image gridPoint) ?_).summable
  intro z hz
  simp only [rationalInactiveForecast_zero_off_image inactive active gridPoint Y N gridVolume z hz,
    zero_div, Complex.ofReal_zero, zero_mul, Finset.expect_const_zero]

theorem rationalInactiveForecast_divisor_tsum_test {I A Z J : Type*}
    [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ)
    {q N : ℕ} [NeZero N] [NeZero q] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (test : Z → (J → ZMod q) → ℂ) :
    (∑' z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b / gridVolume : ℝ) : ℂ) *
        test z (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      inactive.complexMean (fun i => (active i).complexMean
        (fun a => test (gridPoint i) (fun j => (Y i a j : ZMod q)))) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image gridPoint) (fun z hz => by
    simp only [rationalInactiveForecast_zero_off_image inactive active gridPoint Y N gridVolume z hz,
      zero_div, Complex.ofReal_zero, zero_mul, Finset.expect_const_zero])]
  simp only [rationalInactiveForecast, mul_div_cancel_left₀ _ hV]
  rw [← Finset.expect_sum_comm]
  have hswap (b : J → ZMod N) :
      (∑ z ∈ Finset.univ.image gridPoint,
        (inactive.fiberMean gridPoint z (fun i => rationalOutputDensity (active i) (Y i) N b) : ℂ) *
          test z (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      inactive.complexMean (fun i => (rationalOutputDensity (active i) (Y i) N b : ℂ) *
        test (gridPoint i) (fun j => ZMod.castHom hq (ZMod q) (b j))) :=
    (inactive.complexMean_fiber_factor_sum_image gridPoint _ _).symm
  simp_rw [hswap]
  unfold FiniteProbabilityWeights.complexMean
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect]
  apply Finset.sum_congr rfl
  intro i _
  rw [rationalOutputDensity_divisor_test (active i) (Y i) hq]
  rfl

theorem rationalInactivePolynomialForecast_tsum_marginal
    {Ω A I J Z : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (inactiveCoord : Ω → I → ℤ)
    {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (test : Z → (J → ZMod q) → ℂ) :
    (∑' z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive
        (fun _ => FiniteProbabilityWeights.uniform (A → ZMod N)) gridPoint
        (fun i => integerLongPolynomialOutput poly (inactiveCoord i) N)
        N gridVolume z b / gridVolume : ℝ) : ℂ) *
          test z (fun j => ZMod.castHom hq (ZMod q) (b j))) =
      inactive.complexMean (fun i => 𝔼 t : A → ZMod q,
        test (gridPoint i) (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
          (Sum.elim t (fun a => (inactiveCoord i a : ZMod q))) (poly j))) := by
  rw [rationalInactiveForecast_divisor_tsum_test _ _ _ _ hq hV]
  congr 1
  funext i
  rw [FiniteProbabilityWeights.uniform_complexMean]
  simp_rw [integerLongPolynomialOutput_reduce poly (inactiveCoord i) hq]
  exact uniform_residue_reduction_complexMean (A := A) (q := q) (N := N) hq
    (fun t => test (gridPoint i) (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (Sum.elim t (fun a => (inactiveCoord i a : ZMod q))) (poly j)))

theorem rationalInactiveForecast_divisor_tsum_test_norm_le {I A Z J : Type*}
    [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ)
    {q N : ℕ} [NeZero N] [NeZero q] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (test : Z → (J → ZMod q) → ℂ)
    (htest : ∀ z b, ‖test z b‖ ≤ 1) :
    ‖∑' z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b / gridVolume : ℝ) : ℂ) *
        test z (fun j => ZMod.castHom hq (ZMod q) (b j))‖ ≤ 1 := by
  rw [rationalInactiveForecast_divisor_tsum_test inactive active gridPoint Y hq hV test]
  apply (inactive.norm_complexMean_le_mean_norm _).trans
  apply (inactive.mean_mono ?_).trans_eq (inactive.mean_const 1)
  intro i
  exact ((active i).norm_complexMean_le_mean_norm _).trans
    (((active i).mean_mono (fun a => htest _ _)).trans_eq ((active i).mean_const 1))

theorem rationalInactiveForecast_complexTsumMass_one {I A Z J : Type*}
    [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → J → ℤ) (N : ℕ) [NeZero N]
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) :
    (∑' z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b / gridVolume : ℝ) : ℂ)) = 1 := by
  simpa only [mul_one, FiniteProbabilityWeights.complexMean_const] using
    rationalInactiveForecast_divisor_tsum_test inactive active gridPoint Y (dvd_refl N) hV (fun _ _ => 1)

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped NNReal BigOperators Classical

variable {J : Type*} [Fintype J]

theorem periodicIntegerGrid_summable (q : ℕ) [NeZero q]
    (f : (J → ZMod q) → (J → ℝ) → ℂ)
    (T : J → ℝ) (hT : ∀ j, 0 < T j) {R : ℝ}
    (hsupport : ∀ r x, R < ‖x‖ → f r x = 0) :
    Summable (fun k : J → ℤ => f (fun j => (k j : ZMod q)) (fun j => (k j : ℝ) / T j)) := by
  apply (hasSum_sum_of_ne_finset_zero (s := rectangularWeightIndices 0 T R) ?_).summable
  intro k hk
  have h := rectangularWeight_zero_off_indices
    (fun x => ‖f (fun j => (k j : ZMod q)) x‖) 0 T hT
    (fun x hx => by rw [hsupport _ x hx, norm_zero]) k hk
  change ‖f (fun j => (k j : ZMod q)) (fun j => ((k j : ℝ) - 0) / T j)‖ = 0 at h
  simpa only [sub_zero] using norm_eq_zero.mp h

theorem periodicIntegerGrid_complex_quadrature (q : ℕ) [NeZero q]
    (f : (J → ZMod q) → (J → ℝ) → ℂ) {L : ℝ≥0}
    (hLip : ∀ r, LipschitzWith L (f r)) (T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, (q : ℝ) / T j ≤ δ)
    (hsupport : ∀ r x, R < ‖x‖ → f r x = 0) :
    ‖(∑' k : J → ℤ, f (fun j => (k j : ZMod q)) (fun j => (k j : ℝ) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) - 𝔼 r : J → ZMod q, ∫ x, f r x‖ ≤
      2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ := by
  let disc := fun r : J → ZMod q =>
    (((q : ℝ) ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
      ∑' k : J → ℤ, f r (fun j => ((r j).val + (q : ℝ) * k j) / T j)
  let cont := fun r : J → ZMod q => ∫ x, f r x
  have havg := (FiniteProbabilityWeights.uniform (J → ZMod q)).norm_complexMean_sub_le
    disc cont (fun _ => 2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)
    (fun r _ => scaledRectangular_complex_quadrature _ (hLip r) _ T
      (Nat.cast_pos.mpr (NeZero.pos q)) hT hR hδ hδ1 hmesh (hsupport r))
  rw [FiniteProbabilityWeights.uniform_complexMean,
    FiniteProbabilityWeights.uniform_complexMean, FiniteProbabilityWeights.mean_const] at havg
  have hsum := tsum_integerResidueLatticePoint q
    (fun k : J → ℤ => f (fun j => (k j : ZMod q)) (fun j => (k j : ℝ) / T j))
    (periodicIntegerGrid_summable q f T hT hsupport)
  have hcast (r : J → ZMod q) (k : J → ℤ) :
      (fun j => (integerResidueLatticePoint q r k j : ZMod q)) = r := by
    funext j
    exact integerResidueLatticePoint_cast q r k j
  simp_rw [hcast] at hsum
  simp only [integerResidueLatticePoint, Int.cast_add, Int.cast_natCast, Int.cast_mul] at hsum
  have he : (𝔼 r : J → ZMod q, disc r) =
      (∑' k : J → ℤ, f (fun j => (k j : ZMod q)) (fun j => (k j : ℝ) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) := by
    rw [hsum]
    simp only [Finset.expect_eq_sum_div_card, disc, ← Finset.mul_sum,
      Finset.card_univ, Fintype.card_fun, ZMod.card]
    push_cast
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    field_simp
  rw [he] at havg
  exact havg

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal

theorem rationalInactiveForecast_complex_grid_quadrature
    {I A Z O J : Type*} [Fintype I] [Fintype A] [Fintype O] [DecidableEq O] [Fintype J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → O → ℤ)
    {q N : ℕ} [NeZero q] [NeZero N] (hqN : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (f : Z → (O → ZMod q) → (J → ℝ) → ℂ) {L : ℝ≥0}
    (hLip : ∀ z r, LipschitzWith L (f z r))
    (c : Z → (O → ZMod q) → J → ℝ) (T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, (q : ℝ) / T j ≤ δ)
    (hsupport : ∀ z r y, R < ‖y‖ → f z r y = 0) :
    ‖(∑' z, 𝔼 b : O → ZMod N,
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b / gridVolume : ℝ) : ℂ) *
          (((q : ℝ) ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
          ∑' k : J → ℤ, f z (fun j => ZMod.castHom hqN (ZMod q) (b j))
            (fun j => (c z (fun o => ZMod.castHom hqN (ZMod q) (b o)) j + q * k j) / T j)) -
      (∑' z, 𝔼 b : O → ZMod N,
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b / gridVolume : ℝ) : ℂ) *
          ∫ y, f z (fun j => ZMod.castHom hqN (ZMod q) (b j)) y)‖ ≤
      2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ := by
  let disc := fun z r => (((q : ℝ) ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
    ∑' k : J → ℤ, f z r (fun j => (c z r j + q * k j) / T j)
  let cont := fun z r => ∫ y, f z r y
  have hd := rationalInactiveForecast_divisor_tsum_test inactive active gridPoint Y hqN hV disc
  have hc := rationalInactiveForecast_divisor_tsum_test inactive active gridPoint Y hqN hV cont
  have he : (∑' z, 𝔼 b : O → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b / gridVolume : ℝ) : ℂ) *
        (((q : ℝ) ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
        ∑' k : J → ℤ, f z (fun j => ZMod.castHom hqN (ZMod q) (b j))
          (fun j => (c z (fun o => ZMod.castHom hqN (ZMod q) (b o)) j + q * k j) / T j)) =
      inactive.complexMean (fun i => (active i).complexMean
        (fun a => disc (gridPoint i) (fun j => (Y i a j : ZMod q)))) := by
    simpa only [disc, mul_assoc] using hd
  rw [he, hc]
  apply (inactive.norm_complexMean_sub_le _ _
    (fun _ => 2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ) ?_).trans_eq
      (inactive.mean_const _)
  intro i _
  apply ((active i).norm_complexMean_sub_le _ _
    (fun _ => 2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ) ?_).trans_eq
      ((active i).mean_const _)
  intro a _
  exact scaledRectangular_complex_quadrature _ (hLip _ _) _ T
    (Nat.cast_pos.mpr (NeZero.pos q)) hT hR hδ hδ1 hmesh (hsupport _ _)

theorem retainedCharacter_complex_grid_quadrature
    {C J : Type*} [Fintype C] [Fintype J]
    (coeff : C → ℂ) (q : C → ℝ) (hq : ∀ a, 0 < q a)
    (f : C → (J → ℝ) → ℂ) (L : C → ℝ≥0) (hLip : ∀ a, LipschitzWith (L a) (f a))
    (c : C → J → ℝ) (T : J → ℝ) (hT : ∀ j, 0 < T j)
    (R δ : C → ℝ) (hR : ∀ a, 0 ≤ R a) (hδ : ∀ a, 0 ≤ δ a)
    (hδ1 : ∀ a, δ a ≤ 1) (hmesh : ∀ a j, q a / T j ≤ δ a)
    (hsupport : ∀ a y, R a < ‖y‖ → f a y = 0) :
    ‖(∑ a, coeff a * (((q a) ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
        ∑' k : J → ℤ, f a (fun j => (c a j + q a * k j) / T j)) -
      ∑ a, coeff a * ∫ y, f a y‖ ≤
      ∑ a, ‖coeff a‖ * (2 * (2 * R a + 2) ^ Fintype.card J * (L a : ℝ) * δ a) := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [mul_assoc, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (scaledRectangular_complex_quadrature _ (hLip a) (c a) T (hq a) hT
      (hR a) (hδ a) (hδ1 a) (hmesh a) (hsupport a)) (norm_nonneg _)

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped NNReal BigOperators Classical

variable {J : Type*} [Fintype J]

theorem periodicTranslatedIntegerGrid_summable (q : ℕ) [NeZero q]
    (f : (J → ZMod q) → (J → ℝ) → ℂ)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j) {R : ℝ}
    (hsupport : ∀ r x, R < ‖x‖ → f r x = 0) :
    Summable (fun k : J → ℤ => f (fun j => (k j : ZMod q)) (fun j => ((k j : ℝ) - center j) / T j)) := by
  apply (hasSum_sum_of_ne_finset_zero (s := rectangularWeightIndices center T R) ?_).summable
  intro k hk
  have h := rectangularWeight_zero_off_indices
    (fun x => ‖f (fun j => (k j : ZMod q)) x‖) center T hT
    (fun x hx => by rw [hsupport _ x hx, norm_zero]) k hk
  change ‖f (fun j => (k j : ZMod q)) (fun j => ((k j : ℝ) - center j) / T j)‖ = 0 at h
  exact norm_eq_zero.mp h

theorem periodicTranslatedIntegerGrid_complex_quadrature (q : ℕ) [NeZero q]
    (f : (J → ZMod q) → (J → ℝ) → ℂ) {L : ℝ≥0}
    (hLip : ∀ r, LipschitzWith L (f r)) (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, (q : ℝ) / T j ≤ δ)
    (hsupport : ∀ r x, R < ‖x‖ → f r x = 0) :
    ‖(∑' k : J → ℤ, f (fun j => (k j : ZMod q)) (fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) - 𝔼 r : J → ZMod q, ∫ x, f r x‖ ≤
      2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ := by
  let disc := fun r : J → ZMod q =>
    (((q : ℝ) ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
      ∑' k : J → ℤ, f r (fun j => ((r j).val - center j + (q : ℝ) * k j) / T j)
  let cont := fun r : J → ZMod q => ∫ x, f r x
  have havg := (FiniteProbabilityWeights.uniform (J → ZMod q)).norm_complexMean_sub_le
    disc cont (fun _ => 2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)
    (fun r _ => scaledRectangular_complex_quadrature _ (hLip r) _ T
      (Nat.cast_pos.mpr (NeZero.pos q)) hT hR hδ hδ1 hmesh (hsupport r))
  rw [FiniteProbabilityWeights.uniform_complexMean,
    FiniteProbabilityWeights.uniform_complexMean, FiniteProbabilityWeights.mean_const] at havg
  have hsum := tsum_integerResidueLatticePoint q
    (fun k : J → ℤ => f (fun j => (k j : ZMod q)) (fun j => ((k j : ℝ) - center j) / T j))
    (periodicTranslatedIntegerGrid_summable q f center T hT hsupport)
  have hcast (r : J → ZMod q) (k : J → ℤ) :
      (fun j => (integerResidueLatticePoint q r k j : ZMod q)) = r := by
    funext j
    exact integerResidueLatticePoint_cast q r k j
  simp_rw [hcast] at hsum
  simp only [integerResidueLatticePoint, Int.cast_add, Int.cast_natCast, Int.cast_mul, add_sub_right_comm] at hsum
  have he : (𝔼 r : J → ZMod q, disc r) =
      (∑' k : J → ℤ, f (fun j => (k j : ZMod q)) (fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) := by
    rw [hsum]
    simp only [Finset.expect_eq_sum_div_card, disc, ← Finset.mul_sum,
      Finset.card_univ, Fintype.card_fun, ZMod.card]
    push_cast
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    field_simp
  rw [he] at havg
  exact havg

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped NNReal BigOperators Classical

private theorem constantPhase_density_test_lipschitz {X : Type*} [PseudoMetricSpace X]
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1)
    (g : X → ℝ) (φ : X → ℂ) (C L K : ℝ≥0)
    (hg : LipschitzWith L g) (hφ : LipschitzWith K φ)
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    LipschitzWith (L + C * K) (fun x => phase * (g x : ℂ) * φ x) := by
  have h := density_complex_test_lipschitz g φ C L K hg hφ hcap hbound
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (phase * (g x : ℂ) * φ x) (phase * (g y : ℂ) * φ y) =
        ‖phase‖ * dist ((g x : ℂ) * φ x) ((g y : ℂ) * φ y) := by
      simp only [dist_eq_norm, mul_assoc, ← mul_sub, norm_mul]
    _ ≤ 1 * dist ((g x : ℂ) * φ x) ((g y : ℂ) * φ y) :=
      mul_le_mul_of_nonneg_right hphase (dist_nonneg)
    _ ≤ _ := by simpa only [one_mul] using h.dist_le_mul x y

variable {Aux J : Type*} [Fintype Aux] [Fintype J]

theorem retainedRationalCharacter_grid_quadrature
    {N : ℕ} [NeZero N] (qW : ℕ) [NeZero qW] (hW : qW ∣ N)
    (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ) (aux : Aux → ZMod N)
    (g : (J → ℝ) → ℝ) (φ : (J → ZMod qW) → (J → ℝ) → ℂ)
    (C L K : ℝ≥0) (hg : LipschitzWith L g)
    (hφ : ∀ b, LipschitzWith K (φ b))
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ b x, ‖φ b x‖ ≤ 1)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, (rationalCharacterIndividualModulus qW χ : ℝ) / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    ‖(∑' k : J → ℤ, star (χ (Sum.elim aux (fun j => (k j : ZMod N)))) *
        (g (fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        φ (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) -
      𝔼 b : J → ZMod N, star (χ (Sum.elim aux b)) *
        ∫ x, (g x : ℂ) * φ (zmodPiReduction hW b) x‖ ≤
      2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ := by
  let q := rationalCharacterIndividualModulus qW χ
  let ψ := rationalCharacterIndividualReduction qW χ hW
  let auxq : Aux → ZMod q := zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ hW) aux
  let f : (J → ZMod q) → (J → ℝ) → ℂ := fun b x =>
    star (ψ (Sum.elim auxq b)) * (g x : ℂ) *
      φ (zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ) b) x
  have hLip : ∀ b, LipschitzWith (L + C * K) (f b) := by
    intro b
    exact constantPhase_density_test_lipschitz _
      (by simp only [norm_star, AddChar.norm_apply, le_refl])
      g _ C L K hg (hφ _) hcap (hbound _)
  have hsupp : ∀ b x, R < ‖x‖ → f b x = 0 := by
    intro b x hx
    simp only [f, hsupport x hx, Complex.ofReal_zero, mul_zero, zero_mul]
  have h := periodicTranslatedIntegerGrid_complex_quadrature q f hLip center T hT
    hR hδ hδ1 hmesh hsupp
  have heval (k : J → ℤ) :
      f (fun j => (k j : ZMod q)) (fun j => ((k j : ℝ) - center j) / T j) =
        star (χ (Sum.elim aux (fun j => (k j : ZMod N)))) *
        (g (fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        φ (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j) := by
    have hp := rationalCharacterIndividualReduction_apply qW χ hW
      (Sum.elim aux (fun j => (k j : ZMod N)))
    have he : zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ hW)
        (Sum.elim aux (fun j => (k j : ZMod N))) =
        Sum.elim auxq (fun j => (k j : ZMod q)) := by
      funext j
      cases j <;> simp only [zmodPiReduction_apply, Sum.elim_inl, Sum.elim_inr,
        map_intCast, auxq]
    rw [he] at hp
    have htest : zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ)
        (fun j => (k j : ZMod q)) = (fun j => (k j : ZMod qW)) := by
      funext j
      exact map_intCast (ZMod.castHom (rationalCharacterIndividualModulus_test_dvd qW χ) (ZMod qW)) (k j)
    simp only [f, ψ, hp, htest]
  have havg : (𝔼 b : J → ZMod q, ∫ x, f b x) =
      𝔼 b : J → ZMod N, star (χ (Sum.elim aux b)) *
        ∫ x, (g x : ℂ) * φ (zmodPiReduction hW b) x := by
    simp only [f, mul_assoc, integral_const_mul]
    exact (rationalCharacterIndividualReduction_partial_star_uniform qW hW χ aux
      (fun b => ∫ x, (g x : ℂ) * φ b x)).symm
  simpa only [heval, havg, NNReal.coe_add, NNReal.coe_mul] using h

theorem retainedRationalOutput_grid_quadrature
    {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
    (Y : Ω → (Aux ⊕ J) → ℤ)
    {N : ℕ} [NeZero N] (qW : ℕ) [NeZero qW] (hW : qW ∣ N)
    (aux : Aux → ZMod N) (cutoff : ℕ)
    (g : (J → ℝ) → ℝ) (φ : (J → ZMod qW) → (J → ℝ) → ℂ)
    (C L K : ℝ≥0) (hg : LipschitzWith L g)
    (hφ : ∀ b, LipschitzWith K (φ b))
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ b x, ‖φ b x‖ ≤ 1)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((qW * cutoff : ℕ) : ℝ) / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    let S := Finset.univ.filter
      (fun χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ => orderOf χ ≤ cutoff)
    let coeff := fun χ => finiteImageCharacteristic p (fun ω o => (Y ω o : ZMod N)) χ
    ‖(∑' k : J → ℤ,
        (g (fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        (∑ χ ∈ S, coeff χ * star (χ (Sum.elim aux (fun j => (k j : ZMod N))))) *
        φ (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) -
      𝔼 b : J → ZMod N,
        (∑ χ ∈ S, coeff χ * star (χ (Sum.elim aux b))) *
        ∫ x, (g x : ℂ) * φ (zmodPiReduction hW b) x‖ ≤
      (cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) := by
  let S := Finset.univ.filter
    (fun χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ => orderOf χ ≤ cutoff)
  let coeff := fun χ => finiteImageCharacteristic p (fun ω o => (Y ω o : ZMod N)) χ
  let grid : (J → ℤ) → J → ℝ := fun k j => ((k j : ℝ) - center j) / T j
  let phase := fun (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ) (k : J → ℤ) =>
    star (χ (Sum.elim aux (fun j => (k j : ZMod N))))
  let test := fun k : J → ℤ => φ (fun j => (k j : ZMod qW)) (grid k)
  let refPhase := fun (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ) (b : J → ZMod N) =>
    star (χ (Sum.elim aux b))
  let refTest := fun b : J → ZMod N => ∫ x, (g x : ℂ) * φ (zmodPiReduction hW b) x
  let err : ℝ := 2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ
  have hs (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ) :
      Summable (fun k : J → ℤ => phase χ k * (g (grid k) : ℂ) * test k) := by
    have hsum := periodicTranslatedIntegerGrid_summable (R := R) N
      (fun b x => star (χ (Sum.elim aux b)) * (g x : ℂ) * φ (zmodPiReduction hW b) x)
      center T hT (fun b x hx => by
        simp only [hsupport x hx, Complex.ofReal_zero, mul_zero, zero_mul])
    have hr (k : J → ℤ) : zmodPiReduction hW (fun j => (k j : ZMod N)) =
        (fun j => (k j : ZMod qW)) := by
      funext j
      exact map_intCast (ZMod.castHom hW (ZMod qW)) (k j)
    simpa only [hr] using hsum
  have hcoeff : (∑ χ ∈ S, ‖coeff χ‖) ≤
      (cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) :=
    finiteImage_boundedOrder_coefficient_mass
      (integerResidueTuple (J := Aux ⊕ J) N) (integerResidueTuple_surjective N)
      p (fun ω o => (Y ω o : ZMod N)) cutoff
  have he (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ) (hχ : χ ∈ S) :
      ‖(∑' k, phase χ k * (g (grid k) : ℂ) * test k) / ((∏ j, T j : ℝ) : ℂ) -
        (𝔼 b, refPhase χ b * refTest b)‖ ≤ err := by
    have hm (j) : (rationalCharacterIndividualModulus qW χ : ℝ) / T j ≤ δ := by
      have hq := rationalCharacterIndividualModulus_le_mul qW χ (Finset.mem_filter.mp hχ).2
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hq) (hT j).le).trans (hmesh j)
    exact retainedRationalCharacter_grid_quadrature qW hW χ aux g φ C L K hg hφ
      hcap hbound center T hT hR hδ hδ1 hm hsupport
  exact retainedCharacterGrid_tsum_sub_expect_le S coeff
    (fun k => (g (grid k) : ℂ)) phase test ((∏ j, T j : ℝ) : ℂ)
    refPhase refTest (fun χ _ => hs χ) (by positivity) hcoeff he

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal
variable {Ω Aux J : Type*} [Fintype Ω] [Fintype Aux] [Fintype J]

theorem rationalOutput_translated_grid_comparison
    (p : FiniteProbabilityWeights Ω) (Y : Ω → (Aux ⊕ J) → ℤ)
    {N : ℕ} [NeZero N] (qW : ℕ) [NeZero qW] (hW : qW ∣ N)
    (aux : Aux → ZMod N) (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P : ℝ} (hD : 0 ≤ D) (hP : ((Fintype.card (Aux ⊕ J) + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (g : (J → ℝ) → ℝ) (φ : (J → ZMod qW) → (J → ℝ) → ℂ)
    (C L K : ℝ≥0) (hg : LipschitzWith L g) (hg0 : ∀ x, 0 ≤ g x)
    (hφ : ∀ b, LipschitzWith K (φ b))
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ b x, ‖φ b x‖ ≤ 1)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((qW * cutoff : ℕ) : ℝ) / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    ‖(∑' k : J → ℤ,
        (g (fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        (rationalOutputDensity p Y N (Sum.elim aux (fun j => (k j : ZMod N))) : ℂ) *
        φ (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) -
      𝔼 b : J → ZMod N,
        (rationalOutputDensity p Y N (Sum.elim aux b) : ℂ) *
        ∫ x, (g x : ℂ) * φ (zmodPiReduction hW b) x‖ ≤
      (cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
      (D / cutoff) * (2 * (∫ x, g x) +
        (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ) := by
  classical
  let trunc := fun b : (Aux ⊕ J) → ZMod N =>
    ∑ χ ∈ Finset.univ.filter (fun χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ => orderOf χ ≤ cutoff),
      finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ * star (χ b)
  let raw := (∑' k : J → ℤ,
      (g (fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
      (rationalOutputDensity p Y N (Sum.elim aux (fun j => (k j : ZMod N))) : ℂ) *
      φ (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j)) /
      ((∏ j, T j : ℝ) : ℂ)
  let rawRet := (∑' k : J → ℤ,
      (g (fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
      trunc (Sum.elim aux (fun j => (k j : ZMod N))) *
      φ (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j)) /
      ((∏ j, T j : ℝ) : ℂ)
  let refRet := 𝔼 b : J → ZMod N, trunc (Sum.elim aux b) *
    ∫ x, (g x : ℂ) * φ (zmodPiReduction hW b) x
  let ref := 𝔼 b : J → ZMod N,
    (rationalOutputDensity p Y N (Sum.elim aux b) : ℂ) *
      ∫ x, (g x : ℂ) * φ (zmodPiReduction hW b) x
  have hunit : ∀ j, 1 / T j ≤ δ := by
    intro j
    apply le_trans _ (hmesh j)
    apply div_le_div_of_nonneg_right _ (hT j).le
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (NeZero.pos qW) hcutoff)
  have hm := translatedGridMass_le g hg center T hT hR hδ hδ1 hunit hsupport
  have hd0 : 0 ≤ D / cutoff := div_nonneg hD (Nat.cast_nonneg _)
  have hraw0 := rationalOutputOrderTail_normalized_grid_le p Y N hD hP hdecay cutoff hcutoff
    g hg0 center T hT R hsupport (fun k => Sum.elim aux (fun j => (k j : ZMod N)))
    (fun k => φ (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j))
    (fun k => hbound _ _)
  rw [rationalOutputOrderTail_grid_difference p Y N cutoff g center T hT R hsupport
    (fun k => Sum.elim aux (fun j => (k j : ZMod N)))
    (fun k => φ (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j))] at hraw0
  have hraw : ‖raw - rawRet‖ ≤ (D / cutoff) * ((∫ x, g x) +
      (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ) :=
    hraw0.trans (mul_le_mul_of_nonneg_left hm hd0)
  have href0 := rationalOutputOrderTail_mean_integral_le volume p Y N hD hP hdecay cutoff hcutoff
    g hg0 (compactBox_integrable g hg.continuous R hsupport) (fun b : J → ZMod N => Sum.elim aux b)
    (fun b x => φ (zmodPiReduction hW b) x) (fun b x => hbound _ _)
  have hdiff : (𝔼 b : J → ZMod N, rationalOutputOrderTail p Y N cutoff (Sum.elim aux b) *
      ∫ x, (g x : ℂ) * φ (zmodPiReduction hW b) x) = ref - refRet := by
    simp only [rationalOutputOrderTail, sub_mul, Finset.expect_sub_distrib, ref, refRet, trunc]
  rw [hdiff, norm_sub_rev] at href0
  have hret := retainedRationalOutput_grid_quadrature p Y qW hW aux cutoff
    g φ C L K hg hφ hcap hbound center T hT hR hδ hδ1 hmesh hsupport
  change ‖raw - ref‖ ≤ _
  have ht := (norm_sub_le_norm_sub_add_norm_sub raw rawRet ref).trans
    (add_le_add hraw ((norm_sub_le_norm_sub_add_norm_sub rawRet refRet ref).trans
      (add_le_add hret href0)))
  exact ht.trans_eq (by ring)

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal
variable {Ω Aux J V : Type*} [Fintype Ω] [Fintype Aux] [Fintype J] [Fintype V]

theorem rationalOutput_partial_grid_comparison
    (p : FiniteProbabilityWeights Ω) (Y : Ω → (Aux ⊕ J) → ℤ)
    {N : ℕ} [NeZero N] (qW : ℕ) [NeZero qW] (hW : qW ∣ N)
    (aux : Aux → ZMod N) (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P : ℝ} (hD : 0 ≤ D) (hP : ((Fintype.card (Aux ⊕ J) + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun x j => (Y x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (g : ((V → ℝ) × (J → ℝ)) → ℝ) (φ : (J → ZMod qW) → ((V → ℝ) × (J → ℝ)) → ℂ)
    (C L K : ℝ≥0) (hg : LipschitzWith L g) (hg0 : ∀ x, 0 ≤ g x)
    (hφ : ∀ b, LipschitzWith K (φ b))
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ b x, ‖φ b x‖ ≤ 1)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((qW * cutoff : ℕ) : ℝ) / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    ‖∫ c : V → ℝ,
      ((∑' k : J → ℤ,
        (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        (rationalOutputDensity p Y N (Sum.elim aux (fun j => (k j : ZMod N))) : ℂ) *
        φ (fun j => (k j : ZMod qW)) (c, fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) -
      𝔼 b : J → ZMod N,
        (rationalOutputDensity p Y N (Sum.elim aux b) : ℂ) *
        ∫ x, (g (c, x) : ℂ) * φ (zmodPiReduction hW b) (c, x))‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * ((2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)) *
          (2 * R) ^ Fintype.card V +
        (2 * (D / cutoff)) * ∫ y, g y
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))) := by
  classical
  let err := fun c : V → ℝ =>
    (∑' k : J → ℤ,
      (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
      (rationalOutputDensity p Y N (Sum.elim aux (fun j => (k j : ZMod N))) : ℂ) *
      φ (fun j => (k j : ZMod qW)) (c, fun j => ((k j : ℝ) - center j) / T j)) /
      ((∏ j, T j : ℝ) : ℂ) -
    𝔼 b : J → ZMod N, (rationalOutputDensity p Y N (Sum.elim aux b) : ℂ) *
      ∫ x, (g (c, x) : ℂ) * φ (zmodPiReduction hW b) (c, x)
  have herr0 (c : V → ℝ) (hc : R < ‖c‖) : err c = 0 := by
    have hz (x : J → ℝ) : g (c, x) = 0 := hsupport _ (hc.trans_le (norm_fst_le (c, x)))
    simp only [err, hz, Complex.ofReal_zero, zero_mul, integral_zero, mul_zero,
      Finset.expect_const_zero, tsum_zero, zero_div, sub_self]
  have herr (c : V → ℝ) (_hc : ‖c‖ ≤ R) : ‖err c‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * ((2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)) +
          (2 * (D / cutoff)) * ∫ x, g (c, x) := by
    have hg' : LipschitzWith L (fun x : J → ℝ => g (c, x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [dist_prod_same_left] using hg.dist_le_mul (c, x) (c, y)
    have hφ' (b : J → ZMod qW) : LipschitzWith K (fun x : J → ℝ => φ b (c, x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [dist_prod_same_left] using (hφ b).dist_le_mul (c, x) (c, y)
    have he := rationalOutput_translated_grid_comparison p Y qW hW aux cutoff hcutoff hD hP hdecay
      (fun x => g (c, x)) (fun b x => φ b (c, x)) C L K hg' (fun x => hg0 _) hφ'
      (fun x => hcap _) (fun b x => hbound _ _) center T hT hR hδ hδ1 hmesh
      (fun x hx => hsupport _ (hx.trans_le (norm_snd_le (c, x))))
    exact he.trans_eq (by ring)
  exact compactSliceError_norm_integral_le g hg.continuous hg0 hR
    (mul_nonneg (by norm_num) (div_nonneg hD (Nat.cast_nonneg _))) hsupport err herr0 herr

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "Active" => AllocatedActiveIntegerAxis U basis S.value
local notation "scale" => allocatedActiveIntegerGridScale U basis R S.value

theorem allocatedActiveInteger_periodic_quadrature
    (hR : ∀ j, 0 < R j) {H radius : ℝ} (hH : 0 ≤ H)
    (q : ℕ) [NeZero q] (hRinv : ∀ j, (R j)⁻¹ ≤ H) (hradius : 0 ≤ radius)
    (hmesh : (q : ℝ) * H / S.value ≤ 1)
    (f : (Active → ZMod q) → (Active → ℝ) → ℂ) {K : ℝ≥0}
    (hLip : ∀ r, LipschitzWith K (f r))
    (hsupport : ∀ r x, radius < ‖x‖ → f r x = 0) :
    ‖(∑' k : Active → ℤ,
        f (fun a => (k a : ZMod q)) (fun a => (k a : ℝ) / scale a)) /
          ((∏ a, scale a : ℝ) : ℂ) - 𝔼 r : Active → ZMod q, ∫ x, f r x‖ ≤
      2 * (2 * radius + 2) ^ Fintype.card Active * (K : ℝ) *
        ((q : ℝ) * H / S.value) :=
  periodicIntegerGrid_complex_quadrature q f hLip scale
    (allocatedActiveIntegerGridScale_pos U basis hR S.value) hradius
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hH) (Nat.cast_nonneg _)) hmesh
    (fun a => allocatedActiveIntegerGridScale_mesh U basis hR S.positive
      (Nat.cast_nonneg _) hRinv a) hsupport

theorem allocatedActiveInteger_partial_periodic_quadrature
    {C : Type*} [Fintype C]
    (hR : ∀ j, 0 < R j) {H radius Rc : ℝ} (hH : 0 ≤ H)
    (q : ℕ) [NeZero q] (hRinv : ∀ j, (R j)⁻¹ ≤ H)
    (hradius : 0 ≤ radius) (hRc : 0 ≤ Rc) (hmesh : (q : ℝ) * H / S.value ≤ 1)
    (f : (C → ℝ) → (Active → ZMod q) → (Active → ℝ) → ℂ) {K : ℝ≥0}
    (hLip : ∀ v r, LipschitzWith K (f v r))
    (hsupport : ∀ v r x, radius < ‖x‖ → f v r x = 0)
    (hcontinuousSupport : ∀ v, Rc < ‖v‖ → ∀ r x, f v r x = 0) :
    ‖∫ v, ((∑' k : Active → ℤ,
        f v (fun a => (k a : ZMod q)) (fun a => (k a : ℝ) / scale a)) /
          ((∏ a, scale a : ℝ) : ℂ) - 𝔼 r : Active → ZMod q, ∫ x, f v r x)‖ ≤
      (2 * (2 * radius + 2) ^ Fintype.card Active * (K : ℝ) *
        ((q : ℝ) * H / S.value)) * (2 * Rc) ^ Fintype.card C := by
  let err := fun v : C → ℝ => (∑' k : Active → ℤ,
      f v (fun a => (k a : ZMod q)) (fun a => (k a : ℝ) / scale a)) /
        ((∏ a, scale a : ℝ) : ℂ) - 𝔼 r : Active → ZMod q, ∫ x, f v r x
  have he (v : C → ℝ) : ‖err v‖ ≤
      2 * (2 * radius + 2) ^ Fintype.card Active * (K : ℝ) *
        ((q : ℝ) * H / S.value) :=
    allocatedActiveInteger_periodic_quadrature U basis B S hR hH q hRinv hradius hmesh
      (f v) (hLip v) (hsupport v)
  have hz (v : C → ℝ) (hv : Rc < ‖v‖) : ‖err v‖ = 0 := by
    simp only [err, hcontinuousSupport v hv, tsum_zero, zero_div, integral_zero,
      Finset.expect_const_zero, sub_self, norm_zero]
  have hb := integral_norm_le_box (fun v : C → ℝ => ‖err v‖) hRc hz
    (fun v _ => by simpa only [norm_norm] using he v)
  change ‖∫ v, err v‖ ≤ _
  exact (norm_integral_le_integral_norm err).trans (by simpa only [norm_norm] using hb)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedOriginalSampleResiduePolynomialAlmostSure
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] [DecidableEq D]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option Empty → ZMod q)
variable (hsize : ∀ j, (Fintype.card Empty + 1) * q ≤ H j)

local notation "law" => containedProgressionResidueLaw B h L H step c hL hH hsubset q hq r hsize

theorem containedProgressionResidueLaw_polynomial
    (poly : MvPolynomial (PrincipalTupleIndex B h) ℤ)
    (v : PrincipalIntegerTuples B h Empty L) (hv : (law).weight v ≠ 0) :
    ((MvPolynomial.eval (fun j => (v j none : ℤ)) poly : ℤ) : ZMod q) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (fun j => (c j : ZMod q) + (step j : ZMod q) * r j none) poly := by
  rw [integerPolynomial_eval_residue]
  congr 1
  funext j
  change ((v j none : ℤ) : ZMod q) = _
  simpa only [ite_true] using
    containedProgressionResidueLaw_support B h L H step c hL hH hsubset q hq r hsize v hv j none

theorem containedProgressionResidueLaw_polynomial_test
    {Out : Type*} (poly : Out → MvPolynomial (PrincipalTupleIndex B h) ℤ)
    (f : (Out → ZMod q) → PrincipalIntegerTuples B h Empty L → ℂ) :
    (law).complexMean (fun v => f (fun o => ((MvPolynomial.eval (fun j => (v j none : ℤ)) (poly o) : ℤ) : ZMod q)) v) =
      (law).complexMean (fun v => f (fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (fun j => (c j : ZMod q) + (step j : ZMod q) * r j none) (poly o)) v) := by
  unfold FiniteProbabilityWeights.complexMean
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : (law).weight v = 0
  · simp only [hv, Complex.ofReal_zero, zero_mul]
  · have he (o : Out) := containedProgressionResidueLaw_polynomial
      B h L H step c hL hH hsubset q hq r hsize (poly o) v hv
    simp only [he]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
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

theorem allocatedOriginalSampleForecastDensity_polynomial_residue_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (sample : Sample)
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
    {Out : Type*} (poly : Out → MvPolynomial Input ℤ)
    (φ : (Out → ZMod q) → (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℂ)
    {Kφ : ℝ≥0} (hφ : ∀ r, LipschitzWith Kφ (φ r))
    (hφone : ∀ r y, ‖φ r y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    let outres := fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (fun j => (c j : ZMod q) + (step j : ZMod q) * residue j none) (poly o)
    ‖(∫ z, (containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).complexMean
        (fun v => φ (fun o => ((MvPolynomial.eval (fun j => (v j none : ℤ)) (poly o) : ℤ) : ZMod q)) (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ outres y ∂realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
        B U basis S s root D hp hW hL hB lower width sample)‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε) := by
  classical
  intro lower width K outres
  have he (z : (Σ _ : X, Unit ⊕ Empty) → ℝ) :=
    containedProgressionResidueLaw_polynomial_test activeB activeDegree (fun _ => S.value)
      H step c (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
      (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)
      poly (fun r v => φ r (z, allocatedOriginalSampleLiftMap B U basis S
        (fun _ _ => 0) (fun _ _ => 1) sample (fun j => (v j none : ℝ) / S.value)))
  simp_rw [he]
  exact allocatedOriginalSampleForecastDensity_contained_residue_complex_riemann
    B U basis hR hσ S s root D hp hW hL hB hroot sample hs
    step H c hstep hH hδ hsubset hdense q hq residue hsize hsmall hε hmesh
    (φ outres) (hφ outres) (hφone outres)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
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

theorem allocatedOriginalSampleForecastDensity_polynomial_residue_ae_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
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
    {Out : Type*} (poly : Sample → Out → MvPolynomial Input ℤ)
    (φ : Sample → (Out → ZMod q) → (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℂ)
    {Kφ : ℝ≥0} (hφ : ∀ sample r, LipschitzWith Kφ (φ sample r))
    (hφone : ∀ sample r y, ‖φ sample r y‖ ≤ 1) :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    let outres := fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (fun j => (c j : ZMod q) + (step j : ZMod q) * residue j none) (poly sample o)
    ‖(∫ z, (containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).complexMean
        (fun v => φ sample (fun o => ((MvPolynomial.eval (fun j => (v j none : ℤ)) (poly sample o) : ℤ) : ZMod q)) (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ sample outres y ∂realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
        B U basis S s root D hp hW hL hB lower width sample)‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε) := by
  filter_upwards [allocatedCoefficientSource_supported B U basis hR hσ S] with sample hs
  exact allocatedOriginalSampleForecastDensity_polynomial_residue_riemann
    B U basis hR hσ S s root D hp hW hL hB hroot sample hs
    step H c hstep hH hδ hsubset hdense q hq residue hsize hsmall hε hmesh
    (poly sample) (φ sample) (hφ sample) (hφone sample)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CanonicalKernelSlowParameter
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory BooleanCubeKernel
open scoped BigOperators NNReal Classical

variable {X G : Type*} [Fintype X] [Fintype G]

noncomputable def canonicalKernelSlowMap (a : ℝ) (t : G → ℝ)
    (u : Option G × X → ℝ) (i : Σ _ : X, Unit ⊕ Empty) : ℝ :=
  u (none, i.1) + a * ∑ g, t g * u (some g, i.1)

omit [Fintype X] in
theorem canonicalKernelSlowMap_measurable (a : ℝ) (t : G → ℝ) :
    Measurable (canonicalKernelSlowMap (X := X) a t) := by
  unfold canonicalKernelSlowMap
  fun_prop

theorem canonicalKernelSlowMap_parameter_lipschitz (a : ℝ)
    (u : Option G × X → ℝ) (hu : ‖u‖ ≤ 1) :
    LipschitzWith ⟨(Fintype.card G : ℝ) * |a|, by positivity⟩
      (fun t => canonicalKernelSlowMap (X := X) a t u) := by
  apply LipschitzWith.of_dist_le_mul
  intro t v
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
  intro i
  rw [Real.dist_eq]
  change |(u (none, i.1) + a * ∑ g, t g * u (some g, i.1)) -
    (u (none, i.1) + a * ∑ g, v g * u (some g, i.1))| ≤ _
  have he : (u (none, i.1) + a * ∑ g, t g * u (some g, i.1)) -
      (u (none, i.1) + a * ∑ g, v g * u (some g, i.1)) =
      a * ∑ g, (t g - v g) * u (some g, i.1) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [he, abs_mul]
  have hs : |∑ g, (t g - v g) * u (some g, i.1)| ≤
      (Fintype.card G : ℝ) * dist t v := by
    calc
      _ ≤ ∑ g, |(t g - v g) * u (some g, i.1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g : G, dist t v := by
        apply Finset.sum_le_sum
        intro g _
        rw [abs_mul]
        have ht : |t g - v g| ≤ dist t v :=
          (Real.dist_eq _ _).symm ▸ dist_le_pi_dist t v g
        have hu' : |u (some g, i.1)| ≤ 1 :=
          (le_trans (norm_le_pi_norm u _) hu)
        exact (mul_le_mul ht hu' (abs_nonneg _) dist_nonneg).trans_eq (mul_one _)
      _ = _ := by simp
  calc
    _ ≤ |a| * ((Fintype.card G : ℝ) * dist t v) :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = _ := by change _ = ((Fintype.card G : ℝ) * |a|) * dist t v; ring

omit [Fintype X] in
theorem canonicalKernelSlowMap_eq [DecidableEq G]
    (s : Empty ↪ G) (root : G → ℤ) (D : Matrix Empty G ℤ)
    (W L S : ℝ) (hW : 0 ≤ W) (hS : S ≠ 0) :
    canonicalKernelSlowMap (X := X) (S / (1 + W)) (fun g => (root g : ℝ) / S) =
      canonicalZeroSpatialInputMap s root D W L := by
  funext u i
  rcases i with ⟨x, a⟩
  cases a with
  | inr e => exact Empty.elim e
  | inl a =>
    cases a
    rw [canonicalZeroSpatialInputMap_apply s root D W L hW]
    unfold canonicalKernelSlowMap
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _
    field_simp

noncomputable def canonicalKernelSlowExpectation (a : ℝ)
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ) (t : G → ℝ) : ℂ :=
  ∫ u, φ (canonicalKernelSlowMap a t u) ∂unitCoefficientSource (Option G × X)

theorem canonicalKernelSlowExpectation_norm_le (a : ℝ)
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ) (hφ : ∀ y, ‖φ y‖ ≤ 1)
    (t : G → ℝ) : ‖canonicalKernelSlowExpectation a φ t‖ ≤ 1 := by
  unfold canonicalKernelSlowExpectation
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := unitCoefficientSource (Option G × X))
      (Filter.Eventually.of_forall (fun u => hφ (canonicalKernelSlowMap a t u)))

theorem canonicalKernelSlowExpectation_lipschitz (a : ℝ)
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    {K : ℝ≥0} (hLip : LipschitzWith K φ) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    LipschitzWith (K * ⟨(Fintype.card G : ℝ) * |a|, by positivity⟩)
      (canonicalKernelSlowExpectation (G := G) a φ) := by
  have hi (t : G → ℝ) : Integrable
      (fun u => φ (canonicalKernelSlowMap a t u))
      (unitCoefficientSource (Option G × X)) :=
    ⟨(hLip.continuous.measurable.comp (canonicalKernelSlowMap_measurable a t)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun u => hφ _))⟩
  apply LipschitzWith.of_dist_le_mul
  intro t v
  rw [dist_eq_norm]
  unfold canonicalKernelSlowExpectation
  rw [← integral_sub (hi t) (hi v)]
  have he : ∀ᵐ u ∂unitCoefficientSource (Option G × X),
      ‖φ (canonicalKernelSlowMap a t u) - φ (canonicalKernelSlowMap a v u)‖ ≤
        (K * ⟨(Fintype.card G : ℝ) * |a|, by positivity⟩ : ℝ≥0) * dist t v := by
    filter_upwards [unitCoefficientSource_norm_le (Option G × X)] with u hu
    simpa only [Function.comp_apply, dist_eq_norm] using
      ((hLip.comp (canonicalKernelSlowMap_parameter_lipschitz a u hu)).dist_le_mul t v)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const he

theorem canonicalKernelSlowExpectation_eq [DecidableEq G]
    (s : Empty ↪ G) (root : G → ℤ) (D : Matrix Empty G ℤ)
    (W L S : ℝ) (hW : 0 ≤ W) (hS : S ≠ 0)
    (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ) (hφ : Measurable φ) :
    canonicalKernelSlowExpectation (S / (1 + W)) φ (fun g => (root g : ℝ) / S) =
      ∫ y, φ y ∂canonicalZeroSpatialLaw s root D W L := by
  unfold canonicalKernelSlowExpectation
  rw [canonicalKernelSlowMap_eq s root D W L S hW hS,
    ← canonicalZeroSpatialInputMap_law s root D W L,
    integral_map (canonicalZeroSpatialInputMap_measurable s root D W L).aemeasurable
      hφ.aestronglyMeasurable]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedActiveResidueComparison
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem integerBox_residue_fiberLaw_l1
    {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) (q : ℕ) [NeZero q]
    (hsmall : (∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ)) ≤ 1 / 2) :
    (∑ r : I → ZMod q,
      |((integerBoxUniformWeights lo hi hlen).fiberLaw
        (fun x => integerVectorResidue q (fun i => (x i).val))).weight r -
        (FiniteProbabilityWeights.uniform (I → ZMod q)).weight r|) ≤
      2 * ∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ) := by
  let E := 2 * ∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ)
  let μ := (integerBoxUniformWeights lo hi hlen).fiberLaw
    (fun x => integerVectorResidue q (fun i => (x i).val))
  let u := FiniteProbabilityWeights.uniform (I → ZMod q)
  have hc : (0 : ℝ) < (q : ℝ) ^ Fintype.card I := pow_pos (by exact_mod_cast NeZero.pos q) _
  have hw (r : I → ZMod q) : |μ.weight r - u.weight r| ≤ E * u.weight r := by
    have h := integerBox_residue_fiberLaw_relative_error lo hi hlen q r hsmall
    change |(q : ℝ) ^ Fintype.card I * μ.weight r - 1| ≤ E at h
    have hu : u.weight r = ((q : ℝ) ^ Fintype.card I)⁻¹ := by
      simp only [u, FiniteProbabilityWeights.uniform, Fintype.card_fun, ZMod.card, Nat.cast_pow]
    rw [hu]
    have heq : μ.weight r - ((q : ℝ) ^ Fintype.card I)⁻¹ =
        ((q : ℝ) ^ Fintype.card I * μ.weight r - 1) * ((q : ℝ) ^ Fintype.card I)⁻¹ := by
      field_simp
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hc)]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc.le)
  calc
    _ ≤ ∑ r, E * u.weight r := Finset.sum_le_sum (fun r _ => hw r)
    _ = E := by rw [← Finset.mul_sum, u.total, mul_one]

theorem integerBox_affine_residue_complexMean_error
    {I Y : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) (q : ℕ) [NeZero q]
    (origin stride : I → ℤ) (F : (I → ZMod q) → Y) (f : Y → ℂ)
    (hf : ∀ y, ‖f y‖ ≤ 1)
    (hsmall : (∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ)) ≤ 1 / 2) :
    ‖(integerBoxUniformWeights lo hi hlen).complexMean
        (fun x => f (F (fun i => ((origin i + stride i * (x i).val : ℤ) : ZMod q)))) -
      (FiniteProbabilityWeights.uniform (I → ZMod q)).complexMean
        (fun r => f (F (fun i => (origin i : ZMod q) + (stride i : ZMod q) * r i)))‖ ≤
      2 * ∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ) := by
  let μ := (integerBoxUniformWeights lo hi hlen).fiberLaw
    (fun x => integerVectorResidue q (fun i => (x i).val))
  let g := fun r : I → ZMod q => f (F (fun i => (origin i : ZMod q) + (stride i : ZMod q) * r i))
  have h := (FiniteProbabilityWeights.norm_complexMean_sub_le_weight_l1 μ
    (FiniteProbabilityWeights.uniform (I → ZMod q)) g (fun r => hf _)).trans
      (integerBox_residue_fiberLaw_l1 lo hi hlen q hsmall)
  dsimp only [μ] at h
  rw [FiniteProbabilityWeights.fiberLaw_complexMean] at h
  simpa only [g, integerVectorResidue, Int.cast_add, Int.cast_mul] using h

theorem integerBox_affine_residue_complexMean_error_unconditional
    {I Y : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I → ℤ) (hlen : ∀ i, lo i < hi i) (q : ℕ) [NeZero q]
    (origin stride : I → ℤ) (F : (I → ZMod q) → Y) (f : Y → ℂ)
    (hf : ∀ y, ‖f y‖ ≤ 1) :
    ‖(integerBoxUniformWeights lo hi hlen).complexMean
        (fun x => f (F (fun i => ((origin i + stride i * (x i).val : ℤ) : ZMod q)))) -
      (FiniteProbabilityWeights.uniform (I → ZMod q)).complexMean
        (fun r => f (F (fun i => (origin i : ZMod q) + (stride i : ZMod q) * r i)))‖ ≤
      4 * ∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ) := by
  by_cases hsmall : (∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ)) ≤ 1 / 2
  · apply (integerBox_affine_residue_complexMean_error lo hi hlen q origin stride F f hf hsmall).trans
    have hn : 0 ≤ ∑ i, (q : ℝ) / ((hi i - lo i : ℤ) : ℝ) :=
      Finset.sum_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _)
        (by exact_mod_cast (sub_pos.mpr (hlen i)).le))
    linarith
  · have h1 := (integerBoxUniformWeights lo hi hlen).norm_complexMean_le_mean_norm
      (fun x => f (F (fun i => ((origin i + stride i * (x i).val : ℤ) : ZMod q))))
    have h2 := (FiniteProbabilityWeights.uniform (I → ZMod q)).norm_complexMean_le_mean_norm
      (fun r => f (F (fun i => (origin i : ZMod q) + (stride i : ZMod q) * r i)))
    have hb1 := (integerBoxUniformWeights lo hi hlen).mean_mono (fun x => hf
      (F (fun i => ((origin i + stride i * (x i).val : ℤ) : ZMod q))))
    have hb2 := (FiniteProbabilityWeights.uniform (I → ZMod q)).mean_mono (fun r => hf
      (F (fun i => (origin i : ZMod q) + (stride i : ZMod q) * r i)))
    rw [FiniteProbabilityWeights.mean_const] at hb1 hb2
    have ht := norm_sub_le
      ((integerBoxUniformWeights lo hi hlen).complexMean
        (fun x => f (F (fun i => ((origin i + stride i * (x i).val : ℤ) : ZMod q)))))
      ((FiniteProbabilityWeights.uniform (I → ZMod q)).complexMean
        (fun r => f (F (fun i => (origin i : ZMod q) + (stride i : ZMod q) * r i))))
    linarith

theorem originalActiveCube_affine_residue_complexMean_error
    {I Y : Type*} [Fintype I] [DecidableEq I]
    (L : I → ℕ) (hL : ∀ i, 0 < L i) (q : ℕ) [NeZero q]
    (origin stride : I → ℤ) (F : (I → ZMod q) → Y) (f : Y → ℂ)
    (hf : ∀ y, ‖f y‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun i => integerScalarCubeWeights Empty (L i) (hL i))).complexMean
        (fun x => f (F (fun i => ((origin i + stride i * (x i none : ℤ) : ℤ) : ZMod q)))) -
      (FiniteProbabilityWeights.uniform (I → ZMod q)).complexMean
        (fun r => f (F (fun i => (origin i : ZMod q) + (stride i : ZMod q) * r i)))‖ ≤
      4 * ∑ i, (q : ℝ) / L i := by
  have he := FiniteProbabilityWeights.complexMean_pi_transport_fintype
    (fun i => integerScalarCubeWeights Empty (L i) (hL i))
    (fun i => intervalUniformWeights 0 (L i : ℤ) (by exact_mod_cast hL i))
    (fun _ x => (x none : ℤ)) (fun _ x => (x : ℤ))
    (fun i g => integerScalarCubeWeights_zero_complexMean Empty (L i) (hL i) g)
    (fun z : I → ℤ => f (F (fun i => ((origin i + stride i * z i : ℤ) : ZMod q))))
  rw [he]
  simpa only [integerBoxUniformWeights, sub_zero, Int.cast_natCast] using
    integerBox_affine_residue_complexMean_error_unconditional (fun _ => 0)
      (fun i => (L i : ℤ)) (fun i => by exact_mod_cast hL i) q origin stride F f hf

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical
variable {L V : Type*} [Fintype L] [Fintype V]
local instance activeCRTModulusNeZero (p A : L → ℕ) [∀ l, NeZero (p l)] :
    NeZero (∏ l, p l ^ A l) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩

theorem originalActiveCube_crt_input_comparison
    (length : V → ℕ) (hlength : ∀ v, 0 < length v)
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ A l)
    (f : (V → ZMod q) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let c : V → ℤ := fun v => (crtInput (fun l => p l ^ A l) hq origin v).val
    let step : ℤ := (∏ l, p l ^ e l : ℕ)
    ‖(FiniteProbabilityWeights.pi (fun v => integerScalarCubeWeights Empty (length v) (hlength v))).complexMean
        (fun x => f (fun v => ((c v + step * (x v none : ℤ) : ℤ) : ZMod q))) -
      (crtPolynomialInputLaw p A e hq origin).complexMean
        (fun x => f (tupleResidueReduction hdiv x))‖ ≤
      4 * ∑ v, (q : ℝ) / length v := by
  intro c step
  rw [crtPolynomialInputLaw_divisor_integerOrigin_complexMean p A e hp hinj hq origin hdiv f]
  simpa only [c, step, Int.cast_natCast, id_eq] using
    originalActiveCube_affine_residue_complexMean_error length hlength q c (fun _ => step) id f hf

theorem crtPolynomialInputLaw_unrestricted_divisor_complexMean
    (p A : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ A l)
    (f : (V → ZMod q) → ℂ) :
    (crtPolynomialInputLaw p A (fun _ => 0) hq origin).complexMean
        (fun x => f (tupleResidueReduction hdiv x)) =
      (FiniteProbabilityWeights.uniform (V → ZMod q)).complexMean f := by
  rw [crtPolynomialInputLaw_divisor_complexMean p A (fun _ => 0) hp hinj hq origin hdiv f]
  simp only [pow_zero, Finset.prod_const_one, Nat.cast_one, one_mul]
  rw [FiniteProbabilityWeights.uniform_complexMean, FiniteProbabilityWeights.uniform_complexMean]
  exact Fintype.expect_equiv
    (Equiv.addLeft (tupleResidueReduction hdiv (crtInput (fun l => p l ^ A l) hq origin)))
    _ _ (fun _ => rfl)

theorem originalActiveCube_crt_unrestricted_input_comparison
    (length : V → ℕ) (hlength : ∀ v, 0 < length v)
    (p A : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ A l)
    (f : (V → ZMod q) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun v => integerScalarCubeWeights Empty (length v) (hlength v))).complexMean
        (fun x => f (fun v => ((x v none : ℤ) : ZMod q))) -
      (crtPolynomialInputLaw p A (fun _ => 0) hq origin).complexMean
        (fun x => f (tupleResidueReduction hdiv x))‖ ≤
      4 * ∑ v, (q : ℝ) / length v := by
  rw [crtPolynomialInputLaw_unrestricted_divisor_complexMean p A hp hinj hq origin hdiv f]
  simpa only [zero_add, one_mul, Int.cast_one, Int.cast_zero, id_eq] using
    originalActiveCube_affine_residue_complexMean_error length hlength q (fun _ => 0)
      (fun _ => 1) id f hf

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {L A I J : Type*} [Fintype L] [Fintype A] [Fintype J] [DecidableEq J]

local instance unrestrictedForecastModulusNeZero (p e : L → ℕ) [∀ l, NeZero (p l)] :
    NeZero (∏ l, p l ^ e l) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩

theorem rationalPolynomialForecast_unrestrictedCRT_marginal
    (p e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hcoprime : Pairwise (fun l k => (p l ^ e l).Coprime (p k ^ e k)))
    (origin : ∀ l, A → ZMod (p l ^ e l))
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (inactive : I → ℤ)
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ e l)
    (test : (J → ZMod q) → ℂ) :
    (𝔼 b : J → ZMod (∏ l, p l ^ e l),
      (rationalOutputDensity (crtPolynomialInputLaw p e (fun _ => 0) hcoprime origin)
        (integerLongPolynomialOutput poly inactive (∏ l, p l ^ e l))
        (∏ l, p l ^ e l) b : ℂ) *
        test (fun j => ZMod.castHom hdiv (ZMod q) (b j))) =
      𝔼 t : A → ZMod q, test (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
        (Sum.elim t (fun i => (inactive i : ZMod q))) (poly j)) := by
  rw [rationalOutputDensity_divisor_test _ _ hdiv]
  simp_rw [integerLongPolynomialOutput_reduce poly inactive hdiv]
  exact (crtPolynomialInputLaw_unrestricted_divisor_complexMean p e hp hinj hcoprime origin hdiv
    (fun t => test (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (Sum.elim t (fun i => (inactive i : ZMod q))) (poly j)))).trans
        (FiniteProbabilityWeights.uniform_complexMean _)

theorem rationalInactivePolynomialForecast_conditionalUnrestrictedCRT_tsum_marginal
    {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (p e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hcoprime : Pairwise (fun l k => (p l ^ e l).Coprime (p k ^ e k)))
    (origin : Ω → ∀ l, A → ZMod (p l ^ e l))
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (inactiveCoord : Ω → I → ℤ)
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ e l)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (test : Z → (J → ZMod q) → ℂ) :
    (∑' z, 𝔼 b : J → ZMod (∏ l, p l ^ e l),
      ((rationalInactiveForecast inactive
        (fun i => crtPolynomialInputLaw p e (fun _ => 0) hcoprime (origin i)) gridPoint
        (fun i => integerLongPolynomialOutput poly (inactiveCoord i) (∏ l, p l ^ e l))
        (∏ l, p l ^ e l) gridVolume z b / gridVolume : ℝ) : ℂ) *
          test z (fun j => ZMod.castHom hdiv (ZMod q) (b j))) =
      inactive.complexMean (fun i => 𝔼 t : A → ZMod q,
        test (gridPoint i) (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
          (Sum.elim t (fun a => (inactiveCoord i a : ZMod q))) (poly j))) := by
  rw [rationalInactiveForecast_divisor_tsum_test _ _ _ _ hdiv hV]
  congr 1
  funext i
  simp_rw [integerLongPolynomialOutput_reduce poly (inactiveCoord i) hdiv]
  exact (crtPolynomialInputLaw_unrestricted_divisor_complexMean p e hp hinj hcoprime (origin i) hdiv
    (fun t => test (gridPoint i) (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (Sum.elim t (fun a => (inactiveCoord i a : ZMod q))) (poly j)))).trans
        (FiniteProbabilityWeights.uniform_complexMean _)

theorem rationalInactivePolynomialForecast_unrestrictedCRT_tsum_marginal
    {Ω Z : Type*} [Fintype Ω]
    (inactive : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z)
    (p e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hcoprime : Pairwise (fun l k => (p l ^ e l).Coprime (p k ^ e k)))
    (origin : ∀ l, A → ZMod (p l ^ e l))
    (poly : J → MvPolynomial (A ⊕ I) ℤ) (inactiveCoord : Ω → I → ℤ)
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ e l)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (test : Z → (J → ZMod q) → ℂ) :
    (∑' z, 𝔼 b : J → ZMod (∏ l, p l ^ e l),
      ((rationalInactiveForecast inactive
        (fun _ => crtPolynomialInputLaw p e (fun _ => 0) hcoprime origin) gridPoint
        (fun i => integerLongPolynomialOutput poly (inactiveCoord i) (∏ l, p l ^ e l))
        (∏ l, p l ^ e l) gridVolume z b / gridVolume : ℝ) : ℂ) *
          test z (fun j => ZMod.castHom hdiv (ZMod q) (b j))) =
      inactive.complexMean (fun i => 𝔼 t : A → ZMod q,
        test (gridPoint i) (fun j => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
          (Sum.elim t (fun a => (inactiveCoord i a : ZMod q))) (poly j))) :=
  rationalInactivePolynomialForecast_conditionalUnrestrictedCRT_tsum_marginal
    inactive gridPoint p e hp hinj hcoprime (fun _ => origin) poly inactiveCoord hdiv hV test

end Erdos3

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

local notation "degree" => layerSamplerDegree I n
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "activeB" => (fun a : Active => B (Subtype.val a))
local notation "activeDegree" => (fun a : Active => degree (Subtype.val a))
local notation "ActiveInput" => PrincipalTupleIndex activeB activeDegree
local notation "activeLength" => principalAxisLength (fun a => ¬short a) sides
local notation "activePos" => (fun j : ActiveInput => hSides (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))
local notation "Original" => PrincipalIntegerTuples B degree Empty sides

variable (q : ℕ)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

noncomputable def allocatedShortPrincipalResidueLaw :=
  principalSupportedAxisWeights B degree sides hSides q r hcell short

noncomputable def allocatedActivePrincipalResidueLaw :=
  principalSupportedAxisWeights B degree sides hSides q r hcell (fun a => ¬short a)

theorem allocatedPrincipalResidue_partition (f : Original → ℂ) :
    ((principalTupleWeights (α := Empty) B degree sides hSides).condition
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).complexMean f =
      (allocatedShortPrincipalResidueLaw B U basis S q r hcell).complexMean (fun u =>
        (allocatedActivePrincipalResidueLaw B U basis S q r hcell).complexMean
          (fun v => f (principalAxisJoin short u v))) :=
  principalSupportedResidueWeights_partition B degree sides hSides q r hcell short f

theorem allocatedActivePrincipalResidue_length (j : ActiveInput) : activeLength j = S.value :=
  allocatedPrincipalSides_long_of_not_short B U basis S j.1.val j.1.property j.2.1 j.2.2

theorem allocatedActivePrincipalResidueLaw_eq (hq : 0 < q) (hsize : q ≤ S.value) :
    allocatedActivePrincipalResidueLaw B U basis S q r hcell =
      principalResidueWeights activeB activeDegree activeLength activePos q hq
        (fun j => r ⟨j.1.val, j.2⟩)
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul,
          allocatedActivePrincipalResidue_length B U basis S] using hsize) := by
  exact principalSupportedAxisWeights_eq_residueWeights B degree sides hSides q r hcell
    (fun a => ¬short a) hq _

theorem allocatedPrincipalResidue_partition_mul
    (φ : PrincipalAxisTuples (α := Empty) short sides → ℂ)
    (ψ : PrincipalAxisTuples (α := Empty) (fun a => ¬short a) sides → ℂ) :
    ((principalTupleWeights (α := Empty) B degree sides hSides).condition
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).complexMean
        (fun y => φ (principalAxisRestrict short y) *
          ψ (principalAxisRestrict (fun a => ¬short a) y)) =
      (allocatedShortPrincipalResidueLaw B U basis S q r hcell).complexMean φ *
        (allocatedActivePrincipalResidueLaw B U basis S q r hcell).complexMean ψ :=
  principalSupportedResidueWeights_partition_mul B degree sides hSides q r hcell short φ ψ

private theorem scalarResidueIntegerMean_congr
    (L₁ L₂ q : ℕ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hq : 0 < q)
    (r : Option Empty → ZMod q) (hsize₁ : (Fintype.card Empty + 1) * q ≤ L₁)
    (hsize₂ : (Fintype.card Empty + 1) * q ≤ L₂) (he : L₁ = L₂) (f : ℤ → ℂ) :
    (scalarCubeResidueWeights Empty L₁ q hL₁ (fun _ => q) r
      (fun _ => hq) (fun _ => le_rfl) hsize₁).complexMean (fun z => f (z none : ℤ)) =
      (scalarCubeResidueWeights Empty L₂ q hL₂ (fun _ => q) r
        (fun _ => hq) (fun _ => le_rfl) hsize₂).complexMean (fun z => f (z none : ℤ)) := by
  subst L₂
  rfl

theorem allocatedActivePrincipalResidueLaw_integer_mean (hq : 0 < q) (hsize : q ≤ S.value)
    (f : (ActiveInput → ℤ) → ℂ) :
    (allocatedActivePrincipalResidueLaw B U basis S q r hcell).complexMean
        (fun y => f (fun j => (y j none : ℤ))) =
      (principalResidueWeights activeB activeDegree (fun _ => S.value) (fun _ => S.positive)
        q hq (fun j => r ⟨j.1.val, j.2⟩)
        (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize)).complexMean
          (fun y => f (fun j => (y j none : ℤ))) := by
  rw [allocatedActivePrincipalResidueLaw_eq B U basis S q r hcell hq hsize]
  exact FiniteProbabilityWeights.complexMean_pi_transport_fintype
    (fun j => scalarCubeResidueWeights Empty (activeLength j) q (activePos j)
      (fun _ => q) (r ⟨j.1.val, j.2⟩) (fun _ => hq) (fun _ => le_rfl)
      (by simpa only [Fintype.card_empty, zero_add, one_mul,
        allocatedActivePrincipalResidue_length B U basis S] using hsize))
    (fun j => scalarCubeResidueWeights Empty S.value q S.positive
      (fun _ => q) (r ⟨j.1.val, j.2⟩) (fun _ => hq) (fun _ => le_rfl)
      (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize))
    (fun _ z => (z none : ℤ)) (fun _ z => (z none : ℤ))
    (fun j g => scalarResidueIntegerMean_congr (activeLength j) S.value q (activePos j)
      S.positive hq (r ⟨j.1.val, j.2⟩) _ _
      (allocatedActivePrincipalResidue_length B U basis S j) g) f

theorem allocatedPrincipalResidue_integer_partition (hq : 0 < q) (hsize : q ≤ S.value)
    (f : PrincipalAxisTuples (α := Empty) short sides → (ActiveInput → ℤ) → ℂ) :
    ((principalTupleWeights (α := Empty) B degree sides hSides).condition
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).complexMean
        (fun y => f (principalAxisRestrict short y)
          (fun j => ((principalAxisRestrict (fun a => ¬short a) y) j none : ℤ))) =
      (allocatedShortPrincipalResidueLaw B U basis S q r hcell).complexMean (fun u =>
        (principalResidueWeights activeB activeDegree (fun _ => S.value) (fun _ => S.positive)
          q hq (fun j => r ⟨j.1.val, j.2⟩)
          (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize)).complexMean
            (fun v => f u (fun j => (v j none : ℤ)))) := by
  rw [allocatedPrincipalResidue_partition B U basis S q r hcell]
  simp only [principalAxisRestrict_join_left, principalAxisRestrict_join_right]
  congr 1
  funext u
  exact allocatedActivePrincipalResidueLaw_integer_mean B U basis S q r hcell hq hsize (f u)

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
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "AB" => (fun a : Active => B (Subtype.val a))
local notation "Ah" => (fun a : Active => layerSamplerDegree I n (Subtype.val a))
local notation "AI" => PrincipalTupleIndex AB Ah
local notation "L" => principalAxisLength (fun a => ¬short a) (allocatedPrincipalSides B U basis S)
local notation "hL" => (fun j : AI => allocatedPrincipalSides_pos B U basis S (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

theorem allocatedActive_affine_residue_comparison
    {Y : Type*} (q : ℕ) [NeZero q] (origin stride : AI → ℤ)
    (F : (AI → ZMod q) → Y) (f : Y → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) :
    ‖(principalTupleWeights (α := Empty) AB Ah L hL).complexMean
        (fun x => f (F (fun i => ((origin i + stride i * (x i none : ℤ) : ℤ) : ZMod q)))) -
      (FiniteProbabilityWeights.uniform (AI → ZMod q)).complexMean
        (fun r => f (F (fun i => (origin i : ZMod q) + (stride i : ZMod q) * r i)))‖ ≤
      4 * Fintype.card AI * ((q : ℝ) / S.value) := by
  classical
  have he := originalActiveCube_affine_residue_complexMean_error L hL q origin stride F f hf
  have hs : (∑ i : AI, (q : ℝ) / L i) = Fintype.card AI * ((q : ℝ) / S.value) := by
    simp only [allocatedActivePrincipalResidue_length B U basis S, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hs] at he
  exact he.trans_eq (by ring)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedOriginalSampleFullResidueRiemann
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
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

theorem allocatedOriginalSampleForecastDensity_full_residue_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hS : 2 ≤ S.value)
    (q : ℕ) (hq : 0 < q) (residue : Input → Option Empty → ZMod q)
    (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    {Out : Type*} (poly : Out → MvPolynomial Input ℤ)
    (φ : (Out → ZMod q) → (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℂ)
    {Kφ : ℝ≥0} (hφ : ∀ r, LipschitzWith Kφ (φ r))
    (hφone : ∀ r y, ‖φ r y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    let outres := fun o => MvPolynomial.eval₂ (Int.castRingHom (ZMod q))
      (fun j => residue j none) (poly o)
    ‖(∫ z, (principalResidueWeights activeB activeDegree (fun _ => S.value)
        (fun _ => S.positive) q hq residue
        (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize)).complexMean
        (fun v => φ (fun o => ((MvPolynomial.eval (fun j => (v j none : ℤ)) (poly o) : ℤ) : ZMod q)) (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ outres y ∂realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
        B U basis S s root D hp hW hL hB lower width sample)‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) := by
  classical
  intro lower width K outres
  have he := allocatedOriginalSampleForecastDensity_polynomial_residue_riemann
    B U basis hR hσ S s root D hp hW hL hB hroot sample hs
    (fun _ => 1) (fun _ => S.value) (fun _ => 0)
    (fun _ => Nat.zero_lt_one) (fun _ => hS) (δ := 1) zero_lt_one
    (fun _ => fullIntervalProgression_subset S.value)
    (fun _ => by simp only [Nat.cast_one, fullIntervalProgression_card, one_mul, le_refl])
    q hq residue (fun _ => hsize) (fun _ => hsmall)
    (ε := 1 / S.value) (by positivity) (fun _ => by simp only [Nat.cast_one, le_refl])
    poly φ hφ hφone
  dsimp only at he
  rw [containedProgressionResidueLaw_fullInterval] at he
  simpa only [Int.cast_zero, Nat.cast_one, zero_add, one_mul, zero_div,
    lower, width, K, outres] using he

theorem allocatedOriginalSampleForecastDensity_full_residue_complex_riemann
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hS : 2 ≤ S.value)
    (q : ℕ) (hq : 0 < q) (residue : Input → Option Empty → ZMod q)
    (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ)) → ℂ)
    {Kφ : ℝ≥0} (hφ : LipschitzWith Kφ φ)
    (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    ‖(∫ z, (principalResidueWeights activeB activeDegree (fun _ => S.value)
        (fun _ => S.positive) q hq residue
        (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize)).complexMean
        (fun v => φ (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∫ y, φ y ∂realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
        B U basis S s root D hp hW hL hB lower width sample)‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) := by
  exact allocatedOriginalSampleForecastDensity_full_residue_riemann
    B U basis hR hσ S s root D hp hW hL hB hroot sample hs hS q hq residue hsize hsmall
    (fun e : Empty => e.elim) (fun _ => φ) (fun _ => hφ) (fun _ => hφone)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedKernelCanonicalResidueComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)
local notation "slope" => (S.value : ℝ) / (1 + budget)
local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)

omit [DecidableEq G] in

theorem allocatedKernelSlowExpectation_lipschitz
    (φ : Spatial → ℂ) {K : ℝ≥0} (hφ : LipschitzWith K φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    LipschitzWith K (canonicalKernelSlowExpectation (G := G) slope φ) := by
  apply (canonicalKernelSlowExpectation_lipschitz slope φ hφ hbound).weaken
  apply NNReal.coe_le_coe.mp
  change (K : ℝ) * ((Fintype.card G : ℝ) * |slope|) ≤ (K : ℝ)
  exact (mul_le_mul_of_nonneg_left (allocatedKernelSlowBudget_abs_le_one B U basis S)
    K.coe_nonneg).trans_eq (mul_one (K : ℝ))

theorem allocatedKernel_canonical_residue_comparison
    (s : Empty ↪ G) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (G → ZMod q) → Spatial → ℂ) {K : ℝ≥0}
    (hφ : ∀ r, LipschitzWith K (φ r)) (hbound : ∀ r y, ‖φ r y‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)).complexMean
        (fun x => ∫ y, φ (fun g => ((x g none : ℤ) : ZMod q)) y
          ∂canonicalZeroSpatialLaw s (fun g => (x g none : ℤ))
            (scalarCubeDifferenceMatrix x) budget (S.value : ℝ)) -
      𝔼 r : G → ZMod q, ∫ z, canonicalKernelSlowExpectation slope (φ r)
        (fun g => z g none) ∂scalarCubeProductMeasure G Empty‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + K)) *
        (Fintype.card G * ((q : ℝ) / S.value)) := by
  classical
  let F := fun (r : G → ZMod q) (z : G → Option Empty → ℝ) =>
    canonicalKernelSlowExpectation slope (φ r) (fun g => z g none)
  have hproject : LipschitzWith 1 (fun z : G → Option Empty → ℝ => fun g => z g none) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro g
    exact (dist_le_pi_dist (z g) (w g) none).trans (dist_le_pi_dist z w g)
  have hF (r : G → ZMod q) : LipschitzWith K (F r) := by
    simpa only [mul_one, Function.comp_def, F] using
      (allocatedKernelSlowExpectation_lipschitz B U basis S (φ r) (hφ r) (hbound r)).comp hproject
  have he := originalKernel_residue_slow_quadrature S.value q S.positive (NeZero.pos q)
    hsize (by simpa only [Measure.real, scalarCubeDomain_empty_volume, ENNReal.toReal_one]
      using hsmall) F hF
      (fun r z => canonicalKernelSlowExpectation_norm_le slope (φ r) (hbound r) _)
  have hid (x : G → IntegerScalarCubeBox Empty S.value) :
      F (fun g => ((x g none : ℤ) : ZMod q)) (fun g i => (x g i : ℝ) / S.value) =
        ∫ y, φ (fun g => ((x g none : ℤ) : ZMod q)) y
          ∂canonicalZeroSpatialLaw s (fun g => (x g none : ℤ))
            (scalarCubeDifferenceMatrix x) budget (S.value : ℝ) :=
    canonicalKernelSlowExpectation_eq s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x)
      budget S.value S.value (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0))
      (by exact_mod_cast S.positive.ne') _ (hφ _).continuous.measurable
  simp_rw [hid] at he
  simpa only [F, Measure.real, scalarCubeDomain_empty_volume, ENNReal.toReal_one, div_one] using he

theorem allocatedKernel_canonical_residue_unitBox_comparison
    (s : Empty ↪ G) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (G → ZMod q) → Spatial → ℂ) {K : ℝ≥0}
    (hφ : ∀ r, LipschitzWith K (φ r)) (hbound : ∀ r y, ‖φ r y‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)).complexMean
        (fun x => ∫ y, φ (fun g => ((x g none : ℤ) : ZMod q)) y
          ∂canonicalZeroSpatialLaw s (fun g => (x g none : ℤ))
            (scalarCubeDifferenceMatrix x) budget (S.value : ℝ)) -
      𝔼 r : G → ZMod q, ∫ t, canonicalKernelSlowExpectation slope (φ r) t
        ∂unitBoxMeasure G‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + K)) *
        (Fintype.card G * ((q : ℝ) / S.value)) := by
  have hid (r : G → ZMod q) :
      (∫ z, canonicalKernelSlowExpectation slope (φ r) (fun g => z g none)
        ∂scalarCubeProductMeasure G Empty) =
        ∫ t, canonicalKernelSlowExpectation slope (φ r) t ∂unitBoxMeasure G := by
    rw [← scalarCubeProductMeasure_empty_map G]
    exact (integral_map (by fun_prop : Measurable (fun z : G → Option Empty → ℝ => fun g => z g none)).aemeasurable
      (allocatedKernelSlowExpectation_lipschitz B U basis S (φ r) (hφ r) (hbound r)).continuous.measurable.aestronglyMeasurable).symm
  simpa only [hid] using
    allocatedKernel_canonical_residue_comparison B U basis S s q hsize hsmall φ hφ hbound

theorem allocatedKernel_canonical_mean_riemann
    (s : Empty ↪ G)
    (hsmall : scalarCubeGridBoundaryConstant Empty * (1 / (S.value : ℝ)) < 1)
    (φ : Spatial → ℂ) {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)).complexMean
        (fun x => ∫ y, φ y ∂canonicalZeroSpatialLaw s (fun g => (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) budget (S.value : ℝ)) -
      ∫ t, canonicalKernelSlowExpectation slope φ t ∂unitBoxMeasure G‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + K)) *
        (Fintype.card G * (1 / (S.value : ℝ))) := by
  simpa only [Nat.cast_one, Finset.expect_const, Finset.univ_nonempty, ite_true] using
    allocatedKernel_canonical_residue_unitBox_comparison B U basis S s 1 S.positive
      (by simpa only [Nat.cast_one] using hsmall) (fun _ => φ) (fun _ => hφ) (fun _ => hbound)

theorem allocatedKernel_canonical_residue_decoupling
    (s : Empty ↪ G) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (G → ZMod q) → Spatial → ℂ) {K : ℝ≥0}
    (hφ : ∀ r, LipschitzWith K (φ r)) (hbound : ∀ r y, ‖φ r y‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)).complexMean
        (fun x => ∫ y, φ (fun g => ((x g none : ℤ) : ZMod q)) y
          ∂canonicalZeroSpatialLaw s (fun g => (x g none : ℤ))
            (scalarCubeDifferenceMatrix x) budget (S.value : ℝ)) -
      𝔼 r : G → ZMod q,
        (FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)).complexMean
          (fun x => ∫ y, φ r y ∂canonicalZeroSpatialLaw s (fun g => (x g none : ℤ))
            (scalarCubeDifferenceMatrix x) budget (S.value : ℝ))‖ ≤
      2 * ((1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + K)) *
        (Fintype.card G * ((q : ℝ) / S.value))) := by
  classical
  let law := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
  let C : ℝ := 1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + K)
  let E : ℝ := C * (Fintype.card G * ((q : ℝ) / S.value))
  let ref := fun r : G → ZMod q =>
    ∫ t, canonicalKernelSlowExpectation slope (φ r) t ∂unitBoxMeasure G
  let original := fun r : G → ZMod q => law.complexMean
    (fun x => ∫ y, φ r y ∂canonicalZeroSpatialLaw s (fun g => (x g none : ℤ))
      (scalarCubeDifferenceMatrix x) budget (S.value : ℝ))
  have hratio : 1 / (S.value : ℝ) ≤ (q : ℝ) / S.value :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ q from NeZero.one_le)) (Nat.cast_nonneg _)
  have hC : 0 ≤ C := by
    have hc := (scalarCubeGridBoundaryConstant_pos Empty).le
    dsimp only [C]
    positivity
  have hsmallOne : scalarCubeGridBoundaryConstant Empty * (1 / (S.value : ℝ)) < 1 :=
    (mul_le_mul_of_nonneg_left hratio (scalarCubeGridBoundaryConstant_pos Empty).le).trans_lt hsmall
  have hsingle (r : G → ZMod q) : ‖ref r - original r‖ ≤ E := by
    rw [norm_sub_rev]
    exact (allocatedKernel_canonical_mean_riemann B U basis S s hsmallOne (φ r) (hφ r)
      (hbound r)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)) hC)
  have havg : ‖(𝔼 r : G → ZMod q, ref r) - 𝔼 r : G → ZMod q, original r‖ ≤ E := by
    rw [← Finset.expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact (Finset.expect_le_expect (fun r _ => hsingle r)).trans_eq (by simp)
  have hjoint := allocatedKernel_canonical_residue_unitBox_comparison
    B U basis S s q hsize hsmall φ hφ hbound
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hjoint havg)).trans_eq (by change E + E = 2 * E; ring)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedOriginalSampleConditionalForecastComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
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

local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty sides
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))

theorem allocatedOriginalSample_conditional_forecast_comparison
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hS : 2 ≤ S.value)
    (q : ℕ) (hq : 0 < q) (residue : FullInput → Option Empty → ZMod q)
    (hcell : 0 < (principalTupleWeights (α := Empty) B degree sides hSides).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = residue)))
    (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : ShortTuple → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ u, LipschitzWith Kφ (φ u)) (hφone : ∀ u y, ‖φ u y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    ‖(∫ z, ((principalTupleWeights (α := Empty) B degree sides hSides).condition
        (Finset.univ.filter (fun y => principalResidueLabel q y = residue)) hcell).complexMean
        (fun v => φ (principalAxisRestrict short v)
          (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
            sample (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      (allocatedShortPrincipalResidueLaw B U basis S q residue hcell).complexMean
        (fun u => ∫ y, φ u y ∂realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
          B U basis S s root D hp hW hL hB lower width sample))‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) := by
  classical
  intro lower width K
  let μ := canonicalZeroSpatialLaw (X := X) s root D W L
  let := canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  let pA := principalResidueWeights activeB activeDegree (fun _ => S.value)
    (fun _ => S.positive) q hq (fun j => residue ⟨j.1.val, j.2⟩)
    (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize)
  let pShort := allocatedShortPrincipalResidueLaw B U basis S q residue hcell
  let F := allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1) sample
  let f := fun (z : (Σ _ : X, Unit ⊕ Empty) → ℝ) (u : ShortTuple)
    (v : PrincipalIntegerTuples activeB activeDegree Empty (fun _ => S.value)) =>
      φ u (z, F (fun j => (v j none : ℝ) / S.value))
  have hint (u : ShortTuple) : Integrable (fun z => pA.complexMean (f z u)) μ := by
    apply pA.complexMean_integrable
    intro v
    have hm : Measurable (fun z => f z u v) :=
      (hφ u).continuous.measurable.comp (measurable_id.prodMk measurable_const)
    exact ⟨hm.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun z => hφone u _))⟩
  have hpart (z : (Σ _ : X, Unit ⊕ Empty) → ℝ) :=
    allocatedPrincipalResidue_integer_partition B U basis S q residue hcell hq hsize
      (fun u v => φ u (z, F (fun j => (v j : ℝ) / S.value)))
  have heq : (∫ z, ((principalTupleWeights (α := Empty) B degree sides hSides).condition
        (Finset.univ.filter (fun y => principalResidueLabel q y = residue)) hcell).complexMean
        (fun v => φ (principalAxisRestrict short v)
          (z, F (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value))) ∂μ) =
      pShort.complexMean (fun u => ∫ z, pA.complexMean (f z u) ∂μ) := by
    calc
      _ = ∫ z, pShort.complexMean (fun u => pA.complexMean (f z u)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hpart)
      _ = _ := pShort.integral_complexMean μ _ hint
  rw [heq]
  apply (pShort.norm_complexMean_sub_le _ _ (fun _ =>
    2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
      ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value))) ?_).trans_eq
    (pShort.mean_const _)
  intro u _
  exact allocatedOriginalSampleForecastDensity_full_residue_complex_riemann
    B U basis hR hσ S s root D hp hW hL hB hroot sample hs hS q hq
    (fun j => residue ⟨j.1.val, j.2⟩) hsize hsmall (φ u) (hφ u) (hφone u)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedKernelForecastSourceDecoupling
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => (Spatial × (Output → ℝ))
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

variable (lower width : ∀ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

omit [DecidableEq G] in

theorem allocatedOriginalSampleForecastPartial_lipschitz
    (sample : Sample) (φ : Domain → ℂ) {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    LipschitzWith K (fun z : Spatial =>
      ∫ v, φ (z, allocatedOriginalSampleLiftMap B U basis S lower width sample v)
        ∂unitBoxMeasure Input) := by
  let F := allocatedOriginalSampleLiftMap B U basis S lower width sample
  have hi (z : Spatial) : Integrable (fun v => φ (z, F v)) (unitBoxMeasure Input) :=
    ⟨(hφ.continuous.measurable.comp (measurable_const.prodMk
      (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun v => hbound _))⟩
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm, ← integral_sub (hi z) (hi w)]
  have hb : ∀ᵐ v ∂unitBoxMeasure Input,
      ‖φ (z, F v) - φ (w, F v)‖ ≤ (K : ℝ) * dist z w := by
    apply Filter.Eventually.of_forall
    intro v
    have hd := hφ.dist_le_mul (z, F v) (w, F v)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hd
    simpa only [dist_eq_norm] using hd
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

theorem allocatedKernel_forecastSource_residue_decoupling
    (s : Empty ↪ G) (sample : Sample)
    (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (G → ZMod q) → Domain → ℂ) {K : ℝ≥0}
    (hφ : ∀ r, LipschitzWith K (φ r)) (hbound : ∀ r y, ‖φ r y‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)).complexMean
        (fun x => ∫ y, φ (fun g => ((x g none : ℤ) : ZMod q)) y
          ∂allocatedOriginalSampleForecastSource (X := X) (W := budget) (L := (S.value : ℝ))
            B U basis S s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x)
            lower width sample) -
      𝔼 r : G → ZMod q,
        (FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)).complexMean
          (fun x => ∫ y, φ r y
            ∂allocatedOriginalSampleForecastSource (X := X) (W := budget) (L := (S.value : ℝ))
              B U basis S s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x)
              lower width sample)‖ ≤
      2 * ((1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + K)) *
        (Fintype.card G * ((q : ℝ) / S.value))) := by
  classical
  let Ψ := fun (r : G → ZMod q) (z : Spatial) =>
    ∫ v, φ r (z, allocatedOriginalSampleLiftMap B U basis S lower width sample v)
      ∂unitBoxMeasure Input
  have hΨ (r : G → ZMod q) : LipschitzWith K (Ψ r) :=
    allocatedOriginalSampleForecastPartial_lipschitz B U basis S lower width sample
      (φ r) (hφ r) (hbound r)
  have hb (r : G → ZMod q) (z : Spatial) : ‖Ψ r z‖ ≤ 1 :=
    allocatedOriginalSampleForecastPartial_norm_le B U basis S lower width sample
      (φ r) (hbound r) z
  have hid (x : G → IntegerScalarCubeBox Empty S.value) (r : G → ZMod q) :
      (∫ y, φ r y
        ∂allocatedOriginalSampleForecastSource (X := X) (W := budget) (L := (S.value : ℝ))
          B U basis S s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x)
          lower width sample) =
        ∫ z, Ψ r z ∂canonicalZeroSpatialLaw s (fun g => (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) budget (S.value : ℝ) := by
    have hp : (selectedSpatialPivot (fun g => (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) s).det ≠ 0 := by
      simp only [selectedSpatialPivot, rootDifferenceMatrix_det, Matrix.det_isEmpty, ne_eq,
        Int.one_ne_zero, not_false_eq_true]
    exact allocatedOriginalSampleForecastSource_integral B U basis S lower width
      s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x) hp
      (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0))
      (by exact_mod_cast S.positive : (0 : ℝ) < S.value)
      sample (φ r) (hφ r).continuous.measurable (hbound r)
  simp_rw [hid]
  exact allocatedKernel_canonical_residue_decoupling B U basis S s q hsize hsmall Ψ hΨ hb

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedOriginalBoxInputs
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (hx : ∀ g, (integerScalarCubeWeights (Fin dim) S.value S.positive).weight (x g) ≠ 0)
variable (X : Type*) [Fintype X] [DecidableEq X] (stride : X → ℕ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (N : X → ℕ) (hN : ∀ a, 0 < N a)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (hξ1 : ξ ≤ 1) (hτ1 : τ ≤ 1 / 2) (hsize : ∀ a, 4 ≤ τ * (N a : ℝ))
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox N (spatialTrimMargin τ N))
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
local notation "hwidths" => narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (test : Finset (Fin dim) → (X → ℝ) → ℂ) (Z : ℝ)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

omit [DecidableEq G] in
include hx hξ1 hτ1 hsize hbudget hbase in
theorem allocatedOriginalTupleSource_box_extension :
    allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ base cells hmass
        (physicalCubeSiteTest (fun s => integerBoxTestExtension N (test s))) Z poly hmem =
      allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ base cells hmass
        (physicalCubeSiteTest test) Z poly hmem := by
  dsimp only [allocatedOriginalTupleSource]
  apply congrArg (fun z : ℂ => z / (Z : ℂ))
  apply (whole).complexMean_congr_support
  intro y hy
  apply tsum_congr
  intro z
  by_cases hz : z ∈ rectangularWeightIndices 0 widths 1
  · have heq := allocatedPhysicalCube_supported_testExtension B U b S (fun _ => 0) x y
      hx hy hbudget hτ hξ1 N hN hτ1 hsize test (⟨base, hbase⟩, ⟨z, hz⟩)
    rw [heq]
  · simp only [selectedResidueSmoothPMF_toReal,
      selectedResidueSmoothWeight_zero_off stride cells widths hwidths z hz,
      zero_div, Complex.ofReal_zero, zero_mul]

include hξ1 hτ1 hsize hbudget in
theorem allocatedOriginalTupleSource_box_extension_kernel_mean
    (kernelLaw : FiniteProbabilityWeights (G → IntegerScalarCubeBox (Fin dim) S.value))
    (hkernel : ∀ x, kernelLaw.weight x ≠ 0 →
      ∀ g, (integerScalarCubeWeights (Fin dim) S.value S.positive).weight (x g) ≠ 0)
    (bases : Finset (X → ℤ))
    (hbases : ∀ base ∈ bases, base ∈ trimmedIntegerBox N (spatialTrimMargin τ N)) :
    kernelLaw.complexMean (fun x => 𝔼 base ∈ bases,
      allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ base cells hmass
        (physicalCubeSiteTest (fun s => integerBoxTestExtension N (test s))) Z poly hmem) =
      kernelLaw.complexMean (fun x => 𝔼 base ∈ bases,
        allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ base cells hmass
          (physicalCubeSiteTest test) Z poly hmem) := by
  apply kernelLaw.complexMean_congr_support
  intro x hx
  apply Finset.expect_congr rfl
  intro base hbase
  exact allocatedOriginalTupleSource_box_extension B U b hR hσ S x (hkernel x hx) X stride hb o
    N hN hW hτ hξ hξ1 hτ1 hsize hbudget base (hbases base hbase) cells hmass test Z poly hmem

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastOriginalSampleUniformBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def forecastOriginalSmoothBudget (m : ℕ) (P : ℝ) : ℝ :=
  (10 * (m : ℝ) + 30) * (P + 1) ^ 2

theorem forecastOriginalSmoothBudget_bounds (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    let Q := ((m : ℝ) + 2) * P + 4 * m + 8
    0 ≤ forecastOriginalSmoothBudget m P ∧
      P * (2 * P + 1) + P * (Q + 1) + 1 ≤ forecastOriginalSmoothBudget m P ∧
      2 * P * (2 * P + 1) + 2 * P * (Q + 1) + 2 * P + (4 * P + 2) +
        2 * Q + 2 ≤ forecastOriginalSmoothBudget m P := by
  intro Q
  refine ⟨?_, ?_, ?_⟩
  · unfold forecastOriginalSmoothBudget
    positivity
  · apply sub_nonneg.mp
    have he : forecastOriginalSmoothBudget m P -
        (P * (2 * P + 1) + P * (Q + 1) + 1) =
        (9 * (m : ℝ) + 26) * P ^ 2 + (16 * m + 50) * P + (10 * m + 29) := by
      unfold forecastOriginalSmoothBudget Q
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : forecastOriginalSmoothBudget m P -
        (2 * P * (2 * P + 1) + 2 * P * (Q + 1) + 2 * P + (4 * P + 2) + 2 * Q + 2) =
        (8 * (m : ℝ) + 22) * P ^ 2 + (10 * m + 30) * P + (2 * m + 10) := by
      unfold forecastOriginalSmoothBudget Q
      ring
    rw [he]
    positivity

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem allocatedForecastAllAxisRowCap_le_exp {P δ : ℝ}
    (hP : 1 ≤ P) (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    (hδ : 0 < δ) (hδinv : δ⁻¹ ≤ Real.exp P) (a : LayerSamplerAxis I n) :
    (allocatedForecastAllAxisRowCap B hδ a : ℝ) ≤
      Real.exp (((m : ℝ) + 2) * P + 4 * m + 8) := by
  let q := Fintype.card {k : Fin (layerSamplerDegree I n a) //
    k ≠ ⟨0, Nat.zero_lt_succ _⟩}
  have hq : q ≤ m := calc
    _ ≤ Fintype.card (Fin (layerSamplerDegree I n a)) := Fintype.card_subtype_le _
    _ = a.1.val + 1 := Fintype.card_fin _
    _ ≤ m := Nat.succ_le_of_lt a.1.isLt
  have hqR : (q : ℝ) ≤ m := by exact_mod_cast hq
  have hp : 0 ≤ P := zero_le_one.trans hP
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hprincipal : (unitProfilePrincipalLowerBound B)⁻¹ ≤ Real.exp (P + 8) := by
    calc
      _ = 8 * ((∑ a, (Fintype.card (B a) : ℝ)) + 1) := by
        simp only [unitProfilePrincipalLowerBound, one_div, inv_inv, Nat.cast_sum]
      _ ≤ 8 * Real.exp P :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp P]) (by norm_num)
      _ ≤ Real.exp 8 * Real.exp P := mul_le_mul_of_nonneg_right h8 (Real.exp_nonneg _)
      _ = Real.exp (P + 8) := by rw [← Real.exp_add, add_comm]
  change (unitProfilePrincipalLowerBound B * δ ^ (q + 1))⁻¹ * 4 ^ q ≤ _
  rw [mul_inv_rev, ← inv_pow]
  calc
    _ ≤ ((Real.exp P) ^ (q + 1) * Real.exp (P + 8)) * (Real.exp 4) ^ q := by
      gcongr
      exact inv_nonneg.mpr (unitProfilePrincipalLowerBound_pos B).le
    _ = Real.exp (((q : ℝ) + 1) * P + (P + 8) + q * 4) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hqR hp]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem allocatedForecastAllAxisLift_budget
    {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {P δ : ℝ} (hP : 1 ≤ P) (hδ : 0 < δ) (hδinv : δ⁻¹ ≤ Real.exp P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P) :
    let Q := ((m : ℝ) + 2) * P + 4 * m + 8
    let E := P * (Q + 1)
    (allocatedForecastAllAxisLiftCap B hδ : ℝ) ≤ Real.exp E ∧
      (allocatedForecastAllAxisLiftLip B hδ : ℝ) ≤ Real.exp (E + P + 2 * Q + 1) := by
  intro Q E
  let A := allocatedForecastAllAxisRowCap B hδ
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hrow (a : LayerSamplerAxis I n) : (A a : ℝ) ≤ Real.exp Q :=
    allocatedForecastAllAxisRowCap_le_exp B hP hblocks hδ hδinv a
  have hA : (allocatedForecastAllAxisLiftCap B hδ : ℝ) ≤ Real.exp E := by
    change ((∏ a, (A a + 1 : ℝ≥0) : ℝ≥0) : ℝ) ≤ _
    rw [NNReal.coe_prod]
    calc
      _ ≤ ∏ _a : LayerSamplerAxis I n, Real.exp (Q + 1) := by
        apply Finset.prod_le_prod₀
        · intro a _
          positivity
        · intro a _
          simpa only [NNReal.coe_add, NNReal.coe_one, add_comm] using
            one_add_le_exp_succ hQ (hrow a)
      _ = (Real.exp (Q + 1)) ^ Fintype.card (LayerSamplerAxis I n) := by simp
      _ ≤ Real.exp E :=
        pow_le_exp_mul_of_le_exp (Real.exp_nonneg _) le_rfl (by positivity) _ haxes
  have hcount : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ Real.exp P :=
    haxes.trans (by linarith [Real.add_one_le_exp P])
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum : ((∑ a, A a * (2 * A a) : ℝ≥0) : ℝ) ≤ Real.exp (P + (2 * Q + 1)) := by
    rw [NNReal.coe_sum]
    calc
      _ ≤ ∑ _a : LayerSamplerAxis I n, Real.exp (2 * Q + 1) := by
        apply Finset.sum_le_sum
        intro a _
        push_cast
        calc
          _ ≤ Real.exp Q * (Real.exp 1 * Real.exp Q) := by
            gcongr
            exact hrow a
            exact hrow a
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = (Fintype.card (LayerSamplerAxis I n) : ℝ) * Real.exp (2 * Q + 1) := by simp
      _ ≤ Real.exp P * Real.exp (2 * Q + 1) :=
        mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  refine ⟨hA, ?_⟩
  rw [allocatedForecastAllAxisLiftLip, NNReal.coe_mul]
  calc
    _ ≤ Real.exp E * Real.exp (P + (2 * Q + 1)) :=
      mul_le_mul hA hsum (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

private theorem forecastEmptySpatial_budget {Z : Type*} [Fintype Z]
    (s : Empty ↪ Z) {P : ℝ} (hP : 0 ≤ P) (hZ : (Fintype.card Z : ℝ) ≤ P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    ((Real.toNNReal (anisotropicSpatialDensityCap s 1) + 1 : ℝ≥0) : ℝ) ≤ Real.exp (2 * P + 1) ∧
      (Real.toNNReal (anisotropicSpatialDensityLip s 1) : ℝ) ≤ Real.exp (4 * P + 2) := by
  have hfree : (Fintype.card (UnselectedColumn s) : ℝ) ≤ P := by
    have hc := selectedColumn_card s
    exact (Nat.cast_le.mpr (show Fintype.card (UnselectedColumn s) ≤ Fintype.card Z by omega)).trans hZ
  have hinv : physicalSpatialInverseBound Empty 1 = 1 := by
    norm_num [physicalSpatialInverseBound]
  have hcap : anisotropicSpatialDensityCap s 1 ≤ Real.exp (2 * P) := by
    have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hh := pow_le_exp_mul_of_le_exp (by norm_num : (0 : ℝ) ≤ 2) htwo
      (by norm_num : (0 : ℝ) ≤ 2) (Fintype.card (UnselectedColumn s)) hfree
    simpa [anisotropicSpatialDensityCap, hinv, mul_comm P 2] using hh
  have hcount : (Fintype.card (UnselectedColumn s) : ℝ) + 1 ≤ Real.exp (P + 1) := by
    calc
      _ ≤ P + 1 := by linarith
      _ ≤ Real.exp (P + 1) := by linarith [Real.add_one_le_exp (P + 1)]
  have hlip : anisotropicSpatialDensityLip s 1 ≤ Real.exp (4 * P + 2) := by
    simp only [anisotropicSpatialDensityLip, hinv, mul_one,
      Fintype.card_sum, Fintype.card_unit, Fintype.card_empty, Nat.add_zero, Nat.cast_one]
    calc
      _ ≤ Real.exp (2 * P) * (Real.exp (P + 1) * Real.exp P) := by
        gcongr
      _ = Real.exp (4 * P + 1) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  constructor
  · simpa only [NNReal.coe_add, NNReal.coe_one, add_comm] using
      one_add_le_exp_succ (by positivity : 0 ≤ 2 * P) (coe_toNNReal_le_exp hcap)
  · exact coe_toNNReal_le_exp hlip

def forecastOriginalSmoothCapLog (P Q : ℝ) : ℝ :=
  P * (2 * P + 1) + P * (Q + 1) + 1

def forecastOriginalSmoothLipLog (P Q : ℝ) : ℝ :=
  2 * P * (2 * P + 1) + 2 * P * (Q + 1) + 2 * P + (4 * P + 2) + 2 * Q + 2

private theorem forecastAllAxis_budget
    {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {X Z : Type*} [Fintype X] [Fintype Z] (s : Empty ↪ Z)
    {P Q δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hδ : 0 < δ)
    (hX : (Fintype.card X : ℝ) ≤ P) (hZ : (Fintype.card Z : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hrow : ∀ a, (allocatedForecastAllAxisRowCap B hδ a : ℝ) ≤ Real.exp Q) :
    (allocatedForecastAllAxisCap (X := X) B hδ s : ℝ) + 1 ≤
        Real.exp (forecastOriginalSmoothCapLog P Q) ∧
      (allocatedForecastAllAxisLip (X := X) B hδ s : ℝ) ≤
        Real.exp (forecastOriginalSmoothLipLog P Q) := by
  let C := Real.toNNReal (anisotropicSpatialDensityCap s 1) + 1
  let K := Real.toNNReal (anisotropicSpatialDensityLip s 1)
  let A := allocatedForecastAllAxisRowCap B hδ
  let E := P * (Q + 1)
  let F := P * (2 * P + 1)
  have hs := forecastEmptySpatial_budget s hP hZ hprofile
  have hC : ((C ^ Fintype.card X : ℝ≥0) : ℝ) ≤ Real.exp F := by
    rw [NNReal.coe_pow]
    exact pow_le_exp_mul_of_le_exp C.coe_nonneg hs.1 (by positivity) _ hX
  have hK : (K : ℝ) ≤ Real.exp (4 * P + 2) := hs.2
  have hA : (allocatedForecastAllAxisLiftCap B hδ : ℝ) ≤ Real.exp E := by
    change ((∏ a, (A a + 1 : ℝ≥0) : ℝ≥0) : ℝ) ≤ _
    rw [NNReal.coe_prod]
    calc
      _ ≤ ∏ _a : LayerSamplerAxis I n, Real.exp (Q + 1) := by
        apply Finset.prod_le_prod₀
        · intro a _; positivity
        · intro a _
          simpa only [NNReal.coe_add, NNReal.coe_one, add_comm] using
            one_add_le_exp_succ hQ (hrow a)
      _ = (Real.exp (Q + 1)) ^ Fintype.card (LayerSamplerAxis I n) := by simp
      _ ≤ Real.exp E := pow_le_exp_mul_of_le_exp (Real.exp_nonneg _) le_rfl (by positivity) _ haxes
  have hcount (d : ℕ) (hd : (d : ℝ) ≤ P) : (d : ℝ) ≤ Real.exp P :=
    hd.trans (by linarith [Real.add_one_le_exp P])
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum : (∑ a, A a * (2 * A a) : ℝ≥0) ≤ Real.exp (P + (2 * Q + 1)) := by
    rw [NNReal.coe_sum]
    calc
      _ ≤ ∑ _a : LayerSamplerAxis I n, Real.exp (2 * Q + 1) := by
        apply Finset.sum_le_sum
        intro a _
        push_cast
        calc
          _ ≤ Real.exp Q * (Real.exp 1 * Real.exp Q) := by gcongr; exact hrow a; exact hrow a
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = (Fintype.card (LayerSamplerAxis I n) : ℝ) * Real.exp (2 * Q + 1) := by simp
      _ ≤ Real.exp P * Real.exp (2 * Q + 1) := mul_le_mul_of_nonneg_right (hcount _ haxes) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hAlip : (allocatedForecastAllAxisLiftLip B hδ : ℝ) ≤ Real.exp (E + P + 2 * Q + 1) := by
    rw [allocatedForecastAllAxisLiftLip, NNReal.coe_mul]
    calc
      _ ≤ Real.exp E * Real.exp (P + (2 * Q + 1)) := mul_le_mul hA hsum (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hcap : (allocatedForecastAllAxisCap (X := X) B hδ s : ℝ) ≤ Real.exp (F + E) := by
    change ((C ^ Fintype.card X * allocatedForecastAllAxisLiftCap B hδ : ℝ≥0) : ℝ) ≤ _
    rw [NNReal.coe_mul]
    exact (mul_le_mul hC hA (by positivity) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm
  constructor
  · have hh := one_add_le_exp_succ (by dsimp [E, F]; positivity) hcap
    rw [add_comm 1] at hh
    exact hh
  · have hfirst : (allocatedForecastAllAxisLiftCap B hδ : ℝ) *
        ((Fintype.card X : ℝ) * K * (C ^ Fintype.card X : ℝ≥0)) ≤
          Real.exp (E + P + (4 * P + 2) + F) := by
      calc
        _ ≤ Real.exp E * (Real.exp P * Real.exp (4 * P + 2) * Real.exp F) := by
          gcongr
          exact hcount _ hX
        _ = _ := by simp only [← Real.exp_add]; congr 1; ring
    have hsecond : ((C ^ Fintype.card X : ℝ≥0) : ℝ) *
        allocatedForecastAllAxisLiftLip B hδ ≤ Real.exp (F + E + P + 2 * Q + 1) := by
      calc
        _ ≤ Real.exp F * Real.exp (E + P + 2 * Q + 1) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hh := add_le_exp_add_one (by dsimp [E, F]; positivity)
      (by dsimp [E, F]; positivity) hfirst hsecond
    change _ ≤ _ at hh
    convert hh using 1
    · simp only [allocatedForecastAllAxisLip, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, C, K]
    · congr 1
      dsimp [forecastOriginalSmoothLipLog, E, F]
      ring

theorem allocatedOriginalForecast_uniform_budget
    {m : ℕ} {G X Z : Type*} [Fintype G] [Fintype X] [Fintype Z]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (s : Empty ↪ Z) {P δ : ℝ} (hP : 1 ≤ P) (hδ : 0 < δ)
    (hδinv : δ⁻¹ ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ P) (hZ : (Fintype.card Z : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    let Q := ((m : ℝ) + 2) * P + 4 * m + 8
    (allocatedOriginalForecastCap (X := X) B U basis S s hδ : ℝ) + 1 ≤
        Real.exp (forecastOriginalSmoothCapLog P Q) ∧
      (allocatedOriginalForecastLip (X := X) B U basis S s hδ : ℝ) ≤
        Real.exp (forecastOriginalSmoothLipLog P Q) := by
  intro Q
  have hP0 : 0 ≤ P := le_trans zero_le_one hP
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hh := forecastAllAxis_budget (X := X) B s hP0 hQ hδ hX hZ haxes hprofile
    (allocatedForecastAllAxisRowCap_le_exp B hP hblocks hδ hδinv)
  constructor
  · have hc : (allocatedOriginalForecastCap (X := X) B U basis S s hδ : ℝ) ≤
        allocatedForecastAllAxisCap (X := X) B hδ s :=
      NNReal.coe_le_coe.mpr (allocatedOriginalForecastCap_le_allAxis (X := X) B hδ s U basis S)
    linarith [hh.1]
  · exact (NNReal.coe_le_coe.mpr (allocatedOriginalForecastLip_le_allAxis (X := X)
      B hδ s U basis S)).trans hh.2

theorem allocatedOriginalForecast_common_budget
    {m : ℕ} {G X Z : Type*} [Fintype G] [Fintype X] [Fintype Z]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (s : Empty ↪ Z) {P δ : ℝ} (hP : 1 ≤ P) (hδ : 0 < δ)
    (hδinv : δ⁻¹ ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ P) (hZ : (Fintype.card Z : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) :
    (allocatedOriginalForecastCap (X := X) B U basis S s hδ : ℝ) + 1 ≤
        Real.exp (forecastOriginalSmoothBudget m P) ∧
      (allocatedOriginalForecastLip (X := X) B U basis S s hδ : ℝ) ≤
        Real.exp (forecastOriginalSmoothBudget m P) := by
  have hh := allocatedOriginalForecast_uniform_budget (X := X) B U basis S s hP hδ
    hδinv hX hZ haxes hblocks hprofile
  have hb := forecastOriginalSmoothBudget_bounds m (zero_le_one.trans hP)
  exact ⟨hh.1.trans (Real.exp_le_exp.mpr hb.2.1),
    hh.2.trans (Real.exp_le_exp.mpr hb.2.2)⟩

end Erdos3.VectorPolynomial

end

end OAI
end

