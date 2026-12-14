import Conjectures.Erdos.ProgressionsPort.G0128
import Conjectures.Erdos.ProgressionsPort.G0136
import Conjectures.Erdos.ProgressionsPort.G0137

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.AllocatedClippedFullGridGlobal
noncomputable section
namespace OAI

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

noncomputable def allocatedFullGridSiteValues
    (z : AllocatedFrozenJetRows B U b S (rowTypes)) (s : Finset α) (a : gridAxes) : ℤ :=
  integerBooleanSitesFromRows (rowSets (ig a).1) (allocatedGridIntegerValues B U b S rowSets a (z a)) s

noncomputable def allocatedFullGridSiteApproximation
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : AllocatedFrozenJetRows B U b S (rowTypes)) : ℂ :=
  siteFamilyEval e (allocatedFullGridSiteValues B U b S rowSets z)
    (fun s a => (allocatedFullGridSiteValues B U b S rowSets z s a : ℝ) / axisN a)

noncomputable def allocatedFullGridNaturalVolume : ℝ :=
  ∏ a : gridAxes, (axisN a : ℝ) ^ (rowSets (ig a).1).card

include hR in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype α] [DecidableEq α] in
theorem allocatedFullGridNaturalVolume_pos : 0 < allocatedFullGridNaturalVolume B U b S rowSets :=
  Finset.prod_pos (fun a _ => pow_pos (Nat.cast_pos.mpr (allocatedGridNaturalScale_pos B U b hR S a)) _)

variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

theorem allocatedFullGridSiteApproximation_error
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) {ε : ℝ}
    (he : ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → gridAxes → ℤ),
      (∀ a t, t ∉ rowSets (ig a).1 → booleanCoefficient (fun s => y s a) t = 0) →
      ‖(((∏ a : gridAxes, (axisN a : ℝ) ^ (rowSets (ig a).1).card) *
          (allocatedSupportedPhysicalJointPMF B U b hR hσ S q r hcell ig
            (fun a => rowSets (ig a).1) x (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) -
        siteFamilyEval e y (fun s a => (y s a : ℝ) / axisN a)‖ ≤ ε)
    (x : G → IntegerScalarCubeBox α S.value)
    (z : AllocatedFrozenJetRows B U b S (rowTypes)) :
    ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
        ((∏ a : gridAxes, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell
          a (z a)).toReal : ℝ) : ℂ) - allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ ε := by
  let y := allocatedFullGridSiteValues B U b S rowSets z
  have hc (a : gridAxes) (t : rowSets (ig a).1) :
      booleanCoefficient (fun s => y s a) t.val = allocatedGridIntegerValues B U b S rowSets a (z a) t :=
    integerBooleanSitesFromRows_coefficient_mem _ _ t
  have hy (a : gridAxes) (t : Finset α) (ht : t ∉ rowSets (ig a).1) :
      booleanCoefficient (fun s => y s a) t = 0 := integerBooleanSitesFromRows_coefficient_outside _ _ t ht
  have hmass : (allocatedSupportedPhysicalJointPMF B U b hR hσ S q r hcell ig
      (fun a => rowSets (ig a).1) x (fun a t => booleanCoefficient (fun s => y s a) t)).toReal =
      ∏ a : gridAxes, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell a (z a)).toReal := by
    rw [allocatedSupportedPhysicalGrid_joint_mass B U b hR hσ S q r hcell ig
      (fun a => rowSets (ig a).1) x (allocatedGridIntegerAxis_injective B U b S)
      (allocatedGridIntegerAxis_grid B U b S)]
    apply Finset.prod_congr rfl
    intro a _
    rw [allocatedSupportedGridJetPMF_integer B U b hR hσ S rowSets x q r hcell]
    apply congrArg (fun v : rowSets (ig a).1 → ℤ =>
      (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell
        (ig a).1 (ig a).2 (rowSets (ig a).1) x v).toReal)
    funext t
    exact hc a t
  have h := he x y hy
  rw [hmass, Complex.ofReal_mul] at h
  exact h

theorem exists_allocated_full_grid_site_approximation
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (rowTypes) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hq : 0 < q) (hqv : (q : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E) (hδE : δ⁻¹ ≤ Real.exp E)
    (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (hgamma : ∀ a : gridAxes, principalProfileSize (R (ig a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a).1 (ig a).2)) ≤ 1)
    (hσ1 : ∀ a : gridAxes, σ (ig a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hB : ∀ a : gridAxes, max
      (positiveModerateSpectrumBlockCount (ig a).1.val (rowSets (ig a).1).card
        ((layerTailDegree m + 2) * (rowSets (ig a).1).card))
      (uniformSpectrumBlockCount (ig a).1.val (rowSets (ig a).1).card
        (((ig a).1.val + 1) * (rowSets (ig a).1).card)) ≤
      Fintype.card (B ⟨(ig a).1, Sum.inr (ig a).2⟩)) :
    let O := allocatedMixedJointSiteLog m D p v E
    ∃ e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α),
      (∀ a, (e a).Bounds (Real.exp O) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩
        (Real.exp (allocatedInactiveSupportLog D))) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (z : AllocatedFrozenJetRows B U b S (rowTypes)),
        ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
          ((∏ a : gridAxes, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell
            a (z a)).toReal : ℝ) : ℂ) - allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ δ := by
  obtain ⟨e, hb, he⟩ := exists_allocated_mixed_fixed_support_joint_site_expansion
    B U b hR hσ S rowSets q hq r hcell ig hD hα hP hp hv hPp hqv hδ hE hδE
    (allocatedGridIntegerAxis_injective B U b S) hsize hgamma (allocatedGridIntegerAxis_grid B U b S)
    hσ1 L hL hcP hsP (fun a => hrows (ig a).1) hB
  exact ⟨e, hb, allocatedFullGridSiteApproximation_error B U b hR hσ S rowSets q r hcell e he⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (rowSets : Fin m → Finset (Finset α))

omit [DecidableEq α] in
theorem allocatedFullGridNaturalVolume_le_exp
    (hR : ∀ j, 0 < R j) {P L D : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (_hD : 0 ≤ D)
    (hRP : ∀ j, R j ≤ Real.exp P) (hSL : (S.value : ℝ) ≤ Real.exp L)
    (hrows : ∀ j, ((rowSets j).card : ℝ) ≤ D) :
    allocatedFullGridNaturalVolume B U b S rowSets ≤
      Real.exp ((Fintype.card {a // allocatedGridAxis (I := I) U b S.value a} : ℝ) *
        (D * (P + ((layerTailDegree m + 1 : ℕ) : ℝ) * L + 1))) := by
  let T := P + ((layerTailDegree m + 1 : ℕ) : ℝ) * L
  have hT : 0 ≤ T := add_nonneg hP (mul_nonneg (Nat.cast_nonneg _) hL)
  have hscale (a : {a // allocatedGridAxis (I := I) U b S.value a}) :
      (allocatedGridNaturalScale B U b S a : ℝ) ≤ Real.exp (T + 1) := by
    let j := (allocatedGridIntegerAxis B U b S a).1
    let i := (allocatedGridIntegerAxis B U b S a).2
    have hbnd : (basisAxisScale (b j) i : ℝ) ≤ Real.exp (((layerTailDegree m + 1 : ℕ) : ℝ) * L) := by
      have hh := allocatedGridIntegerAxis_grid B U b S a
      change basisAxisScale (b j) i ≤ S.value ^ (layerTailDegree m + 1) at hh
      have hh' : (basisAxisScale (b j) i : ℝ) ≤ (S.value : ℝ) ^ (layerTailDegree m + 1) := by exact_mod_cast hh
      exact hh'.trans (by
        simpa only [← Real.exp_nat_mul] using pow_le_pow_left₀ (Nat.cast_nonneg _) hSL (layerTailDegree m + 1))
    have hγ : principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)) ≤ Real.exp P := by
      apply le_trans _ (hRP j)
      unfold principalProfileSize
      apply div_le_self (hR j).le
      have hh := Nat.cast_nonneg (α := ℝ) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
      linarith
    have hp : 0 ≤ principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)) *
        (basisAxisScale (b j) i : ℝ) :=
      mul_nonneg (principalProfileSize_pos (hR j) _).le (Nat.cast_nonneg _)
    have hc := (Nat.ceil_lt_add_one hp).le
    have hprod := mul_le_mul hγ hbnd (Nat.cast_nonneg _) (Real.exp_nonneg P)
    rw [← Real.exp_add] at hprod
    have hN : (allocatedGridNaturalScale B U b S a : ℝ) ≤ Real.exp T + 1 :=
      hc.trans (add_le_add hprod le_rfl)
    have h1 : 1 ≤ Real.exp T := Real.one_le_exp hT
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp T + 1 := hN
      _ ≤ Real.exp T * 2 := by linarith
      _ ≤ Real.exp T * Real.exp 1 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  unfold allocatedFullGridNaturalVolume
  calc
    _ ≤ ∏ a : {a // allocatedGridAxis (I := I) U b S.value a}, Real.exp (D * (T + 1)) := by
      apply Finset.prod_le_prod₀ (fun a _ => pow_nonneg (Nat.cast_nonneg _) _)
      intro a _
      apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (hscale a) _).trans
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (hrows _) (by linarith)
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

def allocatedFullGridCoefficientLog {A : Type*} [Semiring A] (D : A) : A := D ^ 2 + 5 * D + 9

def allocatedFullGridWindowLog {A : Type*} [Semiring A] (D : A) : A :=
  D * (D * (allocatedFullGridCoefficientLog D + 4))

theorem allocatedFullGridCoefficientLog_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ allocatedFullGridCoefficientLog D := by unfold allocatedFullGridCoefficientLog; positivity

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

noncomputable def allocatedFullGridSiteWindow (D : ℝ) (a : gridAxes) :
    Finset (CoefficientJetAxisRow (rowTypes) a.val) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact naturalScaleIntegerWindow (rowSets j) (Real.exp (allocatedFullGridCoefficientLog D))
      (allocatedPrincipalGridScale (G := G) B U b (R := R) j i)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype α] [DecidableEq α] in
theorem allocatedFullGridSiteWindow_integer (D : ℝ) (a : gridAxes)
    (z : CoefficientJetAxisRow (rowTypes) a.val) :
    z ∈ allocatedFullGridSiteWindow B U b S rowSets D a ↔
      allocatedGridIntegerValues B U b S rowSets a z ∈ naturalScaleIntegerWindow
        (rowSets (ig a).1) (Real.exp (allocatedFullGridCoefficientLog D)) (axisN a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · rfl

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype α] [DecidableEq α] in
theorem allocatedFullGridSiteWindow_nonempty (D : ℝ) (a : gridAxes) :
    (allocatedFullGridSiteWindow B U b S rowSets D a).Nonempty := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · refine ⟨fun _ => 0, mem_naturalScaleIntegerWindow_of_bound _ _ _ ?_⟩
    intro t
    simp only [Int.cast_zero, abs_zero]
    positivity

variable {D : ℝ} (hd : AllocatedComparisonDimensions (G := G) B α (fun j : Fin m => (rowSets j : Type uα)) D)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
include hd in
theorem allocatedFullGridCoefficientLog_sites (j : Fin m) :
    (2 : ℝ) ^ (j.val + 1) * Real.exp (allocatedInactiveSupportLog D) ≤
      Real.exp (allocatedFullGridCoefficientLog D) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ (j.val + 1) ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (j.val + 1) (hd.layer_degree B j)
  have hh := (mul_le_mul_of_nonneg_right hp (Real.exp_pos (allocatedInactiveSupportLog D)).le).trans_eq
    (Real.exp_add _ _).symm
  exact hh.trans_eq (by unfold allocatedInactiveSupportLog allocatedFullGridCoefficientLog; congr 1; ring)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
include hd hR in
theorem allocatedFullGridSiteWindow_card (a : gridAxes) :
    ((allocatedFullGridSiteWindow B U b S rowSets D a).card : ℝ) ≤
      Real.exp (D * (allocatedFullGridCoefficientLog D + 4)) *
        (axisN a : ℝ) ^ (rowSets (ig a).1).card := by
  have hH := allocatedFullGridCoefficientLog_nonneg hd.nonneg
  have hbase := two_mul_add_three_exp_bound hH (le_refl (Real.exp (allocatedFullGridCoefficientLog D)))
  have hrow : ((rowSets (ig a).1).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using hd.rows (ig a).1
  have hpow := pow_le_exp_mul_of_le_exp (by positivity) hbase (by positivity) (rowSets (ig a).1).card hrow
  have hraw : ((allocatedFullGridSiteWindow B U b S rowSets D a).card : ℝ) ≤
      (2 * Real.exp (allocatedFullGridCoefficientLog D) + 3) ^ (rowSets (ig a).1).card *
        (axisN a : ℝ) ^ (rowSets (ig a).1).card := by
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · dsimp only [allocatedFullGridSiteWindow, allocatedGridNaturalScale, allocatedGridIntegerAxis]
      convert naturalScaleIntegerWindow_card_le (rowSets j)
        (Real.exp_pos (allocatedFullGridCoefficientLog D)).le
        (allocatedPrincipalGridScale_pos_of_radius (G := G) B U b hR j i) using 1
      · congr 2
      · simp only [Fintype.card_coe]
  exact hraw.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
include hd hR in
theorem allocatedFullGridSiteWindow_volume :
    (∏ a : gridAxes, ((allocatedFullGridSiteWindow B U b S rowSets D a).card : ℝ)) ≤
      Real.exp (allocatedFullGridWindowLog D) * allocatedFullGridNaturalVolume B U b S rowSets := by
  have hD := hd.nonneg
  have hH := allocatedFullGridCoefficientLog_nonneg hD
  have hcount : (Fintype.card gridAxes : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective ig (allocatedGridIntegerAxis_injective B U b S))).trans
      (allocatedIntegerAxes_card_le B rowSets hd)
  have hpow := pow_le_exp_mul_of_le_exp (Real.exp_pos (D * (allocatedFullGridCoefficientLog D + 4))).le
    (le_refl (Real.exp (D * (allocatedFullGridCoefficientLog D + 4)))) (by positivity)
    (Fintype.card gridAxes) hcount
  calc
    _ ≤ ∏ a : gridAxes, Real.exp (D * (allocatedFullGridCoefficientLog D + 4)) *
        (axisN a : ℝ) ^ (rowSets (ig a).1).card :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a _ =>
        allocatedFullGridSiteWindow_card B U b hR S rowSets hd a)
    _ = Real.exp (D * (allocatedFullGridCoefficientLog D + 4)) ^ Fintype.card gridAxes *
        allocatedFullGridNaturalVolume B U b S rowSets := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, allocatedFullGridNaturalVolume]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (allocatedFullGridNaturalVolume_pos B U b hR S rowSets).le

variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

include hd in
theorem allocatedFullGridPhysicalCoefficient_bound (j : Fin m) (i : Fin (n j))
    (hσ1 : σ j ≤ 1) (x : G → IntegerScalarCubeBox α S.value) (z : rowSets j → ℤ)
    (hmass : allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i (rowSets j) x z ≠ 0)
    (t : rowSets j) : |(z t : ℝ)| ≤ Real.exp (allocatedFullGridCoefficientLog D) *
      (allocatedPrincipalGridScale (G := G) B U b (R := R) j i : ℝ) := by
  let K : ℝ := (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
    ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) *
      (8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hrow : (1 : ℝ) ≤ (rowSets j).card := by
    exact_mod_cast (Finset.card_pos.mpr (show (rowSets j).Nonempty from ⟨t.val, t.property⟩))
  have hKshort : K ≤ allocatedInactiveShortRadius (G := G) B rowSets ⟨j, i⟩ := by
    change K ≤ (rowSets j).card * K
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hrow hK
  have hD := hd.nonneg
  have hKbound : K ≤ Real.exp (allocatedFullGridCoefficientLog D) :=
    (hKshort.trans (allocatedInactiveShortRadius_exp_bound B rowSets hd ⟨j, i⟩)).trans
      (Real.exp_le_exp.mpr (by unfold allocatedFullGridCoefficientLog; linarith))
  have hb := allocatedPhysicalGridPMF_natural_support B U b hR hσ S q r hcell j i hσ1
    (rowSets j) x z hmass t
  have hn : (0 : ℝ) < allocatedPrincipalGridScale (G := G) B U b (R := R) j i :=
    Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
  rw [abs_div, abs_of_pos hn] at hb
  exact ((div_le_iff₀ hn).mp hb).trans (mul_le_mul_of_nonneg_right hKbound hn.le)

include hd in
theorem allocatedFullGridSiteWindow_zero
    (hσ1 : ∀ a : gridAxes, σ (ig a).1 ≤ 1)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (he : ∀ a i s r v, Real.exp (allocatedInactiveSupportLog D) ≤ |v| → (e a).factor i s r v = 0)
    (x : G → IntegerScalarCubeBox α S.value) (z : AllocatedFrozenJetRows B U b S (rowTypes))
    (hz : ∃ a, z a ∉ allocatedFullGridSiteWindow B U b S rowSets D a) :
    (∏ a : gridAxes, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell a (z a)).toReal) = 0 ∧
      allocatedFullGridSiteApproximation B U b S rowSets e z = 0 := by
  obtain ⟨a, ha⟩ := hz
  constructor
  · apply Finset.prod_eq_zero (Finset.mem_univ a)
    by_contra hmass
    apply ha
    rw [allocatedFullGridSiteWindow_integer]
    apply mem_naturalScaleIntegerWindow_of_bound
    intro t
    rw [allocatedSupportedGridJetPMF_integer B U b hR hσ S rowSets x q r hcell] at hmass
    have hp : allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell
        (ig a).1 (ig a).2 (rowSets (ig a).1) x (allocatedGridIntegerValues B U b S rowSets a (z a)) ≠ 0 := by
      intro hzero
      exact hmass (by rw [hzero, ENNReal.toReal_zero])
    exact allocatedFullGridPhysicalCoefficient_bound B U b hR hσ S rowSets hd q r hcell
      (ig a).1 (ig a).2 (hσ1 a) x (allocatedGridIntegerValues B U b S rowSets a (z a)) hp t
  · rw [allocatedFullGridSiteApproximation, siteFamilyEval_eq]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    exact reconstructedSiteEval_zero_off_window (rowSets (ig a).1) (e a)
      (allocatedGridNaturalScale_pos B U b hR S a) (hrows _) (Real.exp_pos _).le
      (allocatedFullGridCoefficientLog_sites B rowSets hd (ig a).1) (he a)
      (allocatedGridIntegerValues B U b S rowSets a (z a))
      (fun hm => ha ((allocatedFullGridSiteWindow_integer B U b S rowSets D a (z a)).mpr hm))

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

noncomputable def allocatedSupportedSlicedFullGridDensity (x : G → IntegerScalarCubeBox α S.value)
    (z : AllocatedFrozenJetRows B U b S rowTypes) : ℝ :=
  ∏ a : gridAxes, (allocatedSupportedSlicedPhysicalGridPMF B U b hR hσ S q r H step c hH hsubset hcell
    (ig a).1 (ig a).2 (rowSets (ig a).1) x (allocatedGridIntegerValues B U b S rowSets a (z a))).toReal

theorem allocatedSupportedSlicedFullGridDensity_mean (x : G → IntegerScalarCubeBox α S.value)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U b S))
    (z : AllocatedFrozenJetRows B U b S rowTypes) :
    (gridLaw).mean (fun u => allocatedGridJetDensity B U b hR hσ S x u v₀ rows z) =
      allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x z := by
  have hm := allocatedSupportedSlicedPhysicalJointPMF_grid_mean B U b hR hσ S q r H step c hH hsubset hcell
    ig (fun a => rowSets (ig a).1) x (allocatedGridIntegerAxis_grid B U b S) v₀
    (fun a => allocatedGridIntegerValues B U b S rowSets a (z a))
  have hp := allocatedSupportedSlicedPhysicalGrid_joint_mass B U b hR hσ S q r H step c hH hsubset hcell
    ig (fun a => rowSets (ig a).1) x (allocatedGridIntegerAxis_injective B U b S)
    (allocatedGridIntegerAxis_grid B U b S) (fun a => allocatedGridIntegerValues B U b S rowSets a (z a))
  refine Eq.trans ?_ (hm.symm.trans hp)
  apply congrArg (gridLaw).mean
  funext u
  apply Finset.prod_congr rfl
  intro a _
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · rfl

noncomputable def allocatedSlicedGridPhysicalVolume : ℝ :=
  ∏ a : gridAxes, (height a : ℝ) ^ (rowSets (ig a).1).card

noncomputable def allocatedSlicedGridSiteApproximation
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : AllocatedFrozenJetRows B U b S rowTypes) : ℂ :=
  siteFamilyEval e (allocatedFullGridSiteValues B U b S rowSets z)
    (fun s a => (allocatedFullGridSiteValues B U b S rowSets z s a : ℝ) / height a)

theorem allocatedSlicedGridSiteApproximation_error
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hcap : ∀ a (x : G → IntegerScalarCubeBox α S.value) z,
      ‖(((height a : ℝ) ^ (rowSets (ig a).1).card *
        (allocatedSupportedSlicedPhysicalGridPMF B U b hR hσ S q r H step c hH hsubset hcell
          (ig a).1 (ig a).2 (rowSets (ig a).1) x z).toReal : ℝ) : ℂ)‖ ≤ C)
    (he : ∀ a (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
      (∀ t ∉ rowSets (ig a).1, booleanCoefficient y t = 0) →
      ‖(((height a : ℝ) ^ (rowSets (ig a).1).card *
        (allocatedSupportedSlicedPhysicalGridPMF B U b hR hσ S q r H step c hH hsubset hcell
          (ig a).1 (ig a).2 (rowSets (ig a).1) x (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) -
        (e a).integerEval (height a) y‖ ≤ uniformProductAccuracy (Fintype.card gridAxes) C δ)
    (x : G → IntegerScalarCubeBox α S.value) (z : AllocatedFrozenJetRows B U b S rowTypes) :
    ‖(allocatedSlicedGridPhysicalVolume B U b S rowSets : ℂ) *
        (allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x z : ℂ) -
      allocatedSlicedGridSiteApproximation B U b S rowSets e z‖ ≤ δ := by
  let y := allocatedFullGridSiteValues B U b S rowSets z
  have hc (a : gridAxes) (t : rowSets (ig a).1) :
      booleanCoefficient (fun s => y s a) t.val = allocatedGridIntegerValues B U b S rowSets a (z a) t :=
    integerBooleanSitesFromRows_coefficient_mem _ _ t
  have hy (a : gridAxes) (t : Finset α) (ht : t ∉ rowSets (ig a).1) :
      booleanCoefficient (fun s => y s a) t = 0 := integerBooleanSitesFromRows_coefficient_outside _ _ t ht
  have h := allocatedSupportedSlicedJointGrid_site_approximation B U b hR hσ S q r H step c hH hsubset hcell
    ig (fun a => rowSets (ig a).1) (allocatedGridIntegerAxis_injective B U b S)
    (allocatedGridIntegerAxis_grid B U b S) height e hC hδ hcap he x y hy
  have hmass := allocatedSupportedSlicedPhysicalGrid_joint_mass B U b hR hσ S q r H step c hH hsubset hcell
    ig (fun a => rowSets (ig a).1) x (allocatedGridIntegerAxis_injective B U b S)
    (allocatedGridIntegerAxis_grid B U b S) (fun a t => booleanCoefficient (fun s => y s a) t)
  have heq : (∏ a : gridAxes, (allocatedSupportedSlicedPhysicalGridPMF B U b hR hσ S q r H step c hH hsubset hcell
        (ig a).1 (ig a).2 (rowSets (ig a).1) x (fun t => booleanCoefficient (fun s => y s a) t)).toReal) =
      allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x z := by
    apply Finset.prod_congr rfl
    intro a _
    congr 2
    funext t
    exact hc a t
  rw [hmass, heq, Complex.ofReal_mul] at h
  exact h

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

noncomputable def allocatedFullGridSelectedApproximation
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : (a : {_a : gridAxes // True}) → CoefficientJetAxisRow (rowTypes) a.val.val) : ℂ :=
  allocatedFullGridSiteApproximation B U b S rowSets e (fun a => z ⟨a, True.intro⟩)

variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

variable (x : G → IntegerScalarCubeBox α S.value)

theorem allocatedFullGridSelected_mass_eq
    (z : (a : {_a : gridAxes // True}) → CoefficientJetAxisRow (rowTypes) a.val.val) :
    (∏ a : {_a : gridAxes // True}, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell
      a.val (z a)).toReal) =
    ∏ a : gridAxes, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell
      a (z ⟨a, True.intro⟩)).toReal := by
  apply Fintype.prod_of_injective (fun a : {_a : gridAxes // True} => a.val) Subtype.val_injective
  · intro a ha
    exact False.elim (ha ⟨⟨a, True.intro⟩, rfl⟩)
  · intro a
    rfl

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} → ScalarSiteExpansion.{uα,uα} (Finset α))

theorem allocatedFullGridSelected_error {ε : ℝ}
    (he : ∀ z : AllocatedFrozenJetRows B U b S (rowTypes),
      ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
        ((∏ a, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell a (z a)).toReal : ℝ) : ℂ) -
        allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ ε)
    (z : (a : {_a : gridAxes // True}) → CoefficientJetAxisRow (rowTypes) a.val.val) :
    ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
      ((∏ a, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell a.val (z a)).toReal : ℝ) : ℂ) -
      allocatedFullGridSelectedApproximation B U b S rowSets e z‖ ≤ ε := by
  rw [allocatedFullGridSelected_mass_eq]
  exact he (fun a => z ⟨a, True.intro⟩)

theorem allocatedFullGridSelected_zero {D : ℝ}
    (hd : AllocatedComparisonDimensions (G := G) B α (fun j : Fin m => (rowSets j : Type uα)) D)
    (hσ1 : ∀ a : gridAxes, σ (ig a).1 ≤ 1)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (he : ∀ a i s r v, Real.exp (allocatedInactiveSupportLog D) ≤ |v| → (e a).factor i s r v = 0)
    (z : (a : {_a : gridAxes // True}) → CoefficientJetAxisRow (rowTypes) a.val.val)
    (hz : ∃ a, z a ∉ allocatedFullGridSiteWindow B U b S rowSets D a.val) :
    (∏ a, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell a.val (z a)).toReal) = 0 ∧
      allocatedFullGridSelectedApproximation B U b S rowSets e z = 0 := by
  rw [allocatedFullGridSelected_mass_eq]
  apply allocatedFullGridSiteWindow_zero B U b hR hσ S rowSets hd q r hcell hσ1 hrows e he x
  obtain ⟨a, ha⟩ := hz
  exact ⟨a.val, ha⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

noncomputable def allocatedFullGridPointTolerance (D δ : ℝ) : ℝ :=
  δ / Real.exp (allocatedFullGridWindowLog D)

theorem allocatedFullGridPointTolerance_pos {D δ : ℝ} (hδ : 0 < δ) :
    0 < allocatedFullGridPointTolerance D δ := div_pos hδ (Real.exp_pos _)

theorem allocatedFullGridPointTolerance_inv {D δ E : ℝ} (hδE : δ⁻¹ ≤ Real.exp E) :
    (allocatedFullGridPointTolerance D δ)⁻¹ ≤ Real.exp (E + allocatedFullGridWindowLog D) := by
  rw [allocatedFullGridPointTolerance, inv_div, div_eq_mul_inv]
  calc
    _ ≤ Real.exp (allocatedFullGridWindowLog D) * Real.exp E :=
      mul_le_mul_of_nonneg_left hδE (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem allocatedFullGridWindowLog_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ allocatedFullGridWindowLog D := by
  have h := allocatedFullGridCoefficientLog_nonneg hD
  unfold allocatedFullGridWindowLog
  positivity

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

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
include hR in
theorem allocatedFullGridSiteWindow_error_budget {D δ : ℝ}
    (hd : AllocatedComparisonDimensions (G := G) B α (fun j : Fin m => (rowSets j : Type uα)) D)
    (hδ : 0 < δ) :
    (allocatedFullGridPointTolerance D δ / allocatedFullGridNaturalVolume B U b S rowSets) *
      (∏ a : gridAxes, ((allocatedFullGridSiteWindow B U b S rowSets D a).card : ℝ)) ≤ δ := by
  have hN := allocatedFullGridNaturalVolume_pos B U b hR S rowSets
  have he := allocatedFullGridPointTolerance_pos (D := D) hδ
  calc
    _ ≤ (allocatedFullGridPointTolerance D δ / allocatedFullGridNaturalVolume B U b S rowSets) *
        (Real.exp (allocatedFullGridWindowLog D) * allocatedFullGridNaturalVolume B U b S rowSets) :=
      mul_le_mul_of_nonneg_left (allocatedFullGridSiteWindow_volume B U b hR S rowSets hd)
        (div_nonneg he.le hN.le)
    _ = δ := by
      unfold allocatedFullGridPointTolerance
      field_simp [ne_of_gt hN]

end Erdos3.VectorPolynomial

end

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
variable (rowSets : Fin m → Finset (Finset α))
local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (q : ℕ)

local notation "selected" => (fun _ : {a // allocatedGridAxis (I := I) U b S.value a} => True)
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))

noncomputable def allocatedFullGridSiteProfile
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
      {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (e : {a // allocatedGridAxis (I := I) U b S.value a} →
      ScalarSiteExpansion.{uα,uα} (Finset α)) (z : EuclideanJetLayers U O) : ℂ :=
  allocatedComplexGridMultiplier B U b S O hb o bW d
    (allocatedSelectedGridExtension B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell selected
      (allocatedFullGridSelectedApproximation B U b S rowSets e)
      (allocatedFullGridNaturalVolume B U b S rowSets)) z *
    (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f z : ℂ)

variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
variable (e : {a // allocatedGridAxis (I := I) U b S.value a} →
  ScalarSiteExpansion.{uα,uα} (Finset α))

theorem allocatedFullGridSiteProfile_measurable (hf : Measurable f) :
    Measurable (allocatedFullGridSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e) := by
  unfold allocatedFullGridSiteProfile
  apply Measurable.mul
  · apply allocatedComplexGridMultiplier_measurable
    exact allocatedSelectedGridExtension_measurable B U b hR hσ S x rows q
      (principalResidueLabel q y₀) hcell selected _ _
  · exact (allocatedWholeMaskedGridlessProfile_measurable B U b S x y₀ rows hb o bW d q f hf).complex_ofReal

theorem allocatedFullGridSiteProfile_error :
    (fun z => ((FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
        (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
      allocatedFullGridSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e z) =
    allocatedSelectedConditionalError B U b hR hσ S x rows hb o bW d q y₀ hcell selected f
      (allocatedFullGridSelectedApproximation B U b S rowSets e)
      (allocatedFullGridNaturalVolume B U b S rowSets) := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridAxes" => {a // grid a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "volumeN" => allocatedFullGridNaturalVolume B U b S rowSets

noncomputable def allocatedFullGridRowsOfMixed
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (a : gridAxes) : CoefficientJetAxisRow O a.val := (split z).1 a

omit [Fintype α] [DecidableEq α] in
theorem allocatedFullGridRowsOfMixed_integer
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) (a : gridAxes) :
    allocatedGridIntegerValues B U b S rowSets a
        (allocatedFullGridRowsOfMixed B U b S rowSets z a) = (z (ig a).1).2 (ig a).2 := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · rfl

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (d : ℕ)

omit [∀ j, Fintype (E j)] in
theorem allocatedFullGridSiteValues_mixed (z : MixedCoveredJetSource I O E n d)
    (s : Finset α) (a : gridAxes) :
    allocatedFullGridSiteValues B U b S rowSets
        (allocatedFullGridRowsOfMixed B U b S rowSets z.1) s a =
      ((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a).1).2 (ig a).2 () := by
  rw [mixedCoveredRowsSiteValue_integer]
  unfold allocatedFullGridSiteValues
  rw [allocatedFullGridRowsOfMixed_integer]

omit [∀ j, Fintype (E j)] in
theorem allocatedFullGridSiteApproximation_mixed
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : MixedCoveredJetSource I O E n d) :
    allocatedFullGridSiteApproximation B U b S rowSets e
        (allocatedFullGridRowsOfMixed B U b S rowSets z.1) =
      siteFamilyEval e
        (fun s a => ((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a).1).2 (ig a).2 ())
        (fun s a => (((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a).1).2 (ig a).2 () : ℝ) /
          allocatedGridNaturalScale B U b S a) := by
  have hy : allocatedFullGridSiteValues B U b S rowSets
      (allocatedFullGridRowsOfMixed B U b S rowSets z.1) =
      fun s a => ((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a).1).2 (ig a).2 () := by
    funext s a
    exact allocatedFullGridSiteValues_mixed B U b S rowSets d z s a
  unfold allocatedFullGridSiteApproximation
  rw [hy]

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [NeZero d] (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell

noncomputable def allocatedFullGridSiteChartPrefactor (z : MixedCoveredJetSource I O E n d) : ℂ :=
  1 / (volumeN : ℂ) *
    (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f (chart z) : ℂ)

theorem allocatedFullGridSiteProfile_mixed
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : MixedCoveredJetSource I O E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))) :
    allocatedFullGridSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e (chart z) =
      allocatedFullGridSiteChartPrefactor B U b S rowSets d x hb o bW q y₀ f z *
        allocatedFullGridSiteApproximation B U b S rowSets e
          (allocatedFullGridRowsOfMixed B U b S rowSets z.1) := by
  rw [allocatedFullGridSiteProfile, allocatedComplexGridMultiplier_apply B U b S O hb o bW d _ z hz]
  have hprod : (∏ a : {a : gridAxes // ¬True},
      (laws a.val ((split z.1).1 a.val)).toReal) = 1 := by
    apply Finset.prod_eq_one
    intro a _
    exact False.elim (a.property True.intro)
  unfold allocatedSelectedGridExtension selectedProductExtension allocatedFullGridSiteChartPrefactor
    allocatedFullGridRowsOfMixed allocatedFullGridSelectedApproximation
  rw [hprod]
  simp only [Complex.ofReal_one, mul_one]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridAxes" => {a // grid a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "split" => coefficientJetAxisSplit O I n grid

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (d : ℕ) [NeZero d] (T : Fin m → ℝ)
variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "mask" => allocatedPhysicalGridMask B U b S O T hb o bW d

noncomputable def allocatedClippedFullGridSiteProfile
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) (y : EuclideanJetLayers U O) : ℂ :=
  mask y * allocatedFullGridSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e y

noncomputable def allocatedClippedFullGridPrefactor (z : MixedCoveredJetSource I O E n d) : ℂ :=
  mask (chart z) * allocatedFullGridSiteChartPrefactor B U b S rowSets d x hb o bW q y₀ f z

theorem allocatedClippedFullGridSiteProfile_mixed
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : MixedCoveredJetSource I O E n d) (hz : z ∈ region) :
    allocatedClippedFullGridSiteProfile B U b S rowSets d T hR hσ x hb o bW q y₀ hcell f e (chart z) =
      allocatedClippedFullGridPrefactor B U b S rowSets d T x hb o bW q y₀ f z *
        allocatedFullGridSiteApproximation B U b S rowSets e
          (allocatedFullGridRowsOfMixed B U b S rowSets z.1) := by
  rw [allocatedClippedFullGridSiteProfile, allocatedFullGridSiteProfile_mixed
    B U b S rowSets d hR hσ x hb o bW q y₀ hcell f e z hz]
  exact (mul_assoc _ _ _).symm

theorem allocatedClippedFullGridSiteProfile_measurable
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) (hf : Measurable f) :
    Measurable (allocatedClippedFullGridSiteProfile B U b S rowSets d T hR hσ x hb o bW q y₀ hcell f e) :=
  (allocatedPhysicalGridMask_measurable B U b S O T hb o bW d).mul
    (allocatedFullGridSiteProfile_measurable B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e hf)

omit [Fintype α] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedClippedFullGridPrefactor_support
    (z : MixedCoveredJetSource I O E n d) (hz : z ∈ region)
    (hne : allocatedClippedFullGridPrefactor B U b S rowSets d T x hb o bW q y₀ f z ≠ 0) :
    allocatedPhysicalGridCondition B U b S O T ((split z.1).1) ∧
      f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) ≠ 0 := by
  have hm : mask (chart z) ≠ 0 := (mul_ne_zero_iff.mp hne).1
  have hp : allocatedFullGridSiteChartPrefactor B U b S rowSets d x hb o bW q y₀ f z ≠ 0 :=
    (mul_ne_zero_iff.mp hne).2
  constructor
  · by_contra hc
    exact hm (by rw [allocatedPhysicalGridMask_apply B U b S O T hb o bW d z hz, ite_eq_right hc])
  · intro hf
    have hprofile : allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f (chart z) = 0 := by
      have hinj := mixedCoveredJetChart_injOn U o b hb bW d
        (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
      unfold allocatedWholeMaskedGridlessProfile allocatedGridlessCoveredProfile
      rw [restrictedChartDensity_apply _ _ _ _ hinj hz]
      simp only [allocatedLongProfileDensity, hf, mul_zero, zero_div]
    apply hp
    simp only [allocatedFullGridSiteChartPrefactor, hprofile, Complex.ofReal_zero, mul_zero]

theorem allocatedClippedFullGridSiteProfile_zero
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (y : EuclideanJetLayers U O) (hy : y ∉ chart '' region) :
    allocatedClippedFullGridSiteProfile B U b S rowSets d T hR hσ x hb o bW q y₀ hcell f e y = 0 := by
  rw [allocatedClippedFullGridSiteProfile, allocatedPhysicalGridMask_zero B U b S O T hb o bW d y hy,
    zero_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridAxes" => {a // grid a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "split" => coefficientJetAxisSplit O I n grid

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (d : ℕ) [NeZero d] (T : Fin m → ℝ)
variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "mask" => allocatedPhysicalGridMask B U b S O T hb o bW d

noncomputable def allocatedClippedFullGridGlobalPrefactor (y : EuclideanJetLayers U O) : ℂ :=
  mask y * (1 / (allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
    (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f y : ℂ))

omit [Fintype α] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedClippedFullGridGlobalPrefactor_apply (z : MixedCoveredJetSource I O E n d) :
    allocatedClippedFullGridGlobalPrefactor B U b S rowSets d T x hb o bW q y₀ f (chart z) =
      allocatedClippedFullGridPrefactor B U b S rowSets d T x hb o bW q y₀ f z := rfl

omit [Fintype α] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedClippedFullGridGlobalPrefactor_zero (y : EuclideanJetLayers U O)
    (hy : y ∉ chart '' region) :
    allocatedClippedFullGridGlobalPrefactor B U b S rowSets d T x hb o bW q y₀ f y = 0 := by
  rw [allocatedClippedFullGridGlobalPrefactor, allocatedPhysicalGridMask_zero B U b S O T hb o bW d y hy,
    zero_mul]

omit [Fintype α] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedClippedFullGridGlobalPrefactor_measurable (hf : Measurable f) :
    Measurable (allocatedClippedFullGridGlobalPrefactor B U b S rowSets d T x hb o bW q y₀ f) := by
  exact (allocatedPhysicalGridMask_measurable B U b S O T hb o bW d).mul
    (((allocatedWholeMaskedGridlessProfile_measurable B U b S x y₀ rows hb o bW d q f hf).complex_ofReal).const_mul _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedClippedFullGridIdealCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} (d : ℕ) (T : Fin m → ℝ)

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype α] [DecidableEq α] in
theorem allocatedClippedFullGrid_coordinate_bounds
    (z : MixedCoveredJetSource I O E n d)
    (hw : allocatedPhysicalGridCondition B U b S O T ((split z.1).1))
    (hl : ∀ a : {a // ¬grid a}, ∀ t : O a.val.1,
      |allocatedLongJetRealCoordinates B U b S ((split z.1).2) ⟨a, t⟩| ≤ T a.val.1 * R a.val.1)
    (j : Fin m) (t : O j) :
    (∀ i, |(z.1 j).1 i t| ≤ T j * R j) ∧
      (∀ i, |((z.1 j).2 i t : ℝ) / basisAxisScale (b j) i| ≤ T j * R j) := by
  constructor
  · intro i
    exact hl ⟨⟨j, Sum.inl i⟩, by change ¬False; exact not_false⟩ t
  · intro i
    by_cases hg : grid ⟨j, Sum.inr i⟩
    · exact hw j i hg t
    · exact hl ⟨⟨j, Sum.inr i⟩, hg⟩ t

variable [∀ j, Fintype (E j)] [NeZero d]
variable (hR : ∀ j, 0 < R j)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype α] in
include hR in
theorem allocatedClippedFullGridPrefactor_sites_quarter
    (hT : ∀ j, 0 ≤ T j)
    (hf : ∀ v, f v ≠ 0 → ∀ a : {a // ¬grid a}, ∀ t : O a.val.1,
      |v ⟨a, t⟩| ≤ T a.val.1 * R a.val.1)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, (rowSets j).card * (C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j))) ≤ 1 / 4)
    (z : MixedCoveredJetSource I O E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j)))
    (hne : allocatedClippedFullGridPrefactor B U b S rowSets d T x hb o bW q y₀ f z ≠ 0)
    (s : Finset α) :
    mixedCoveredRowsSiteValue rowSets d z s ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)) := by
  obtain ⟨hw, hl⟩ := allocatedClippedFullGridPrefactor_support B U b S rowSets d T x hb o bW q y₀ f z hz hne
  apply mixedCoveredRowsSiteValue_mem_quarter rowSets U o b d z
    (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)))
    (fun j => mul_nonneg (hC j) (mul_nonneg (by positivity) (mul_nonneg (hT j) (hR j).le)))
    _ hbudget s
  intro j t
  obtain ⟨hr, hz⟩ := allocatedClippedFullGrid_coordinate_bounds B U b S rowSets d T z hw (hf _ hl) j t
  exact mixedRealPoint_norm_le (euclideanSubspace (U j)) (b j) (o j) (hC j)
    (mul_nonneg (hT j) (hR j).le) (hchart j) _ _ hr hz

end Erdos3.VectorPolynomial

end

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

@[instance_reducible]
noncomputable def fullGridCoverAxisDecidableEq :
    DecidableEq {a // allocatedGridAxis (I := I) U b S.value a} := Classical.decEq _

attribute [local instance 2000] fullGridCoverAxisDecidableEq

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} →
  ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

theorem exists_allocated_clipped_full_grid_cover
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
  obtain ⟨g, hg, hc, hv⟩ := exists_allocated_cover_site_expansion (G := G)
    (A := gridAxes) (S := Finset (Fin dim)) B U b e ig hR he Q hQ
    o Cforward hforward K hK hb bW
  refine ⟨g, hg, hc, ?_⟩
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

theorem exists_allocated_clipped_full_grid_ideal_cover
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
  obtain ⟨g, hg, hc, hv⟩ := exists_allocated_clipped_full_grid_cover B U b hR hσ S
    d q y₀ hcell hb o bW e he Q hQ Cforward hforward K hK
    (allocatedIdealCoverSupport (G := G) B rowSets) (allocatedIdealCoverSupport_nonneg (G := G) B rowSets)
    C hC hchart hsmall
  refine ⟨g, hg, hc, ?_⟩
  intro δ hδ hδ1 x X p hp hm v
  exact hv x (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
    (allocatedPhysicalLongIdeal_cover_support B U b hR S rowSets δ hδ hδ1) p hp hm v

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProductIdealCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical Matrix

variable {α : Type*} [DecidableEq α]

theorem rowRestrictedSiteMatrix_real_bound (rows : Finset (Finset α))
    (v : rows → ℝ) {T : ℝ} (hT : 0 ≤ T) (hv : ∀ t, |v t| ≤ T) (s : Finset α) :
    |∑ t : rows, (rowRestrictedSiteMatrix rows s t : ℝ) * v t| ≤ rows.card * T := by
  calc
    _ ≤ ∑ t : rows, |(rowRestrictedSiteMatrix rows s t : ℝ) * v t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : rows, T := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : t.val ⊆ s
      · simpa only [rowRestrictedSiteMatrix, booleanReconstructionMatrix, ite_eq_left ht,
          Int.cast_one, one_mul] using hv t
      · simpa only [rowRestrictedSiteMatrix, booleanReconstructionMatrix, ite_eq_right ht,
          Int.cast_zero, zero_mul, abs_zero] using hT
    _ = _ := by simp

namespace VectorPolynomial

variable {m : ℕ} {I J E : Fin m → Type*} {n : Fin m → ℕ}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable (rowSets : Fin m → Finset (Finset α))
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R : Fin m → ℝ} (hR : ∀ j, 0 < R j) (d : ℕ)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})

omit [∀ j, Fintype (I j)] in
include hR in
theorem mixedCoveredRowsSiteValue_full_coordinate_bound
    (z : MixedCoveredJetSource I rowTypes E n d) (T : Fin m → ℝ)
    (hT : ∀ j, 0 ≤ T j)
    (hreal : ∀ j t i, |(z.1 j).1 i t| ≤ T j * R j)
    (hint : ∀ j t i, |((z.1 j).2 i t : ℝ) / basisAxisScale (b j) i| ≤ T j * R j)
    (s : Finset α) (a : LayerSamplerAxis I n) :
    |allocatedFullMixedSiteValue (R := R) U b
      (fun j => mixedArrayRegroup _ _ _ ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) a| ≤
      (rowSets a.1).card * T a.1 := by
  rcases a with ⟨j, i | i⟩
  · change |(∑ t : rowTypes j, (rowRestrictedSiteMatrix (rowSets j) s t : ℝ) * (z.1 j).1 i t) / R j| ≤ _
    simp only [Finset.sum_div, mul_div_assoc]
    apply rowRestrictedSiteMatrix_real_bound (rowSets j) (fun t => (z.1 j).1 i t / R j) (hT j)
      (fun t => ?_) s
    rw [abs_div, abs_of_pos (hR j)]
    exact (div_le_iff₀ (hR j)).mpr (hreal j t i)
  · change |((∑ t : rowTypes j, rowRestrictedSiteMatrix (rowSets j) s t * (z.1 j).2 i t : ℤ) : ℝ) /
        basisAxisScale (b j) i / R j| ≤ _
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]
    apply rowRestrictedSiteMatrix_real_bound (rowSets j)
      (fun t => ((z.1 j).2 i t : ℝ) / basisAxisScale (b j) i / R j) (hT j) (fun t => ?_) s
    rw [abs_div, abs_of_pos (hR j)]
    exact (div_le_iff₀ (hR j)).mpr (hint j t i)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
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
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))

noncomputable def allocatedProductSiteCutoff (y : EuclideanJetLayers U rowTypes) : ℂ :=
  ∏ s : Finset α, allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1)
    (coveredRowsSiteValue rowSets U y s)

theorem allocatedProductSiteCutoff_norm (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y‖ ≤ 1 := by
  rw [allocatedProductSiteCutoff, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro s _
  exact allocatedBufferedSiteChartFactor_norm_le B U b S o hb bW d r hr (fun _ => 1)
    (fun _ => by simp) _

theorem allocatedProductSiteCutoff_eq_one (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (z : MixedCoveredJetSource I rowTypes E n d)
    (hbox : ∀ s a, |allocatedFullMixedSiteValue (R := R) U b
      (fun j => mixedArrayRegroup _ _ _ ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) a| ≤ (r : ℝ)) :
    allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr (chart z) = 1 := by
  unfold allocatedProductSiteCutoff
  apply Finset.prod_eq_one
  intro s _
  have hval : allocatedBufferedMixedSiteFactor B U b S r hr (fun _ => 1)
      (fun j => mixedArrayRegroup _ _ _ ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) = 1 := by
    rw [allocatedBufferedMixedSiteFactor_eq B U b S r hr (fun _ => 1) _ (hbox s)]
  have hs := allocatedBufferedMixedSiteFactor_nonzero_mem_quarter B U b S r hr (fun _ => 1)
    hR o d (mixedCoveredRowsSiteValue rowSets d z s) (by rw [hval]; exact one_ne_zero) C hC hchart hbudget
  rw [← mixedCoveredRowsSiteValue_chart rowSets U o b hb bW d z s,
    allocatedBufferedSiteChartFactor, restrictedComplexChartDensity_apply _ _ _ _
      (mixedCoveredJetChart_injOn U o b hb bW d
        (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hs,
    Complex.ofReal_one, one_mul, hval]

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j)
variable (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
variable (hradius : ∀ j, (rowSets j).card * T j ≤ (r : ℝ))
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

include hT hsource hradius hC hchart hbudget in
theorem allocatedProductSiteCutoff_fixes_source (hσ1 : ∀ j, σ j ≤ 1)
    (x : G → IntegerScalarCubeBox α S.value)
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (q : ℕ)
    (f : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    (hf : ∀ v, f v ≠ 0 → ∀ a : {a // ¬grid a}, ∀ t : rowTypes a.val.1,
      |v ⟨a, t⟩| ≤ T a.val.1 * R a.val.1)
    (y : EuclideanJetLayers U rowTypes) :
    allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y *
        (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f y : ℂ) =
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f y : ℂ) := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    by_cases hzero : allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f (chart z) = 0
    · rw [hzero, Complex.ofReal_zero, mul_zero]
    have hmul : allocatedGridJetDensity B U b hR hσ S x (principalAxisRestrict grid y₀)
        (principalAxisRestrict (fun a => ¬grid a) y₀) rows ((split z.1).1) *
        allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f (chart z) ≠ 0 := by
      intro he
      apply hzero
      rw [allocatedWholeMaskedCoveredProfile_grid_multiplier]
      dsimp only
      rw [allocatedChartGridMultiplier_apply B U b S rowTypes hb o bW d _ z hz]
      exact he
    have hg := (mul_ne_zero_iff.mp hmul).1
    have hfne : f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) ≠ 0 := by
      intro he
      apply (mul_ne_zero_iff.mp hmul).2
      unfold allocatedWholeMaskedGridlessProfile allocatedGridlessCoveredProfile
      rw [restrictedChartDensity_apply _ _ _ _
        (mixedCoveredJetChart_injOn U o b hb bW d
          (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
          (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz]
      simp only [allocatedLongProfileDensity, he, mul_zero, zero_div]
    have hw : allocatedPhysicalGridCondition B U b S rowTypes T ((split z.1).1) := by
      intro j i hga t
      exact (allocatedGridJetDensity_scaled_support_bound B U b hR hσ S x
        (principalAxisRestrict grid y₀) (principalAxisRestrict (fun a => ¬grid a) y₀)
        rows z.1 hg j (hσ1 j) i hga t).trans
        (mul_le_mul_of_nonneg_right (hsource j) (hR j).le)
    have hcoords := allocatedClippedFullGrid_coordinate_bounds B U b S rowSets d T z hw (hf _ hfne)
    have hbox (s : Finset α) (a : LayerSamplerAxis I n) :
        |allocatedFullMixedSiteValue (R := R) U b
          (fun j => mixedArrayRegroup _ _ _ ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) a| ≤ (r : ℝ) :=
      (mixedCoveredRowsSiteValue_full_coordinate_bound rowSets U b hR d z T hT
        (fun j t => (hcoords j t).1) (fun j t => (hcoords j t).2) s a).trans (hradius a.1)
    rw [allocatedProductSiteCutoff_eq_one B U b S rowSets o hb bW d r hr hR C hC hchart hbudget z hbox,
      one_mul]
  · have hzero : allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f y = 0 := by
      unfold allocatedWholeMaskedCoveredProfile allocatedCoveredProfileDensity
      exact restrictedChartDensity_zero _ _ _ _ hy
    rw [hzero, Complex.ofReal_zero, mul_zero]

include hT hsource hradius hC hchart hbudget in
theorem allocatedProductSiteCutoff_weighted_error (hσ1 : ∀ j, σ j ≤ 1)
    (x : G → IntegerScalarCubeBox α S.value) (q : ℕ) [NeZero q]
    (f : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    (hf : ∀ v, f v ≠ 0 → ∀ a : {a // ¬grid a}, ∀ t : rowTypes a.val.1,
      |v ⟨a, t⟩| ≤ T a.val.1 * R a.val.1)
    (weight target : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q) → ℂ)
    (y : EuclideanJetLayers U rowTypes) :
    let law := principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let original := law.complexMean (fun y₀ => weight (principalResidueLabel q y₀) *
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f y : ℂ))
    let raw := original - (law.fiberLaw (principalResidueLabel q)).complexMean (fun a => weight a * target a)
    let clipped := original - (law.fiberLaw (principalResidueLabel q)).complexMean
      (fun a => weight a * (allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y * target a))
    clipped = allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y * raw ∧ ‖clipped‖ ≤ ‖raw‖ := by
  intro law original raw clipped
  have he : clipped = allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y * raw := by
    exact supportMask_weighted_complexMean_difference law (law.fiberLaw (principalResidueLabel q))
      (principalResidueLabel q) weight
      (fun y₀ => (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f y : ℂ))
      target (allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y)
      (fun y₀ => allocatedProductSiteCutoff_fixes_source B U b S rowSets o hb bW d r hr hR hσ T hT
        hsource hradius C hC hchart hbudget hσ1 x y₀ q f hf y)
  refine ⟨he, ?_⟩
  rw [he, norm_mul]
  exact (mul_le_mul_of_nonneg_right (allocatedProductSiteCutoff_norm B U b S rowSets o hb bW d r hr y)
    (norm_nonneg raw)).trans_eq (one_mul _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α]
variable (rowSets : Fin m → Finset (Finset α))

noncomputable def allocatedProductIdealSiteRadius : ℝ≥0 :=
  ⟨1 + ∑ j : Fin m, (rowSets j).card * allocatedIdealCoverSupport (G := G) B rowSets j,
    add_nonneg zero_le_one (Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (allocatedIdealCoverSupport_nonneg B rowSets j)))⟩

theorem allocatedProductIdealSiteRadius_one_le : 1 ≤ allocatedProductIdealSiteRadius (G := G) B rowSets := by
  change (1 : ℝ) ≤ 1 + ∑ j : Fin m, (rowSets j).card * allocatedIdealCoverSupport (G := G) B rowSets j
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (allocatedIdealCoverSupport_nonneg B rowSets j)))

theorem allocatedProductIdealSiteRadius_pos : 0 < allocatedProductIdealSiteRadius (G := G) B rowSets :=
  zero_lt_one.trans_le (allocatedProductIdealSiteRadius_one_le B rowSets)

theorem allocatedProductIdealSiteRadius_dominates (j : Fin m) :
    (rowSets j).card * allocatedIdealCoverSupport (G := G) B rowSets j ≤
      allocatedProductIdealSiteRadius (G := G) B rowSets := by
  change (rowSets j).card * allocatedIdealCoverSupport (G := G) B rowSets j ≤
    1 + ∑ k : Fin m, (rowSets k).card * allocatedIdealCoverSupport (G := G) B rowSets k
  exact (Finset.single_le_sum
    (f := fun k : Fin m => (rowSets k).card * allocatedIdealCoverSupport (G := G) B rowSets k)
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (allocatedIdealCoverSupport_nonneg B rowSets k))
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)

variable [DecidableEq α]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets

theorem allocatedProductSiteCutoff_fixes_physical_ideal
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ finiteRowChartRadius 1 (Fintype.card (I j)) (C j) (2 * (radius : ℝ)))
    (x : G → IntegerScalarCubeBox α S.value)
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (q : ℕ) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (y : EuclideanJetLayers U rowTypes) :
    allocatedProductSiteCutoff B U b S rowSets o hb bW d radius
        (allocatedProductIdealSiteRadius_pos B rowSets) y *
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y : ℂ) =
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y : ℂ) := by
  have hbudget (j : Fin m) :
      C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (radius : ℝ) * R j)) ≤ 1 / 4 := by
    simpa only [Nat.cast_one, one_mul] using
      finiteRowChartRadius_budget 1 (Fintype.card (I j)) (hC j)
        (mul_nonneg (by norm_num) (radius).coe_nonneg) (hR j).le (hsmall j)
  exact allocatedProductSiteCutoff_fixes_source B U b S rowSets o hb bW d radius
    (allocatedProductIdealSiteRadius_pos B rowSets) hR hσ
    (allocatedIdealCoverSupport (G := G) B rowSets)
    (allocatedIdealCoverSupport_nonneg B rowSets) (allocatedIdealCoverSupport_inactive B rowSets)
    (allocatedProductIdealSiteRadius_dominates B rowSets) C hC hchart hbudget hσ1 x y₀ q
    (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
    (allocatedPhysicalLongIdeal_cover_support B U b hR S rowSets δ hδ hδ1) y

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedBooleanRowsSampling
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

def AllocatedBooleanRowsSampling (m dim K : ℕ) (O : Fin m → Type)
    [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset (Fin dim)) : Prop :=
    ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d]
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (_hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R₀ σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R₀ σ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (laws : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      PMF (CoefficientJetAxisRow O a.val))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (_hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (_bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ L : ℝ} (_hδ : 0 < δ) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ L)
    (_hδL : δ⁻¹ ≤ Real.exp L),
    (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedErrorKernelCap B U b S (O := O) η A V ≤ Real.exp P →
    let g := allocatedProbabilityMajorant B U b S o laws η A d
    let M := (η : ℝ) * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => g (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z))) ≤ M + 2 * δ + ε

theorem exists_allocated_standard_rows_sampling (m dim : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ AllocatedBooleanRowsSampling m dim K
      (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) (fun _ => Subtype.val) := by
  obtain ⟨K, hK, htest⟩ := exists_allocated_probability_sampled_mass m dim
  refine ⟨K, hK, ?_⟩
  simpa only [AllocatedBooleanRowsSampling, physicalCubeRowSample_standard] using @htest

theorem exists_allocated_boolean_rows_sampling (m dim : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ inst : ∀ j : Fin m,
      Fintype {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)},
      @AllocatedBooleanRowsSampling m dim K
        (fun j => {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)})
        inst (fun _ => Subtype.val) := by
  obtain ⟨K, hK, htest⟩ := exists_allocated_standard_rows_sampling m dim
  refine ⟨K, hK, ?_⟩
  intro inst
  exact boundedBooleanJetRows_family_transport (fun j : Fin m => j.val + 1)
    (fun O _ rows => AllocatedBooleanRowsSampling m dim K O rows) (@htest) inst

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedProductSiteSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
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
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "pointCap" => (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))

include hR hC hchart in
theorem allocatedProductSiteCutoff_small_representatives
    (y : EuclideanJetLayers U rowTypes)
    (hne : allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y ≠ 0) :
    ∃ w : Finset α → MixedCoveredJetSource I single E n d,
      (∀ s, siteChart (w s) = coveredRowsSiteValue rowSets U y s) ∧
      (∀ s j, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (mixedCoveredJetCoordinates U o d (w s) j ()).1‖ ≤ pointCap j) := by
  have hs (s : Finset α) : allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1)
      (coveredRowsSiteValue rowSets U y s) ≠ 0 := by
    intro he
    apply hne
    unfold allocatedProductSiteCutoff
    exact Finset.prod_eq_zero (Finset.mem_univ s) he
  have hex (s : Finset α) : ∃ w : MixedCoveredJetSource I single E n d,
      siteChart w = coveredRowsSiteValue rowSets U y s ∧
      ∀ j, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (mixedCoveredJetCoordinates U o d w j ()).1‖ ≤ pointCap j := by
    have hmem : coveredRowsSiteValue rowSets U y s ∈ siteChart '' siteRegion := by
      by_contra he
      apply hs s
      unfold allocatedBufferedSiteChartFactor
      exact restrictedComplexChartDensity_zero _ _ _ _ he
    obtain ⟨w, hw, hwy⟩ := hmem
    have hraw : allocatedBufferedMixedSiteFactor B U b S r hr (fun _ => 1)
        (fun j => mixedArrayRegroup _ _ _ (w.1 j) ()) ≠ 0 := by
      intro he
      apply hs s
      rw [← hwy, allocatedBufferedSiteChartFactor, restrictedComplexChartDensity_apply _ _ _ _
        (mixedCoveredJetChart_injOn U o b hb bW d
          (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
          (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hw,
        Complex.ofReal_one, one_mul, he]
    refine ⟨w, hwy, ?_⟩
    intro j
    exact allocatedBufferedMixedSiteFactor_nonzero_point_bound B U b S r hr (fun _ => 1)
      hR o (fun j => mixedArrayRegroup _ _ _ (w.1 j) ()) hraw C hC hchart j
  choose w hw hp using hex
  exact ⟨w, hw, hp⟩

include hR hC hchart in
theorem allocatedProductSiteCutoff_sites_quarter
    (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) * pointCap j) ≤ 1 / 4)
    (z : MixedCoveredJetSource I rowTypes E n d)
    (hz : z ∈ mixedCoveredJetRegion (E := E) U o b d
      (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j)))
    (hne : allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr (chart z) ≠ 0)
    (s : Finset α) :
    mixedCoveredRowsSiteValue rowSets d z s ∈ siteRegion := by
  obtain ⟨w, hw, hp⟩ := allocatedProductSiteCutoff_small_representatives B U b S rowSets o hb bW d r hr
    hR C hC hchart (chart z) hne
  apply mixedCoveredRowsOfSites_reconstructed_quarter rowSets d U o b hb bW z hz w hw pointCap _ hp hbudget s
  intro j
  exact mul_nonneg (hC j) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR j).le))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedProductRadiusBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

noncomputable def allocatedProductGridRadius (C : Fin m → ℝ) (j : Fin m) : ℝ :=
  finiteRowChartRadius (((rowSets j).card + 1) * Fintype.card (Finset α))
    (Fintype.card (I j)) (C j) (2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ))

theorem allocatedProductGridRadius_pos (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (j : Fin m) :
    0 < allocatedProductGridRadius (G := G) B rowSets C j :=
  finiteRowChartRadius_pos _ _ (hC j)
    (mul_nonneg (by norm_num) (allocatedProductIdealSiteRadius (G := G) B rowSets).coe_nonneg)

theorem allocatedProductGridRadius_recovery_budget
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) {R : Fin m → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets C j) (j : Fin m) :
    ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) *
        (2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) * R j)))) ≤ 1 / 4 := by
  have h := finiteRowChartRadius_budget (((rowSets j).card + 1) * Fintype.card (Finset α))
    (Fintype.card (I j)) (hC j)
    (mul_nonneg (by norm_num) (allocatedProductIdealSiteRadius (G := G) B rowSets).coe_nonneg)
    (hR j) (hsmall j)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using h

theorem allocatedProductGridRadius_source_budget
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) {R : Fin m → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets C j) (j : Fin m) :
    C j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) * R j)) ≤ 1 / 4 := by
  have hcard : (1 : ℝ) ≤ Fintype.card (Finset α) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨(∅ : Finset α)⟩)
  have hrow : (0 : ℝ) ≤ (rowSets j).card := Nat.cast_nonneg _
  have hfactor : (1 : ℝ) ≤ ((rowSets j).card + 1 : ℝ) * Fintype.card (Finset α) := by nlinarith
  have hc : 0 ≤ C j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) * R j)) :=
    mul_nonneg (hC j) (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by norm_num) (allocatedProductIdealSiteRadius (G := G) B rowSets).coe_nonneg) (hR j)))
  have h := mul_le_mul_of_nonneg_right hfactor hc
  have hb := allocatedProductGridRadius_recovery_budget B rowSets C hC hR hsmall j
  simp only [one_mul, mul_assoc] at h hb ⊢
  exact h.trans hb

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedWholeProfileEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal

def booleanJointLogEnvelope {A : Type*} [Semiring A] (d : ℕ) (t : A) : A :=
  t + t * (booleanInverseLogEnvelope d t + booleanDerivativeLogEnvelope d t + booleanWeightLogEnvelope d t)

def booleanParameterLogEnvelope {A : Type*} [Semiring A] (d : ℕ) (t : A) : A :=
  3 * t + t * d * (t + 1) + 2

def booleanRegularizationLogEnvelope {A : Type*} [Semiring A] (d : ℕ) (t : A) : A :=
  let J := booleanJointLogEnvelope d t
  let V := booleanParameterLogEnvelope d t
  (2 * (2 * t + 5 * J + 1 + t + 3) + 2) +
    (6 * ((t + 5 * J + 6) + J + (2 * V + 2 * (d + 1) + (d + t + (d : A) * d) + 2) + t + t + 3) + 8)

theorem booleanJointLogEnvelope_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ booleanJointLogEnvelope d t := by
  obtain ⟨_, hi, hd, hw⟩ := booleanAxisLogEnvelopes_nonneg d ht
  unfold booleanJointLogEnvelope
  positivity

theorem jointBooleanLogs_le_envelope {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ i, Fintype (B i)] [∀ i, Fintype (O i)]
    (d : ℕ) (h : D → ℕ) (hα : Fintype.card α ≤ d)
    (hfixed : ∀ i, Fintype.card (O i) ≤ d ∧ h i ≤ d ∧
      cubeMinorVariableCount (O i) α (h i) ≤ d ∧ cubeMinorDegree (O i) (h i) ≤ d)
    {P E t : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hPt : P ≤ t) (hEt : E ≤ t)
    (hD : (Fintype.card D : ℝ) ≤ t) (hB : ∀ i, (Fintype.card (B i) : ℝ) ≤ t) :
    jointBooleanInverseLog (O := O) (α := α) h P E ≤ booleanJointLogEnvelope d t ∧
      jointBooleanDerivativeLog (B := B) (O := O) (α := α) h P ≤ booleanJointLogEnvelope d t ∧
      jointBooleanWeightLog (B := B) (O := O) (α := α) h P E ≤ booleanJointLogEnvelope d t := by
  have ht := hP.trans hPt
  obtain ⟨_, hi, hd, hw⟩ := booleanAxisLogEnvelopes_nonneg d ht
  have hrow (i : D) := booleanAxisLogs_le_envelopes (B i) (O i) α d (h i)
    (hfixed i).1 hα (hfixed i).2.1 (hfixed i).2.2.1 (hfixed i).2.2.2 hP hE hPt hEt (hB i)
  let K := booleanInverseLogEnvelope d t + booleanDerivativeLogEnvelope d t + booleanWeightLogEnvelope d t
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hiK : booleanInverseLogEnvelope d t ≤ K := by dsimp [K]; linarith
  have hdK : booleanDerivativeLogEnvelope d t ≤ K := by dsimp [K]; linarith
  have hwK : booleanWeightLogEnvelope d t ≤ K := by dsimp [K]; linarith
  have hsum (f : D → ℝ) (hf : ∀ i, f i ≤ K) :
      (Fintype.card D : ℝ) + ∑ i, f i ≤ booleanJointLogEnvelope d t := by
    calc
      _ ≤ t + ∑ _i : D, K := add_le_add hD (Finset.sum_le_sum (fun i _ => hf i))
      _ = t + Fintype.card D * K := by simp
      _ ≤ t + t * K := add_le_add le_rfl (mul_le_mul_of_nonneg_right hD hK)
  exact ⟨hsum _ (fun i => (hrow i).1.trans hiK),
    hsum _ (fun i => (hrow i).2.1.trans hdK), hsum _ (fun i => (hrow i).2.2.trans hwK)⟩

theorem exists_physicalIdealLogs_dimension_bound (d : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {D α : Type*} [Fintype D] [Fintype α]
        {B O : D → Type*} [∀ i, Fintype (B i)] [∀ i, Fintype (O i)]
        (G Z : Type*) [Fintype G] [Fintype Z] (h : D → ℕ) (degree : ℕ),
        Fintype.card α ≤ d → degree ≤ d →
        (∀ i, Fintype.card (O i) ≤ d ∧ h i ≤ d ∧
          cubeMinorVariableCount (O i) α (h i) ≤ d ∧ cubeMinorDegree (O i) (h i) ≤ d) →
        ∀ (A T : ℝ≥0) {R E W : ℝ}, 0 ≤ R → 0 ≤ E → 0 ≤ W →
        (Fintype.card D : ℝ) ≤ R → (∑ i, (Fintype.card (B i) : ℝ)) ≤ R →
        (Fintype.card (Σ i, O i) : ℝ) ≤ R →
        (Fintype.card (JointBlockParameter B h α) : ℝ) ≤ R →
        (Fintype.card Z : ℝ) ≤ R → (Fintype.card (SamplerTupleIndex G B h) : ℝ) ≤ R →
        physicalIdealSmoothingLog (B := B) (O := O) (α := α) h A T E W ≤
            (R + A + T + E + W + a) ^ a ∧
          physicalIdealTailLog (B := B) (O := O) (α := α) G Z h A T degree E W ≤
            (R + A + T + E + W + a) ^ a := by
  let poly : Polynomial ℕ := booleanRegularizationLogEnvelope d (Polynomial.X + 10)
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro D α _ _ B O _ _ G Z _ _ h degree hα hdegree hfixed A T R E W hR hE hW
    hD hB hO hJoint hZ hSampler
  let t : ℝ := R + A + T + E + W + 10
  let P := unitProfileCoefficientLog (B := B) A T
  let E₀ := E + W + 4
  let E₁ := E₀ + Fintype.card D + 3
  let J := booleanJointLogEnvelope d t
  let V := booleanParameterLogEnvelope d t
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hRt : R ≤ t := by dsimp [t]; linarith [A.coe_nonneg, T.coe_nonneg]
  have hP : 0 ≤ P := unitProfileCoefficientLog_nonneg (B := B) A T
  have hPt : P ≤ t := by dsimp [P, unitProfileCoefficientLog, t]; linarith [A.coe_nonneg, T.coe_nonneg]
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hE₁ : 0 ≤ E₁ := by dsimp [E₁]; positivity
  have hE₀t : E₀ ≤ t := by dsimp [E₀, t]; linarith [A.coe_nonneg, T.coe_nonneg]
  have hE₁t : E₁ ≤ t := by dsimp [E₁, E₀, t]; linarith [A.coe_nonneg, T.coe_nonneg]
  have hBt (i : D) : (Fintype.card (B i) : ℝ) ≤ t :=
    (Finset.single_le_sum (fun j _ => Nat.cast_nonneg (α := ℝ) (Fintype.card (B j)))
      (Finset.mem_univ i)).trans (hB.trans hRt)
  obtain ⟨hInv, hDer, hWeight⟩ := jointBooleanLogs_le_envelope d h hα hfixed hP hE₁ hPt hE₁t
    (hD.trans hRt) hBt
  have hJ : 0 ≤ J := booleanJointLogEnvelope_nonneg d ht
  have hV : 0 ≤ V := by dsimp [V, booleanParameterLogEnvelope]; positivity
  have hTranslation : jointBooleanTranslationLog (B := B) (O := O) (α := α) h P E₁ ≤
      2 * t + 5 * J + 1 := by
    dsimp only [jointBooleanTranslationLog]
    linarith [hO.trans hRt, hJoint.trans hRt]
  have hPerturbation : jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E₁ ≤
      t + 5 * J + 6 := by
    dsimp only [jointBooleanPerturbationLog]
    linarith [hJoint.trans hRt]
  have hParameter : samplerParameterLog G Z α (B := B) h ≤ V := by
    have hsum : (∑ i, (h i : ℝ) * ((Fintype.card (SamplerTupleIndex G B h) : ℝ) + 1)) ≤
        t * d * (t + 1) := by
      calc
        _ ≤ ∑ _i : D, (d : ℝ) * (t + 1) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul (Nat.cast_le.mpr (hfixed i).2.1)
            (add_le_add (hSampler.trans hRt) le_rfl) (by positivity) (Nat.cast_nonneg _)
        _ = Fintype.card D * ((d : ℝ) * (t + 1)) := by simp
        _ ≤ t * ((d : ℝ) * (t + 1)) := mul_le_mul_of_nonneg_right (hD.trans hRt) (by positivity)
        _ = _ := by ring
    dsimp only [samplerParameterLog, V, booleanParameterLogEnvelope]
    linarith [hZ.trans hRt, hJoint.trans hRt, hD.trans hRt]
  have hJet : booleanJetMassLog (Fintype.card α) degree P ≤ (d : ℝ) + t + d * d := by
    have hαr : (Fintype.card α : ℝ) ≤ d := Nat.cast_le.mpr hα
    have hdr : (degree : ℝ) ≤ d := Nat.cast_le.mpr hdegree
    unfold booleanJetMassLog
    gcongr
  let smooth := 2 * (2 * t + 5 * J + 1 + t + 3) + 2
  let tail := 6 * ((t + 5 * J + 6) + J +
    (2 * V + 2 * (d + 1) + ((d : ℝ) + t + d * d) + 2) + t + t + 3) + 8
  have hSmooth : physicalIdealSmoothingLog (B := B) (O := O) (α := α) h A T E W ≤ smooth := by
    change 2 * (jointBooleanTranslationLog (B := B) (O := O) (α := α) h P E₁ + E₀ + 3) + 2 ≤ smooth
    dsimp only [smooth]
    linarith
  have hTail : physicalIdealTailLog (B := B) (O := O) (α := α) G Z h A T degree E W ≤ tail := by
    change 6 * (jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E₁ +
      jointBooleanInverseLog (O := O) (α := α) h P E₁ +
      (2 * samplerParameterLog G Z α (B := B) h + 2 * ((degree : ℝ) + 1) +
        booleanJetMassLog (Fintype.card α) degree P + 2) + Fintype.card (Σ i, O i) + E₀ + 3) + 8 ≤ tail
    have hdr : (degree : ℝ) ≤ d := Nat.cast_le.mpr hdegree
    dsimp only [tail]
    linarith [hO.trans hRt]
  have hSmooth0 : 0 ≤ smooth := by dsimp [smooth]; positivity
  have hTail0 : 0 ≤ tail := by dsimp [tail]; positivity
  have hTotal : smooth + tail ≤ (R + A + T + E + W + a) ^ a := by
    simpa [poly, booleanRegularizationLogEnvelope, booleanJointLogEnvelope,
      booleanParameterLogEnvelope, booleanInverseLogEnvelope, booleanDerivativeLogEnvelope,
      booleanWeightLogEnvelope, booleanMinorLogEnvelope, t, J, V, smooth, tail,
      Polynomial.eval₂_pow] using hpoly (R + A + T + E + W) (by positivity)
  exact ⟨hSmooth.trans ((le_add_of_nonneg_right hTail0).trans hTotal),
    hTail.trans ((le_add_of_nonneg_left hSmooth0).trans hTotal)⟩

end Erdos3

end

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
variable (rowSets : Fin m → Finset (Finset α))
local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (q : ℕ) [NeZero q]
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))

variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
variable (CM Cf : ℝ≥0) (hCM : 1 ≤ (CM : ℝ)) (hfb : ∀ v, |f v| ≤ Cf)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable (P δ Λ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "trueCap" => allocatedGridFamilyCap B (rowFamily) P + 1
local notation "halfAccuracy" => uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j))) trueCap pointTolerance / 2
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B α (ig (Subtype.val a)))
local notation "cap" => (fun a : activeAxes => allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))))
local notation "siteH" => (fun a : activeAxes =>
  allocatedNaturalSiteRadius (G := G) B (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a))) (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "bias" => (fun a : activeAxes => positiveModerateRetainedBias (Fin.val (Sigma.fst (ig (Subtype.val a))))
  (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) ((layerTailDegree m + 2) * Finset.card (rowSets (Sigma.fst (ig (Subtype.val a)))))
  P ((torus) a : ℝ) ((2 * ((torus) a : ℝ)) ^ Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) halfAccuracy)
local notation "freq" => (fun a : activeAxes => Real.toNNReal (positiveRetainedFrequencyBound
  (Fin.val (Sigma.fst (ig (Subtype.val a)))) (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) P ((torus) a : ℝ) ((bias) a)))
local notation "approximation" => allocatedActiveSiteApproximation B U b S rowSets
local notation "difference" => (fun e => allocatedSelectedConditionalError B U b hR hσ S x (rows) hb o bW d q y₀ hcell
  active f (approximation e) volumeN)
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x (rows)
  q (principalResidueLabel q y₀) hcell
local notation "amplitude" => Real.toNNReal (coefficientDeckPeriodCap (O) Q q) *
  CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
local notation "windowLaw" => allocatedGridWindowPMF B U b S (O) active
  (allocatedGridSiteWindow B rowSets U b S) laws
  (fun a _ => allocatedGridSiteWindow_nonempty B rowSets U b S a)

include hCM hfb hm hq hsize in
theorem exists_allocated_active_site_probability_majorant
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hP : 1 ≤ P) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (hHΛ : ∀ a, (siteH) a ≤ Real.exp Λ)
    (hδΛ : ∀ a, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Λ)
    (hLΛ : ∀ a, ((CircleFourier.characterLipConstant * ((rowSets (ig a.val).1).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Λ)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    ∃ e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α),
      allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M e ∧
      ∀ y, ‖difference e y‖ ≤ allocatedProbabilityMajorant B U b S o windowLaw
        (Real.toNNReal δ) amplitude d y := by
  have ht := allocatedSitePointTolerance_spec (G := G) B rowSets hδ
  obtain ⟨e, hbE, he⟩ := exists_allocated_joint_site_expansion B U b hR hσ S q
    (principalResidueLabel q y₀) hcell (rowFamily) (fun a : activeAxes => ig a.val) P pointTolerance Λ M
    hP ht.1 hΛ ((allocatedGridIntegerAxis_injective B U b S).comp Subtype.val_injective)
    (fun a => allocatedGridIntegerAxis_grid B U b S a.val) (fun a => a.property)
    hgamma hq hsize L hL hcP hsP hM (fun a => hrows (ig a.val).1) hB hHΛ hδΛ hLΛ
  have hpoint := allocatedActiveSiteApproximation_error B U b hR hσ S rowSets q
    (principalResidueLabel q y₀) hcell e he x
  have hzero (z : (a : activeAxes) → CoefficientJetAxisRow (O) a.val.val)
      (hz : ∃ a, z a ∉ allocatedGridSiteWindow B rowSets U b S a.val) :=
    And.intro
      (allocatedActiveGridMass_zero_off_site_window B U b hR hσ S rowSets x q
        (principalResidueLabel q y₀) hcell hq hsize hrows z hz)
      (allocatedActiveSiteApproximation_zero B U b hR S rowSets e hrows
        (fun a => (hbE a).support) z hz)
  have hbudget := allocatedActiveSiteWindow_error_budget B rowSets U b S hR hδ
  have hδcast : (Real.toNNReal δ : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  refine ⟨e, hbE, ?_⟩
  intro y
  exact allocatedSelectedConditionalError_le_probability_majorant B U b hR hσ S x (rows)
    hb o bW d q y₀ hcell active (allocatedGridSiteWindow B rowSets U b S)
    f CM Cf hCM hfb hm hperiod (approximation e)
    (allocatedActiveNaturalVolume_pos B U b hR S rowSets) ht.1.le hzero hpoint
    (fun a _ => allocatedGridSiteWindow_nonempty B rowSets U b S a)
    (Real.toNNReal δ) (by simpa only [hδcast] using hbudget) C V hC hV y

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

@[instance_reducible]
noncomputable def fullBooleanRowSetFintype (dim degree : ℕ) :
    Fintype {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) degree} :=
  Finset.Subtype.fintype _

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
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))

variable (hq : 0 < q) (hsize : (Fintype.card (Fin dim) + 1) * q ≤ S.value)
variable (P δ Λ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "trueCap" => allocatedGridFamilyCap B (rowFamily) P + 1
local notation "halfAccuracy" => uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j))) trueCap pointTolerance / 2
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "cap" => (fun a : activeAxes => allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))))
local notation "siteH" => (fun a : activeAxes =>
  allocatedNaturalSiteRadius (G := G) B (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a))) (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "bias" => (fun a : activeAxes => positiveModerateRetainedBias (Fin.val (Sigma.fst (ig (Subtype.val a))))
  (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) ((layerTailDegree m + 2) * Finset.card (rowSets (Sigma.fst (ig (Subtype.val a)))))
  P ((torus) a : ℝ) ((2 * ((torus) a : ℝ)) ^ Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) halfAccuracy)
local notation "freq" => (fun a : activeAxes => Real.toNNReal (positiveRetainedFrequencyBound
  (Fin.val (Sigma.fst (ig (Subtype.val a)))) (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) P ((torus) a : ℝ) ((bias) a)))
include hq hsize in
theorem exists_allocated_active_site_uniform_majorant
    (hP : 1 ≤ P) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (hHΛ : ∀ a, (siteH) a ≤ Real.exp Λ)
    (hδΛ : ∀ a, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Λ)
    (hLΛ : ∀ a, ((CircleFourier.characterLipConstant * ((rowSets (ig a.val).1).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card (Fin dim) : ℝ≥0) ≤ Real.exp Λ) :
    ∃ e : activeAxes → ScalarSiteExpansion.{0,0} (Finset (Fin dim)),
      allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M e ∧
      ∀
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
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    let error := allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows)
      hb o bW d q y₀ hcell (allocatedActiveGrid B U b S) f
      (allocatedActiveSiteApproximation B U b S rowSets e)
      (allocatedActiveNaturalVolume B U b S rowSets)
    let laws := allocatedSupportedGridJetPMF (O := rowTypes) B U b hR hσ S x (rows)
      q (principalResidueLabel q y₀) hcell
    let aux := allocatedGridWindowPMF B U b S (rowTypes) (allocatedActiveGrid B U b S)
      (allocatedGridSiteWindow B rowSets U b S) laws
      (fun a _ => allocatedGridSiteWindow_nonempty B rowSets U b S a)
    ∀ y, ‖error y‖ ≤ allocatedProbabilityMajorant (O := rowTypes) B U b S o aux (Real.toNNReal δ) A d y := by
  have hrows (j : Fin m) (t : Finset (Fin dim)) (ht : t ∈ rowSets j) : t.card ≤ j.val + 1 :=
    (mem_boundedBooleanJetRows (j.val + 1) t).mp ht
  have ht := allocatedSitePointTolerance_spec (G := G) B rowSets hδ
  obtain ⟨e, hbE, he⟩ := exists_allocated_joint_site_expansion B U b hR hσ S q
    (principalResidueLabel q y₀) hcell (rowFamily) (fun a : activeAxes => ig a.val) P pointTolerance Λ M
    hP ht.1 hΛ ((allocatedGridIntegerAxis_injective B U b S).comp Subtype.val_injective)
    (fun a => allocatedGridIntegerAxis_grid B U b S a.val) (fun a => a.property)
    hgamma hq hsize L hL hcP hsP hM (fun a => hrows (ig a.val).1) hB hHΛ hδΛ hLΛ
  refine ⟨e, hbE, ?_⟩
  intro x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV A error laws aux
  have hpoint := allocatedActiveSiteApproximation_error B U b hR hσ S rowSets q
    (principalResidueLabel q y₀) hcell e he x
  have hzero (z : (a : activeAxes) → CoefficientJetAxisRow (rowTypes) a.val.val)
      (hz : ∃ a, z a ∉ allocatedGridSiteWindow B rowSets U b S a.val) :=
    And.intro
      (allocatedActiveGridMass_zero_off_site_window B U b hR hσ S rowSets x q
        (principalResidueLabel q y₀) hcell hq hsize hrows z hz)
      (allocatedActiveSiteApproximation_zero B U b hR S rowSets e hrows
        (fun a => (hbE a).support) z hz)
  have hbudget := allocatedActiveSiteWindow_error_budget B rowSets U b S hR hδ
  have hδcast : (Real.toNNReal δ : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  have herror := allocatedSelectedConditionalError_le_probability_majorant (O := rowTypes) B U b hR hσ S x (rows)
    hb o bW d q y₀ hcell (allocatedActiveGrid B U b S) (allocatedGridSiteWindow B rowSets U b S)
    f CM Cf hCM hfb hmask hperiod (allocatedActiveSiteApproximation B U b S rowSets e)
    (allocatedActiveNaturalVolume_pos B U b hR S rowSets) ht.1.le hzero hpoint
    (fun a _ => allocatedGridSiteWindow_nonempty B rowSets U b S a)
    (Real.toNNReal δ) (by simpa only [hδcast] using hbudget) C V hC hV
  simpa only [A, error, laws, aux] using herror

include hq hsize in
theorem exists_allocated_active_site_uniform_sampled_error
    (hP : 1 ≤ P) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (hHΛ : ∀ a, (siteH) a ≤ Real.exp Λ)
    (hδΛ : ∀ a, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Λ)
    (hLΛ : ∀ a, ((CircleFourier.characterLipConstant * ((rowSets (ig a.val).1).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card (Fin dim) : ℝ≥0) ≤ Real.exp Λ) :
    ∃ e : activeAxes → ScalarSiteExpansion.{0,0} (Finset (Fin dim)),
      allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M e ∧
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
      hb o bW d q y₀ hcell (allocatedActiveGrid B U b S) f
      (allocatedActiveSiteApproximation B U b S rowSets e)
      (allocatedActiveNaturalVolume B U b S rowSets)
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z))‖)
        ≤ mass + 2 * δFourier + ε := by
  obtain ⟨e, hbE, hmajorant⟩ := exists_allocated_active_site_uniform_majorant
    B U b hR hσ S q y₀ hcell hq hsize P δ Λ M hP hδ hΛ hgamma L hL hcP hsP hM hB hHΛ hδΛ hLΛ
  refine ⟨e, hbE, ?_⟩
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP error mass
  let laws := allocatedSupportedGridJetPMF (O := rowTypes) B U b hR hσ S x (rows)
    q (principalResidueLabel q y₀) hcell
  let aux := allocatedGridWindowPMF B U b S (rowTypes) (allocatedActiveGrid B U b S)
    (allocatedGridSiteWindow B rowSets U b S) laws
    (fun a _ => allocatedGridSiteWindow_nonempty B rowSets U b S a)
  have hδcast : (Real.toNNReal δ : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  have herror := @hmajorant x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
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

include hq hsize in
theorem exists_allocated_active_site_sampled_error
    (hP : 1 ≤ P) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (hHΛ : ∀ a, (siteH) a ≤ Real.exp Λ)
    (hδΛ : ∀ a, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Λ)
    (hLΛ : ∀ a, ((CircleFourier.characterLipConstant * ((rowSets (ig a.val).1).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card (Fin dim) : ℝ≥0) ≤ Real.exp Λ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ e : activeAxes → ScalarSiteExpansion.{0,0} (Finset (Fin dim)),
      allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M e ∧
      ∀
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
      hb o bW d q y₀ hcell (allocatedActiveGrid B U b S) f
      (allocatedActiveSiteApproximation B U b S rowSets e)
      (allocatedActiveNaturalVolume B U b S rowSets)
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z))‖)
        ≤ mass + 2 * δFourier + ε := by
  obtain ⟨K, hK, hSampling⟩ :=
    exists_allocated_boolean_rows_sampling.{uX,uJ,uG,uI,uB,uQ} m dim
  obtain ⟨e, hbE, herror⟩ := exists_allocated_active_site_uniform_sampled_error
    B U b hR hσ S q y₀ hcell hq hsize P δ Λ M hP hδ hΛ hgamma L hL hcP hsP hM hB hHΛ hδΛ hLΛ
  refine ⟨K, hK, e, hbE, ?_⟩
  exact @herror K (@hSampling (fun j => Finset.Subtype.fintype (rowSets j)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

attribute [local instance 2000] fullBooleanRowSetFintype

theorem allocatedBlock_card_sum_le_variables {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] :
    (∑ a, (Fintype.card (B a) : ℝ)) ≤ Fintype.card (LayerSamplerVariables G I n B) := by
  let f : (Σ a, B a) → PrincipalTupleIndex B (layerSamplerDegree I n) :=
    fun x => ⟨x.1, x.2, ⟨0, Nat.succ_pos _⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact congrArg (fun z : PrincipalTupleIndex B (layerSamplerDegree I n) =>
      (⟨z.1, z.2.1⟩ : Σ a, B a)) hxy
  have hc := (Fintype.card_le_of_injective f hf).trans (allocatedPrincipalIndex_card_le_variables (G := G) B)
  simpa only [Fintype.card_sigma, Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hc

noncomputable def allocatedBooleanLogDimension (m dim : ℕ) : ℕ :=
  m + dim + 1 + ∑ j : Fin m,
    (Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1)) +
      cubeMinorVariableCount (BoundedBooleanJet (Fin dim) (j.val + 1)) (Fin dim) (j.val + 1) +
      cubeMinorDegree (BoundedBooleanJet (Fin dim) (j.val + 1)) (j.val + 1))

theorem allocatedBooleanLogDimension_bounds (m dim : ℕ) :
    m ≤ allocatedBooleanLogDimension m dim ∧ dim ≤ allocatedBooleanLogDimension m dim ∧
      ∀ j : Fin m,
        Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1)) ≤ allocatedBooleanLogDimension m dim ∧
        j.val + 1 ≤ allocatedBooleanLogDimension m dim ∧
        cubeMinorVariableCount (BoundedBooleanJet (Fin dim) (j.val + 1)) (Fin dim) (j.val + 1) ≤
          allocatedBooleanLogDimension m dim ∧
        cubeMinorDegree (BoundedBooleanJet (Fin dim) (j.val + 1)) (j.val + 1) ≤
          allocatedBooleanLogDimension m dim := by
  let f := fun j : Fin m => Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1)) +
    cubeMinorVariableCount (BoundedBooleanJet (Fin dim) (j.val + 1)) (Fin dim) (j.val + 1) +
    cubeMinorDegree (BoundedBooleanJet (Fin dim) (j.val + 1)) (j.val + 1)
  change m ≤ m + dim + 1 + (∑ j, f j) ∧ dim ≤ m + dim + 1 + (∑ j, f j) ∧ _
  refine ⟨by omega, by omega, ?_⟩
  intro j
  have hj := j.isLt
  have hs := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  dsimp only [f] at hs
  dsimp only [allocatedBooleanLogDimension]
  omega

theorem exists_allocatedPhysicalIdealLogs_bound (m dim : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)] (A T : ℝ≥0)
        {p E W : ℝ}, 0 ≤ p → 0 ≤ E → 0 ≤ W → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        physicalIdealSmoothingLog (B := B)
            (O := fun i : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (i.1.val + 1))
            (α := Fin dim) (layerSamplerDegree I n) A T E W ≤ (p + A + T + E + W + a) ^ a ∧
          physicalIdealTailLog (B := B)
            (O := fun i : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (i.1.val + 1))
            (α := Fin dim) G (G × Option (Fin dim)) (layerSamplerDegree I n) A T m E W ≤
              (p + A + T + E + W + a) ^ a := by
  obtain ⟨b, _, hbound⟩ := exists_physicalIdealLogs_dimension_bound (allocatedBooleanLogDimension m dim)
  let poly : Polynomial ℕ := (allocatedComparisonDimension m Polynomial.X + Polynomial.X + Polynomial.C b) ^ b
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ A T p E W hp hE hW hdim hvars hI hn
  let jets := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
  have hdimensions := allocatedComparisonDimensions_of_primitive (G := G) B
    (fun j => (Subtype.val : jets j → Finset (Fin dim)))
    (by simpa only [Fintype.card_fin] using hdim) (fun _ => Subtype.val_injective) hp hvars hI hn
  obtain ⟨hmD, hdimD, hfixed⟩ := allocatedBooleanLogDimension_bounds m dim
  have hfixed' (i : LayerSamplerAxis I n) :
      Fintype.card (jets i.1) ≤ allocatedBooleanLogDimension m dim ∧
      layerSamplerDegree I n i ≤ allocatedBooleanLogDimension m dim ∧
      cubeMinorVariableCount (jets i.1) (Fin dim) (layerSamplerDegree I n i) ≤ allocatedBooleanLogDimension m dim ∧
      cubeMinorDegree (jets i.1) (layerSamplerDegree I n i) ≤ allocatedBooleanLogDimension m dim := hfixed i.1
  have hpD := (allocatedComparisonDimension_bounds m hp).2.2.1
  have hBlocks := (allocatedBlock_card_sum_le_variables (G := G) B).trans (hvars.trans hpD)
  have hG : (Fintype.card G : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans hvars
  have hZ : (Fintype.card (G × Option (Fin dim)) : ℝ) ≤ allocatedComparisonDimension m p := by
    have hdim' : (dim : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show dim + 1 ≤ m + 2 by omega)
    calc
      _ = (Fintype.card G : ℝ) * (dim + 1) := by simp
      _ ≤ p * (m + 2 : ℕ) := mul_le_mul hG hdim' (by positivity) hp
      _ = (m + 2 : ℕ) * p := mul_comm _ _
      _ ≤ _ := (allocatedComparisonDimension_bounds m hp).2.2.2.2.2.1
  obtain ⟨hSmooth, hTail⟩ := hbound G (G × Option (Fin dim)) (layerSamplerDegree I n) m
    (by simpa only [Fintype.card_fin] using hdimD) hmD hfixed' A T hdimensions.nonneg hE hW
    hdimensions.axes hBlocks hdimensions.outputs hdimensions.parameters hZ (hvars.trans hpD)
  let s : ℝ := p + A + T + E + W
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hps : p ≤ s := by dsimp [s]; linarith [A.coe_nonneg, T.coe_nonneg]
  have hDmono := allocatedComparisonDimension_mono m hp hps
  have hD0 := hdimensions.nonneg
  have hsum : allocatedComparisonDimension m p + A + T + E + W ≤ allocatedComparisonDimension m s + s := by
    dsimp only [s] at *
    linarith
  have hFinal : (allocatedComparisonDimension m p + A + T + E + W + b) ^ b ≤ (s + a) ^ a := by
    apply (pow_le_pow_left₀ (by positivity) (add_le_add hsum le_rfl) b).trans
    simpa [poly, allocatedComparisonDimension, Polynomial.eval₂_pow] using hpoly s hs
  exact ⟨hSmooth.trans hFinal, hTail.trans hFinal⟩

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

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedWholeProfile_reference_envelope_mass :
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
    (allocatedErrorKernelLip B U b S (O := rowTypes) 1 A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) 1 A V ≤ Real.exp P₀ →
    let mass := A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    let envelope := referenceJetEnvelopeWidths (q := dim) stride (trimmedSpatialRootScale ρ N stride)
    ∀ (base : X → ℤ) (cell : ColumnResiduePattern (Option (Fin dim)) X stride)
      (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S)),
    (0 < ∑' z, selectedResidueSmoothWeight stride {cell} envelope z) ∧
      selectedResidueDensityMass stride {cell} envelope
        (fun z => |allocatedWholeMaskedCoveredProfile (O := rowTypes)
          B U b hR hσ S x (rows) hb o bW d y q f
          (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
            (translatePhysicalCube base (standardPhysicalCubeOutput z)))|)
        ≤ mass + 2 * δFourier + ε := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride N hsize₁ hrank hR₁
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP
    mass envelope base cell y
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
  let laws := allocatedWholeGridJetPMF B U b hR hσ S x (rows) y
  have hmajor := allocatedWholeMaskedProfile_le_probability_majorant B U b hR hσ S x (rows)
    hb o bW d q y f CM Cf hCM hfb (hmask y) hperiod C V hC hV
  obtain ⟨hZ, hbound⟩ := hSampling hP₀ hn hdim U μ ν
    (fun j => translate (fun t => (base t : ℝ)) (p j)) hp'
    (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hmp j))
    d stride hs hS hSP hρ hε hρP hεP hstride (fun t => (N t : ℝ))
    hsize₁ hrank' hR₁ {cell} (Finset.singleton_nonempty cell) envelope hEnvelope hWidth
    B b S o laws hb bW 1 A C V hC hV hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
  refine ⟨hZ, ?_⟩
  have hpoint (z) := physicalCubeRowSample_translate U d (rows) p hmp base (standardPhysicalCubeOutput z)
  have hdom (z) :
      |allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y q f
        (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
          (translatePhysicalCube base (standardPhysicalCubeOutput z)))| ≤
      allocatedProbabilityMajorant B U b S o laws 1 A d
        (physicalCubeRowSample (O := rowTypes) U d (rows)
          (fun j => translate (fun t => (base t : ℝ)) (p j))
          (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hmp j))
          (standardPhysicalCubeOutput z)) := by
    rw [hpoint z]
    exact hmajor _
  exact (selectedResidueDensityMass_mono stride {cell} envelope hEnvelope hZ hdom).trans
    (by simpa only [NNReal.coe_one, one_mul] using hbound)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFullGridChartModelMeasurable
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr

noncomputable def allocatedProductFullGridPrefactor (y : EuclideanJetLayers U rowTypes) : ℂ :=
  cutoff y * (1 / (allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
    (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f y : ℂ))

theorem allocatedProductFullGridPrefactor_zero (y : EuclideanJetLayers U rowTypes)
    (hy : y ∉ chart '' region) :
    allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f y = 0 := by
  have hp : allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f y = 0 := by
    unfold allocatedWholeMaskedGridlessProfile allocatedGridlessCoveredProfile
    exact restrictedChartDensity_zero _ _ _ _ hy
  rw [allocatedProductFullGridPrefactor, hp, Complex.ofReal_zero, mul_zero, mul_zero]

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))

noncomputable def allocatedProductFullGridProfile
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) (y : EuclideanJetLayers U rowTypes) : ℂ :=
  cutoff y * allocatedFullGridSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e y

theorem allocatedProductFullGridProfile_mixed
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    allocatedProductFullGridProfile B U b S rowSets d r hr x hb o bW q y₀ f hR hσ hcell e (chart z) =
      allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f (chart z) *
        allocatedFullGridSiteApproximation B U b S rowSets e
          (allocatedFullGridRowsOfMixed B U b S rowSets z.1) := by
  rw [allocatedProductFullGridProfile,
    allocatedFullGridSiteProfile_mixed B U b S rowSets d hR hσ x hb o bW q y₀ hcell f e z hz]
  unfold allocatedProductFullGridPrefactor allocatedFullGridSiteChartPrefactor
  exact (mul_assoc _ _ _).symm

theorem allocatedProductFullGridProfile_zero
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (y : EuclideanJetLayers U rowTypes) (hy : y ∉ chart '' region) :
    allocatedProductFullGridProfile B U b S rowSets d r hr x hb o bW q y₀ f hR hσ hcell e y = 0 := by
  rw [allocatedProductFullGridProfile, allocatedFullGridSiteProfile,
    allocatedComplexGridMultiplier_zero B U b S rowTypes hb o bW d _ y hy, zero_mul, mul_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr

noncomputable def allocatedFullGridChartModel
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) : EuclideanJetLayers U rowTypes → ℂ :=
  allocatedComplexGridMultiplier B U b S rowTypes hb o bW d
    (allocatedFullGridSiteApproximation B U b S rowSets e)

theorem allocatedFullGridChartModel_mixed
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    allocatedFullGridChartModel B U b S rowSets d hb o bW e (chart z) =
      allocatedFullGridSiteApproximation B U b S rowSets e
        (allocatedFullGridRowsOfMixed B U b S rowSets z.1) :=
  allocatedComplexGridMultiplier_apply B U b S rowTypes hb o bW d _ z hz

theorem allocatedFullGridChartModel_norm_le
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedFullGridChartModel B U b S rowSets d hb o bW e y‖ ≤ ∏ a, Cc a := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedFullGridChartModel_mixed B U b S rowSets d hb o bW e z hz,
      allocatedFullGridSiteApproximation, siteFamilyEval_eq, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun axis _ => (e axis).eval_norm_le (he axis) _ _)
  · rw [allocatedFullGridChartModel, allocatedComplexGridMultiplier_zero B U b S rowTypes hb o bW d _ y hy, norm_zero]
    exact Finset.prod_nonneg (fun a _ => (Finset.sum_nonneg (fun k _ => norm_nonneg _)).trans (he a).coefficient_le)

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))

theorem allocatedProductFullGridProfile_eq_model
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) (y : EuclideanJetLayers U rowTypes) :
    allocatedProductFullGridProfile B U b S rowSets d r hr x hb o bW q y₀ f hR hσ hcell e y =
      allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f y *
        allocatedFullGridChartModel B U b S rowSets d hb o bW e y := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedProductFullGridProfile_mixed B U b S rowSets d r hr x hb o bW q y₀ f hR hσ hcell e z hz,
      allocatedFullGridChartModel_mixed B U b S rowSets d hb o bW e z hz]
  · rw [allocatedProductFullGridProfile_zero B U b S rowSets d r hr x hb o bW q y₀ f hR hσ hcell e y hy,
      allocatedProductFullGridPrefactor_zero B U b S rowSets d r hr x hb o bW q y₀ f y hy, zero_mul]

theorem allocatedProductFullGridProfile_prefactor_error
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (F : EuclideanJetLayers U rowTypes → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (herr : ∀ y, ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f y - F y‖ ≤ η)
    (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedProductFullGridProfile B U b S rowSets d r hr x hb o bW q y₀ f hR hσ hcell e y -
      F y * allocatedFullGridChartModel B U b S rowSets d hb o bW e y‖ ≤ η * ∏ a, Cc a := by
  rw [allocatedProductFullGridProfile_eq_model B U b S rowSets d r hr x hb o bW q y₀ f hR hσ hcell e y,
    ← sub_mul, norm_mul]
  exact mul_le_mul (herr y) (allocatedFullGridChartModel_norm_le B U b S rowSets d hb o bW e he y)
    (norm_nonneg _) hη

end Erdos3.VectorPolynomial

end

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

theorem exists_allocated_product_full_grid_cover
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
  obtain ⟨g, hg, hc, hv⟩ := exists_allocated_cover_site_expansion (G := G)
    (A := gridAxes) (S := Finset (Fin dim)) B U b e ig hR he Q hQ
    o Cforward hforward K hK hb bW
  refine ⟨g, hg, hc, ?_⟩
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

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr

theorem allocatedFullGridChartModel_measurable
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) :
    Measurable (allocatedFullGridChartModel B U b S rowSets d hb o bW e) := by
  let : ∀ a : gridAxes, Countable (CoefficientJetAxisRow rowTypes a.val) := by
    intro a
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · change Countable (rowTypes j → ℤ)
      infer_instance
  let : ∀ a : gridAxes, MeasurableSingletonClass (CoefficientJetAxisRow rowTypes a.val) := by
    intro a
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · change MeasurableSingletonClass (rowTypes j → ℤ)
      infer_instance
  exact allocatedComplexGridMultiplier_measurable B U b S rowTypes hb o bW d _
    (measurable_of_countable _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedProductChartRadius
noncomputable section
namespace OAI

section

namespace Erdos3

theorem finiteRowChartRadius_support_le_inv (rows dim : ℕ) {C T : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) :
    T ≤ (finiteRowChartRadius rows dim C T)⁻¹ := by
  simp only [finiteRowChartRadius, one_div, inv_inv]
  calc
    T ≤ 1 * 1 * 1 * 1 * (T + 1) := by linarith
    _ ≤ 4 * ((rows : ℝ) + 1) * (C + 1) * ((dim : ℝ) + 1) * (T + 1) := by
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) rows, Nat.cast_nonneg (α := ℝ) dim]

namespace VectorPolynomial

def allocatedProductChartLog {A : Type*} [Semiring A] (m : ℕ) (D c : A) : A :=
  4 * ((8 * allocatedIdealCoverInputLog m D c + 14) + 2 * D + 2) + 6

theorem allocatedProductChartLog_bounds (m : ℕ) {D c : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ c) :
    let H := 8 * allocatedIdealCoverInputLog m D c + 14
    let F := H + 2 * D + 2
    0 ≤ H ∧ 0 ≤ F ∧ 2 * D ≤ F ∧ D ≤ F ∧ c ≤ F ∧
      H + 1 ≤ allocatedProductChartLog m D c ∧ 0 ≤ allocatedProductChartLog m D c := by
  obtain ⟨hL, _, _, _, _, hcL⟩ := allocatedIdealCoverInputLog_bounds m hD hc
  dsimp only [allocatedProductChartLog]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem allocatedProductChartLog_mono (m : ℕ) {D c D' c' : ℝ}
    (hD : 0 ≤ D) (hDD : D ≤ D') (hcc : c ≤ c') :
    allocatedProductChartLog m D c ≤ allocatedProductChartLog m D' c' := by
  unfold allocatedProductChartLog allocatedIdealCoverInputLog allocatedSiteCoefficientLog
  gcongr

theorem exists_allocatedProductChartLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {D c : ℝ}, 0 ≤ D → 0 ≤ c →
      allocatedProductChartLog m D c ≤ (D + c + a) ^ a := by
  let poly : Polynomial ℕ := allocatedProductChartLog m Polynomial.X Polynomial.X
  obtain ⟨a, ha, hb⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro D c hD hc
  apply (allocatedProductChartLog_mono m hD (by linarith : D ≤ D + c)
    (by linarith : c ≤ D + c)).trans
  simpa [poly, allocatedProductChartLog, allocatedIdealCoverInputLog, allocatedSiteCoefficientLog,
    Polynomial.eval₂_pow] using hb (D + c) (add_nonneg hD hc)

noncomputable def allocatedProductChartRadius (m : ℕ) (D c : ℝ) : ℝ :=
  Real.exp (-allocatedProductChartLog m D c)

theorem allocatedProductChartRadius_bounds (m : ℕ) {D c : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ c) :
    0 < allocatedProductChartRadius m D c ∧ allocatedProductChartRadius m D c ≤ 1 ∧
      (allocatedProductChartRadius m D c)⁻¹ = Real.exp (allocatedProductChartLog m D c) ∧
      allocatedProductChartRadius m D c ≤
        Real.exp (-(8 * allocatedIdealCoverInputLog m D c + 14 + 1)) := by
  obtain ⟨_, _, _, _, _, hHQ, hQ⟩ := allocatedProductChartLog_bounds m hD hc
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hQ), ?_, ?_⟩
  · simp only [allocatedProductChartRadius, Real.exp_neg, inv_inv]
  · exact Real.exp_le_exp.mpr (neg_le_neg hHQ)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable {D c : ℝ}
variable (hdim : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)
variable (hc : 0 ≤ c) (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ D) (hn : ∀ j, (n j : ℝ) ≤ D)
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCc : ∀ j, C j ≤ Real.exp c)

local notation "H" => 8 * allocatedIdealCoverInputLog m D c + 14
local notation "F" => H + 2 * D + 2

include hdim hc hI hn hC hCc in
theorem allocatedProductIdealSiteRadius_exp_bound :
    2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤ Real.exp F := by
  have hD := hdim.nonneg
  have hde : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hH := (allocatedProductChartLog_bounds m hD hc).1
  have hsupport (j : Fin m) : allocatedIdealCoverSupport (G := G) B rowSets j ≤ Real.exp H :=
    (finiteRowChartRadius_support_le_inv (rowSets j).card (Fintype.card (I j))
      (hC j) (allocatedIdealCoverSupport_nonneg B rowSets j)).trans
      (allocatedIdealCoverRadius_inverse_from_dimensions B rowSets hdim hc hI hn C hC hCc j)
  have hrows (j : Fin m) : ((rowSets j).card : ℝ) ≤ D := by
    simpa only [Fintype.card_coe] using hdim.rows j
  have hsum : (∑ j : Fin m, (rowSets j).card * allocatedIdealCoverSupport (G := G) B rowSets j) ≤
      Real.exp (2 * D + H) := by
    calc
      _ ≤ ∑ _j : Fin m, D * Real.exp H := Finset.sum_le_sum (fun j _ =>
        mul_le_mul (hrows j) (hsupport j) (allocatedIdealCoverSupport_nonneg B rowSets j) hD)
      _ = (m : ℝ) * (D * Real.exp H) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Real.exp D * (Real.exp D * Real.exp H) :=
        mul_le_mul (hdim.degree.trans hde)
          (mul_le_mul_of_nonneg_right hde (Real.exp_pos _).le)
          (mul_nonneg hD (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hradius : (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤
      Real.exp (2 * D + H + 1) := by
    change 1 + ∑ j : Fin m, (rowSets j).card * allocatedIdealCoverSupport (G := G) B rowSets j ≤ _
    exact one_add_le_exp_succ (add_nonneg (mul_nonneg (by norm_num) hD) hH) hsum
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ Real.exp 1 * Real.exp (2 * D + H + 1) :=
      mul_le_mul htwo hradius (allocatedProductIdealSiteRadius (G := G) B rowSets).coe_nonneg (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

include hdim hc hI hn hC hCc in
theorem allocatedProductGridRadius_inv_exp_bound (j : Fin m) :
    (allocatedProductGridRadius (G := G) B rowSets C j)⁻¹ ≤
      Real.exp (allocatedProductChartLog m D c) := by
  obtain ⟨_, hF, h2DF, hDF, hcF, _, _⟩ := allocatedProductChartLog_bounds m hdim.nonneg hc
  have hrows : ((rowSets j).card : ℝ) ≤ D := by
    simpa only [Fintype.card_coe] using hdim.rows j
  have hrowadd : ((rowSets j).card : ℝ) + 1 ≤ Real.exp D := by
    linarith [Real.add_one_le_exp D]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsites : (Fintype.card (Finset α) : ℝ) ≤ Real.exp D := by
    simpa only [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, mul_one] using
      pow_le_exp_mul_of_le_exp (by norm_num : (0 : ℝ) ≤ 2) htwo
        (by norm_num : (0 : ℝ) ≤ 1) (Fintype.card α) hdim.cube
  have hrowcount : ((((rowSets j).card + 1) * Fintype.card (Finset α) : ℕ) : ℝ) ≤ Real.exp F := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact ((mul_le_mul hrowadd hsites (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (show Real.exp D * Real.exp D = Real.exp (2 * D) by rw [← Real.exp_add]; congr 1; ring)).trans
        (Real.exp_le_exp.mpr h2DF)
  have hDexp : D ≤ Real.exp F :=
    (show D ≤ Real.exp D by linarith [Real.add_one_le_exp D]).trans (Real.exp_le_exp.mpr hDF)
  exact finiteRowChartRadius_inv_le_exp
    (((rowSets j).card + 1) * Fintype.card (Finset α)) (Fintype.card (I j))
    (hC j) (mul_nonneg (by norm_num) (allocatedProductIdealSiteRadius (G := G) B rowSets).coe_nonneg)
    hF hrowcount ((hI j).trans hDexp) ((hCc j).trans (Real.exp_le_exp.mpr hcF))
    (allocatedProductIdealSiteRadius_exp_bound B rowSets hdim hc hI hn C hC hCc)

include hdim hc hI hn hC hCc in
theorem allocatedProductChartRadius_le_charts (j : Fin m) :
    allocatedProductChartRadius m D c ≤ allocatedProductGridRadius (G := G) B rowSets C j ∧
      allocatedProductChartRadius m D c ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j ∧
      allocatedProductChartRadius m D c ≤ allocatedIdealCoverRadius (G := G) B rowSets C j := by
  have hgrid := allocatedProductGridRadius_inv_exp_bound B rowSets hdim hc hI hn C hC hCc j
  have hgridPos := allocatedProductGridRadius_pos (G := G) B rowSets C hC j
  have hg := (inv_le_inv₀ (Real.exp_pos (allocatedProductChartLog m D c)) (inv_pos.mpr hgridPos)).2 hgrid
  have hgridLe : allocatedProductChartRadius m D c ≤ allocatedProductGridRadius (G := G) B rowSets C j := by
    simpa only [allocatedProductChartRadius, Real.exp_neg, inv_inv] using hg
  have hcover := allocatedIdealCoverRadius_inverse_from_dimensions B rowSets hdim hc hI hn C hC hCc j
  have hcoverPos := allocatedIdealCoverRadius_pos (G := G) B rowSets C hC j
  have hcInv := (inv_le_inv₀ (Real.exp_pos H) (inv_pos.mpr hcoverPos)).2 hcover
  have hcLe : Real.exp (-H) ≤ allocatedIdealCoverRadius (G := G) B rowSets C j := by
    simpa only [Real.exp_neg, inv_inv] using hcInv
  have hhalf : allocatedProductChartRadius m D c ≤
      allocatedIdealCoverRadius (G := G) B rowSets C j / 2 := by
    apply ((allocatedProductChartRadius_bounds m hdim.nonneg hc).2.2.2).trans
    apply le_trans _ (div_le_div_of_nonneg_right hcLe (by norm_num : (0 : ℝ) ≤ 2))
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp (-(H + 1)) * Real.exp 1 := mul_le_mul_of_nonneg_left htwo (Real.exp_pos _).le
      _ = Real.exp (-H) := by rw [← Real.exp_add]; congr 1; ring
  exact ⟨hgridLe, hhalf.trans (allocatedIdealCoverRadius_half_le_physical B rowSets C hC j),
    hhalf.trans (by linarith)⟩

include hdim hc hI hn hC hCc in
theorem allocatedProductChartRadius_recovery_budget {R : Fin m → ℝ}
    (hR : ∀ j, 0 ≤ R j) (hsmall : ∀ j, R j ≤ allocatedProductChartRadius m D c) (j : Fin m) :
    ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) *
        (2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) * R j)))) ≤ 1 / 4 := by
  exact allocatedProductGridRadius_recovery_budget B rowSets C hC hR
    (fun k => (hsmall k).trans (allocatedProductChartRadius_le_charts B rowSets hdim hc hI hn C hC hCc k).1) j

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedRowSlicedIdealCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped NNReal BigOperators

 theorem coordinateAffine_norm_le_one {I : Type*} [Fintype I]
    (center width : I → ℝ) (hw : ∀ i, |center i| + |width i| ≤ 1)
    (x : I → ℝ) (hx : ‖x‖ ≤ 1) : ‖fun i => center i + width i * x i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  have hi : |x i| ≤ 1 := (norm_le_pi_norm x i).trans hx
  calc
    ‖center i + width i * x i‖ ≤ |center i| + |width i| * |x i| := by
      simpa only [Real.norm_eq_abs, abs_mul] using norm_add_le (center i) (width i * x i)
    _ ≤ |center i| + |width i| := add_le_add le_rfl
      (by simpa using mul_le_mul_of_nonneg_left hi (abs_nonneg (width i)))
    _ ≤ 1 := hw i

variable {D G α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
  (Z : Type*) [Fintype Z] {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
  (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)

 theorem partitionedSlicedRegularizedIdeal_zero_outside {degree : ℕ}
    (hdegree : ∀ d, h d ≤ degree) (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (hw : ∀ i, |center i| + |width i| ≤ 1)
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (v : (Σ d, O d) → ℝ) (hv : partitionedIdealRadius α degree + 1 < ‖v‖) :
    partitionedSlicedRegularizedIdeal h P sets ρ center width z v = 0 := by
  apply regularizedImageDensity_support
    (jointBooleanSource (fun d : {d // ¬P d} => h d.val))
    (fun x => partitionedIdealMap h P sets z (fun i => center i + width i * x i))
    ρ hρ (partitionedIdealRadius_nonneg α degree)
  · filter_upwards [jointBooleanSource_ae_closedBall
      (α := α) (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)] with x hx
    apply partitionedIdealMap_norm_le h P sets hdegree z hz
    apply coordinateAffine_norm_le_one center width hw x
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  · have hd : (ρ : ℝ) ≤ 1 := hρ1
    linarith

 theorem activeAveragedSlicedProfileIdeal_zero_outside {degree : ℕ}
    (hdegree : ∀ d, h d ≤ degree) (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (hw : ∀ i, |center i| + |width i| ≤ 1)
    (v : (Σ d, O d) → ℝ) (hv : partitionedIdealRadius α degree + 1 < ‖v‖) :
    activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width v = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [unitCoefficientSource_abs_le (ActiveProfileCoefficientIndex G B h P)] with r hr
  exact partitionedSlicedRegularizedIdeal_zero_outside Z h P sets hdegree ρ hρ hρ1 center width hw
    (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)
    (profileNoiseWithActive_abs_le h P (fun _ => 0) r (fun _ => by simp) hr) v hv

 theorem activeScaledSlicedIdeal_bounds (R : (Σ d, O d) → ℝ) {C : ℝ≥0}
    (hR : ∀ i, |(R i)⁻¹| ≤ C) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    (∀ v, |diagonalImageDensity R
      (activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width) v| ≤
        (∏ i, |R i|)⁻¹ * (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    LipschitzWith (‖(∏ i, |R i|)⁻¹‖₊ * (affineProductProfileLip (Σ d, O d) ρ * C))
      (diagonalImageDensity R (activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width)) := by
  have hs := activeAveragedSlicedProfileIdeal_spec (G := G) (B := B) Z h P sets ρ hρ center width
  refine ⟨diagonalImageDensity_bound R _ (fun v => ?_),
    diagonalImageDensity_lipschitz R _ hs.2.1 hR⟩
  rw [abs_of_nonneg (hs.1 v).1]
  exact (hs.1 v).2

 theorem activeScaledSlicedIdeal_zero_outside (R : (Σ d, O d) → ℝ)
    (hR : ∀ i, R i ≠ 0) {C : ℝ} (hC : 0 ≤ C) (hRC : ∀ i, |R i| ≤ C)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (hw : ∀ i, |center i| + |width i| ≤ 1)
    (v : (Σ d, O d) → ℝ) (hv : C * (partitionedIdealRadius α degree + 1) < ‖v‖) :
    diagonalImageDensity R (activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width) v = 0 :=
  diagonalImageDensity_zero_outside R hR _ hC hRC
    (activeAveragedSlicedProfileIdeal_zero_outside (G := G) (B := B) Z h P sets
      hdegree ρ hρ hρ1 center width hw) v hv

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def realRowsSiteValue (rows : Finset (Finset α))
    (v : rows → ℝ) (s : Finset α) : ℝ :=
  ∑ t : rows, v t * (if t.val ⊆ s then 1 else 0)

omit [Fintype α] in
theorem realRowsSiteValue_coefficient (rows : Finset (Finset α))
    (v : rows → ℝ) (s : rows) :
    booleanCoefficient (realRowsSiteValue rows v) s.val = v s := by
  unfold realRowsSiteValue
  rw [booleanCoefficient_sum]
  simp only [booleanCoefficient_const_mul, booleanCoefficient_monomial]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    have hst : s.val ≠ t.val := fun he => hts (Subtype.ext he.symm)
    simp only [hst, ite_false, mul_zero]
  · simp

omit [Fintype α] in
theorem realRowsSiteValue_bound (rows : Finset (Finset α))
    (v : rows → ℝ) {T : ℝ} (hT : 0 ≤ T) (hv : ∀ t, |v t| ≤ T) (s : Finset α) :
    |realRowsSiteValue rows v s| ≤ rows.card * T := by
  simpa only [realRowsSiteValue, rowRestrictedSiteMatrix, booleanReconstructionMatrix, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_comm]
    using rowRestrictedSiteMatrix_real_bound rows v hT hv s

namespace VectorPolynomial

open Module

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets

noncomputable def allocatedRowIdealCoordinates (z : AllocatedLongJetRows B U b S rowTypes) :
    Finset α → LayerSamplerAxis I n → ℝ :=
  fun s a => realRowsSiteValue (rowSets a.1) (fun t =>
    if ha : ¬grid a then allocatedLongJetRealCoordinates B U b S z ⟨⟨a, ha⟩, t⟩ / R a.1
    else 0) s

omit [Fintype α] in
theorem allocatedRowIdealCoordinates_jet (z : AllocatedLongJetRows B U b S rowTypes)
    (a : {a // ¬grid a}) (t : rowTypes a.val.1) :
    booleanCoefficient (fun s => allocatedRowIdealCoordinates B U b S rowSets z s a.val) t.val =
      allocatedLongJetRealCoordinates B U b S z ⟨a, t⟩ / R a.val.1 := by
  unfold allocatedRowIdealCoordinates
  rw [realRowsSiteValue_coefficient]
  simp only [dite_eq_left a.property]

omit [Fintype α] in
theorem allocatedRowIdealCoordinates_physical_jets (hR : ∀ j, 0 < R j)
    (z : AllocatedLongJetRows B U b S rowTypes) :
    booleanSiteJets (fun a : {a // ¬grid a} => (Subtype.val : rowTypes a.val.1 → Finset α))
      (fun s a => R a.val.1 * allocatedRowIdealCoordinates B U b S rowSets z s a.val) =
      allocatedLongJetRealCoordinates B U b S z := by
  funext q
  change booleanCoefficient
    (fun s => R q.1.val.1 * allocatedRowIdealCoordinates B U b S rowSets z s q.1.val) q.2.val = _
  rw [booleanCoefficient_const_mul, allocatedRowIdealCoordinates_jet]
  field_simp [(hR q.1.val.1).ne']

theorem allocatedRowIdealCoordinates_density (hR : ∀ j, 0 < R j)
    (δ : ℝ≥0) (z : AllocatedLongJetRows B U b S rowTypes) :
    (∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1) *
        allocatedPhysicalLongIdeal B U b hR S rowSets δ (allocatedLongJetRealCoordinates B U b S z) =
      activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) (layerSamplerDegree I n) grid
        (fun a => (Subtype.val : rowTypes a.val.1 → Finset α)) δ
        (booleanSiteJets (fun a : {a // ¬grid a} => (Subtype.val : rowTypes a.val.1 → Finset α))
          (fun s a => allocatedRowIdealCoordinates B U b S rowSets z s a.val)) := by
  have h := physicalActiveProfileIdeal_normalized_sites (G := G) (Z := G × Option α) (B := B)
    (O := fun a : LayerSamplerAxis I n => rowTypes a.1)
    (layerSamplerDegree I n) grid (fun a => (Subtype.val : rowTypes a.val.1 → Finset α))
    (fun a => R a.1) (fun a => hR a.1) δ (allocatedRowIdealCoordinates B U b S rowSets z)
  rw [allocatedRowIdealCoordinates_physical_jets B U b S rowSets hR z] at h
  exact h

theorem allocatedRowIdealCoordinates_bound (hR : ∀ j, 0 < R j)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (z : AllocatedLongJetRows B U b S rowTypes)
    (hz : allocatedPhysicalLongIdeal B U b hR S rowSets δ (allocatedLongJetRealCoordinates B U b S z) ≠ 0)
    (s : Finset α) (a : LayerSamplerAxis I n) :
    |allocatedRowIdealCoordinates B U b S rowSets z s a| ≤ (radius : ℝ) := by
  unfold allocatedRowIdealCoordinates
  apply (realRowsSiteValue_bound (rowSets a.1) _ (allocatedIdealCoverSupport_nonneg B rowSets a.1) ?_ s).trans
    (allocatedProductIdealSiteRadius_dominates B rowSets a.1)
  intro t
  by_cases ha : ¬grid a
  · rw [dite_eq_left ha, abs_div, abs_of_pos (hR a.1)]
    exact (div_le_iff₀ (hR a.1)).mpr
      (allocatedPhysicalLongIdeal_cover_support B U b hR S rowSets δ hδ hδ1 _ hz ⟨a, ha⟩ t)
  · rw [dite_eq_right ha, abs_zero]
    exact allocatedIdealCoverSupport_nonneg B rowSets a.1

omit [Fintype α] in
theorem allocatedRowIdealCoordinates_mixed_value
    {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ)
    (z : MixedCoveredJetSource I rowTypes E n d) (s : Finset α) :
    allocatedRowIdealCoordinates B U b S rowSets ((coefficientJetAxisSplit rowTypes I n grid z.1).2) s =
      allocatedNormalizedMixedSiteValue B U b S
        (fun j => mixedArrayRegroup _ _ _ ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) := by
  funext a
  rcases a with ⟨j, i | i⟩
  · change realRowsSiteValue (rowSets j)
      (fun t => if _h : ¬grid ⟨j, Sum.inl i⟩ then (z.1 j).1 i t / R j else 0) s =
      (if grid ⟨j, Sum.inl i⟩ then 0 else
        (∑ t : rowTypes j, (rowRestrictedSiteMatrix (rowSets j) s t : ℝ) * (z.1 j).1 i t) / R j)
    by_cases hg : grid ⟨j, Sum.inl i⟩
    · simp only [hg, not_true_eq_false, dite_false, ite_true, realRowsSiteValue, zero_mul, Finset.sum_const_zero]
    · simp only [hg, not_false_eq_true, dite_true, ite_false, realRowsSiteValue,
        rowRestrictedSiteMatrix, booleanReconstructionMatrix, Int.cast_ite, Int.cast_one, Int.cast_zero,
        Finset.sum_div, mul_comm]
      apply Finset.sum_congr rfl
      intro t _
      ring
  · change realRowsSiteValue (rowSets j)
      (fun t => if _h : ¬grid ⟨j, Sum.inr i⟩ then
        ((z.1 j).2 i t : ℝ) / (basisAxisScale (b j) i : ℝ) / R j else 0) s =
      (if grid ⟨j, Sum.inr i⟩ then 0 else
        ((∑ t : rowTypes j, rowRestrictedSiteMatrix (rowSets j) s t * (z.1 j).2 i t : ℤ) : ℝ) /
          (basisAxisScale (b j) i : ℝ) / R j)
    by_cases hg : grid ⟨j, Sum.inr i⟩
    · simp only [hg, not_true_eq_false, dite_false, ite_true, realRowsSiteValue, zero_mul, Finset.sum_const_zero]
    · simp only [hg, not_false_eq_true, dite_true, ite_false, realRowsSiteValue, Int.cast_sum, Int.cast_mul,
        rowRestrictedSiteMatrix, booleanReconstructionMatrix, Int.cast_ite, Int.cast_one, Int.cast_zero,
        Finset.sum_div, mul_comm]
      apply Finset.sum_congr rfl
      intro t _
      ring

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
local notation "jets" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "input" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬grid a)
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))

noncomputable def allocatedRowSlicedIdeal (ρ : ℝ≥0) (center width : input → ℝ) :
    (output → ℝ) → ℝ :=
  diagonalImageDensity (fun o : output => R o.1.val.1)
    (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
      (layerSamplerDegree I n) grid (fun a : {a // ¬grid a} => (Subtype.val : jets a.val.1 → Finset α)) ρ center width)

noncomputable def allocatedRowSlicedSiteRadius : ℝ≥0 :=
  ⟨1 + ∑ j : Fin m, (rowSets j).card * (partitionedIdealRadius α m + 1), by
    have := partitionedIdealRadius_nonneg α m
    positivity⟩

omit [DecidableEq α] in
theorem allocatedRowSlicedSiteRadius_one_le : 1 ≤ allocatedRowSlicedSiteRadius rowSets := by
  change (1 : ℝ) ≤ 1 + ∑ j : Fin m, (rowSets j).card * (partitionedIdealRadius α m + 1)
  have ht := partitionedIdealRadius_nonneg α m
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => by positivity))

omit [DecidableEq α] in
theorem allocatedRowSlicedSiteRadius_pos : 0 < allocatedRowSlicedSiteRadius rowSets := by
  change (0 : ℝ) < 1 + ∑ j : Fin m, (rowSets j).card * (partitionedIdealRadius α m + 1)
  have := partitionedIdealRadius_nonneg α m
  positivity

omit [DecidableEq α] in
theorem allocatedRowSlicedSiteRadius_dominates (j : Fin m) :
    (rowSets j).card * (partitionedIdealRadius α m + 1) ≤ allocatedRowSlicedSiteRadius rowSets := by
  change _ ≤ 1 + ∑ k : Fin m, (rowSets k).card * (partitionedIdealRadius α m + 1)
  have hT : 0 ≤ partitionedIdealRadius α m + 1 := by
    have := partitionedIdealRadius_nonneg α m
    positivity
  exact (Finset.single_le_sum (f := fun k : Fin m =>
    (rowSets k).card * (partitionedIdealRadius α m + 1))
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) hT) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem allocatedRowSlicedIdealCoordinates_density (hR : ∀ j, 0 < R j)
    (ρ : ℝ≥0) (center width : input → ℝ) (z : AllocatedLongJetRows B U b S jets) :
    (∏ q : output, R q.1.val.1) *
        allocatedRowSlicedIdeal B U b S rowSets ρ center width (allocatedLongJetRealCoordinates B U b S z) =
      activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
        (layerSamplerDegree I n) grid (fun a : {a // ¬grid a} => (Subtype.val : jets a.val.1 → Finset α)) ρ center width
        (booleanSiteJets (fun a : {a // ¬grid a} => (Subtype.val : jets a.val.1 → Finset α))
          (fun s a => allocatedRowIdealCoordinates B U b S rowSets z s a.val)) := by
  have hjet : booleanSiteJets (fun a : {a // ¬grid a} => (Subtype.val : jets a.val.1 → Finset α))
      (fun s a => allocatedRowIdealCoordinates B U b S rowSets z s a.val) =
      (fun q : output => allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1) := by
    funext q
    exact allocatedRowIdealCoordinates_jet B U b S rowSets z q.1 q.2
  rw [hjet]
  unfold allocatedRowSlicedIdeal diagonalImageDensity
  simp only [abs_of_pos (hR _)]
  rw [← mul_assoc, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun q _ => (hR q.1.val.1).ne')), one_mul]

theorem allocatedRowSlicedIdealCoordinates_bound
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (center width : input → ℝ) (hw : ∀ i, |center i| + |width i| ≤ 1)
    (z : AllocatedLongJetRows B U b S jets)
    (hz : allocatedRowSlicedIdeal B U b S rowSets ρ center width
      (allocatedLongJetRealCoordinates B U b S z) ≠ 0)
    (s : Finset α) (a : LayerSamplerAxis I n) :
    |allocatedRowIdealCoordinates B U b S rowSets z s a| ≤
      (allocatedRowSlicedSiteRadius rowSets : ℝ) := by
  have hT : 0 ≤ partitionedIdealRadius α m + 1 := by
    have := partitionedIdealRadius_nonneg α m
    positivity
  have hv : ‖fun q : output => allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1‖ ≤
      partitionedIdealRadius α m + 1 := by
    by_contra hn
    apply hz
    unfold allocatedRowSlicedIdeal diagonalImageDensity
    rw [activeAveragedSlicedProfileIdeal_zero_outside (G := G) (B := B) (G × Option α)
      (layerSamplerDegree I n) grid (fun a : {a // ¬grid a} => (Subtype.val : jets a.val.1 → Finset α))
      (fun a => Nat.succ_le_of_lt a.1.isLt) ρ hρ hρ1 center width hw _ (lt_of_not_ge hn), mul_zero]
  unfold allocatedRowIdealCoordinates
  apply (realRowsSiteValue_bound (rowSets a.1) _ hT ?_ s).trans
    (allocatedRowSlicedSiteRadius_dominates rowSets a.1)
  intro t
  by_cases ha : ¬grid a
  · rw [dite_eq_left ha]
    exact (norm_le_pi_norm (fun q : output =>
      allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1) ⟨⟨a, ha⟩, t⟩).trans hv
  · rw [dite_eq_right ha, abs_zero]
    exact hT

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProductPrefactorMasks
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
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x y₀
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)

noncomputable def allocatedClippedPrefactorSiteMask
    (r : Finset α → (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ :=
  allocatedKernelSiteMask B U b S rowSets x q residue period (fun s => (r s).1) *
    coefficientDeckSiteMask root dirs rows d period (fun s => (r s).2)

theorem allocatedClippedPrefactorSiteMask_reconstructed
    (hperiod : ∀ j, integerScalarLattice (rowTypes j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (z : MixedCoveredJetSource I rowTypes E n d) :
    allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
      (fun s => (fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () : ZMod period),
        fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).2 j () i).val : ZMod period))) =
      coefficientDeckJetDensity root dirs rows d z.2 *
        ∏ a, allocatedLongJetMask B U b S x rows q residue a ((split z.1).2 a) := by
  rw [allocatedClippedPrefactorSiteMask,
    allocatedKernelSiteMask_reconstructed B U b S rowSets x q residue period hperiod d z,
    coefficientDeckRowsSiteMask_reconstructed root dirs rowSets d period
      (fun j => (hperiod j).trans (allocatedWholeJetMatrix_kernel_range_le B U b S x y₀ rows j)) z]
  exact mul_comm _ _

theorem allocatedClippedPrefactorSiteMask_bound
    (hperiod : ∀ j, integerScalarLattice (rowTypes j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j q (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j q (residue j) z ≤ C)
    (r : Finset α → (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) :
    |allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period r| ≤
      C ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period := by
  have hd := coefficientDeckSiteMask_bounds root dirs rows d period
    (fun j => (hperiod j).trans (allocatedWholeJetMatrix_kernel_range_le B U b S x y₀ rows j))
    (fun s => (r s).2)
  rw [allocatedClippedPrefactorSiteMask, abs_mul, abs_of_nonneg hd.1]
  exact mul_le_mul (allocatedKernelSiteMask_bound B U b S rowSets x q residue period hC hm _)
    hd.2 hd.1 (pow_nonneg (zero_le_one.trans hC) _)

theorem allocatedClippedPrefactorSiteMask_expansion
    (hperiod : ∀ j, integerScalarLattice (rowTypes j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    {K : Type*} [Fintype K] (c : K → ℂ)
    (f : K → Finset α → MixedCoveredJetSource I (fun _ => Unit) E n d → ℂ)
    (z : MixedCoveredJetSource I rowTypes E n d) :
    ((coefficientDeckJetDensity root dirs rows d z.2 *
        ∏ a, allocatedLongJetMask B U b S x rows q residue a ((split z.1).2 a) : ℝ) : ℂ) *
      (∑ k, c k * ∏ s, f k s (mixedCoveredRowsSiteValue rowSets d z s)) =
    ∑ r : Finset α → (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period), ∑ k,
      ((allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period r : ℂ) * c k) *
        ∏ s, maskedSiteFactor
          (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
            fun j i => ((v.2 j () i).val : ZMod period))) r f k s
          (mixedCoveredRowsSiteValue rowSets d z s) := by
  rw [maskedSiteExpansion_identity,
    allocatedClippedPrefactorSiteMask_reconstructed B U b S rowSets x y₀ q d period hperiod z]

theorem allocatedClippedPrefactorSiteMask_coefficient_sum
    (hperiod : ∀ j, integerScalarLattice (rowTypes j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    {C A : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j q (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j q (residue j) z ≤ C)
    {K : Type*} [Fintype K] (c : K → ℂ) (hc : (∑ k, ‖c k‖) ≤ A) :
    (∑ r : Finset α → (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period), ∑ k,
      ‖(allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period r : ℂ) * c k‖) ≤
      (Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^
        Fintype.card (Finset α) *
      (C ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period) * A := by
  apply maskedSiteExpansion_coefficient_sum _ c
    (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (coefficientDeckPeriodCap_nonneg rowTypes E period)) _ hc
  intro r
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact allocatedClippedPrefactorSiteMask_bound B U b S rowSets x y₀ q d period hperiod hC hm r

variable (T : Fin m → ℝ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))

omit [Fintype α] in
theorem allocatedClippedFullGridGlobalPrefactor_components
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    allocatedClippedFullGridGlobalPrefactor B U b S rowSets d T x hb o bW q y₀ f (chart z) =
      (if allocatedPhysicalGridCondition B U b S rowTypes T ((split z.1).1) then 1 else 0) *
        ((coefficientDeckJetDensity root dirs rows d z.2 *
          (∏ a, allocatedLongJetMask B U b S x rows q residue a ((split z.1).2 a)) *
          f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) /
          (allocatedFullGridNaturalVolume B U b S rowSets * coveredJetArrayScale (O := rowTypes) U *
            ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a) : ℝ) : ℂ) := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d
    (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  rw [allocatedClippedFullGridGlobalPrefactor,
    allocatedPhysicalGridMask_apply B U b S rowTypes T hb o bW d z hz]
  unfold allocatedWholeMaskedGridlessProfile allocatedGridlessCoveredProfile
  rw [restrictedChartDensity_apply _ _ _ _ hinj hz]
  simp only [one_mul, principalAxisJoin_restrict, allocatedLongProfileDensity,
    Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev]
  ring

theorem allocatedClippedFullGridGlobalPrefactor_site_masks
    (hperiod : ∀ j, integerScalarLattice (rowTypes j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    allocatedClippedFullGridGlobalPrefactor B U b S rowSets d T x hb o bW q y₀ f (chart z) =
      (if allocatedPhysicalGridCondition B U b S rowTypes T ((split z.1).1) then 1 else 0) *
        ((allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
          (fun s => (fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () : ZMod period),
            fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).2 j () i).val : ZMod period))) *
          f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) /
          (allocatedFullGridNaturalVolume B U b S rowSets * coveredJetArrayScale (O := rowTypes) U *
            ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a) : ℝ) : ℂ) := by
  rw [allocatedClippedPrefactorSiteMask_reconstructed B U b S rowSets x y₀ q d period hperiod z]
  exact allocatedClippedFullGridGlobalPrefactor_components B U b S rowSets x y₀ q d T hb o bW f z hz

theorem allocatedClippedFullGridGlobalPrefactor_site_expansion
    (hperiod : ∀ j, integerScalarLattice (rowTypes j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    {K : Type*} [Fintype K] (c : K → ℂ)
    (g : K → Finset α → MixedCoveredJetSource I (fun _ => Unit) E n d → ℂ)
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    allocatedClippedFullGridGlobalPrefactor B U b S rowSets d T x hb o bW q y₀ f (chart z) *
      (∑ k, c k * ∏ s, g k s (mixedCoveredRowsSiteValue rowSets d z s)) =
    (if allocatedPhysicalGridCondition B U b S rowTypes T ((split z.1).1) then 1 else 0) *
      ((f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) /
        (allocatedFullGridNaturalVolume B U b S rowSets * coveredJetArrayScale (O := rowTypes) U *
          ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a) : ℝ) : ℂ) *
      ∑ r : Finset α → (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period), ∑ k,
        ((allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period r : ℂ) * c k) *
          ∏ s, maskedSiteFactor
            (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
              fun j i => ((v.2 j () i).val : ZMod period))) r g k s
            (mixedCoveredRowsSiteValue rowSets d z s) := by
  rw [allocatedClippedFullGridGlobalPrefactor_site_masks B U b S rowSets x y₀ q d period
    T hb o bW f hperiod z hz, maskedSiteExpansion_identity]
  simp only [Complex.ofReal_mul, div_eq_mul_inv]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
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
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x y₀
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)

variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))

theorem allocatedProductFullGridPrefactor_components
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f (chart z) =
      allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr (chart z) *
        ((coefficientDeckJetDensity root dirs rows d z.2 *
          (∏ a, allocatedLongJetMask B U b S x rows q residue a ((split z.1).2 a)) *
          f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) /
          (allocatedFullGridNaturalVolume B U b S rowSets * coveredJetArrayScale (O := rowTypes) U *
            ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a) : ℝ) : ℂ) := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d
    (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  rw [allocatedProductFullGridPrefactor]
  unfold allocatedWholeMaskedGridlessProfile allocatedGridlessCoveredProfile
  rw [restrictedChartDensity_apply _ _ _ _ hinj hz]
  simp only [one_mul, principalAxisJoin_restrict, allocatedLongProfileDensity,
    Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev]
  ring

theorem allocatedProductFullGridPrefactor_site_masks
    (hperiod : ∀ j, integerScalarLattice (rowTypes j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f (chart z) =
      allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr (chart z) *
        ((allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
          (fun s => (fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () : ZMod period),
            fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).2 j () i).val : ZMod period))) *
          f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) /
          (allocatedFullGridNaturalVolume B U b S rowSets * coveredJetArrayScale (O := rowTypes) U *
            ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a) : ℝ) : ℂ) := by
  rw [allocatedClippedPrefactorSiteMask_reconstructed B U b S rowSets x y₀ q d period hperiod z]
  exact allocatedProductFullGridPrefactor_components B U b S rowSets x y₀ q d r hr hb o bW f z hz

theorem allocatedProductFullGridPrefactor_site_expansion
    (hperiod : ∀ j, integerScalarLattice (rowTypes j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    {K : Type*} [Fintype K] (c : K → ℂ)
    (g : K → Finset α → MixedCoveredJetSource I (fun _ => Unit) E n d → ℂ)
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f (chart z) *
      (∑ k, c k * ∏ s, g k s (mixedCoveredRowsSiteValue rowSets d z s)) =
    allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr (chart z) *
      ((f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) /
        (allocatedFullGridNaturalVolume B U b S rowSets * coveredJetArrayScale (O := rowTypes) U *
          ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a) : ℝ) : ℂ) *
      ∑ r : Finset α → (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period), ∑ k,
        ((allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period r : ℂ) * c k) *
          ∏ s, maskedSiteFactor
            (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
              fun j i => ((v.2 j () i).val : ZMod period))) r g k s
            (mixedCoveredRowsSiteValue rowSets d z s) := by
  rw [allocatedProductFullGridPrefactor_site_masks B U b S rowSets x y₀ q d period
    r hr hb o bW f hperiod z hz, maskedSiteExpansion_identity]
  simp only [Complex.ofReal_mul, div_eq_mul_inv]
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedUniformEarlyRadiusWithCutoff
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedBufferedRadiusInput {A : Type*} [Semiring A] (m : ℕ) (p g : A) : A :=
  allocatedComparisonDimension m p + g + ((2 * m + 5) * (m + 1) + 5 : ℕ)

noncomputable def allocatedBufferedRadiusLog {A : Type*} [Semiring A] (m : ℕ) (p g : A) : A :=
  (m + 10 : ℕ) * (allocatedBufferedRadiusInput m p g + (m + 3 : ℕ))

noncomputable def allocatedCommonRadiusLog {A : Type*} [Semiring A]
    (m : ℕ) (p g : A) : A :=
  allocatedBufferedRadiusLog m p g + allocatedIdealCoverPrimitiveLog m p g

noncomputable def allocatedCommonRadius (m : ℕ) (p g : ℝ) : ℝ :=
  Real.exp (-allocatedCommonRadiusLog m p g)

theorem allocatedBufferedRadiusInput_bounds (m : ℕ) {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) :
    let P := allocatedBufferedRadiusInput m p g
    0 ≤ P ∧ allocatedComparisonDimension m p ≤ P ∧ g ≤ P ∧
      (((2 * m + 5) * (m + 1) + 5 : ℕ) : ℝ) ≤ P := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  dsimp only [allocatedBufferedRadiusInput]
  have ha : (0 : ℝ) ≤ ((2 * m + 5) * (m + 1) + 5 : ℕ) := Nat.cast_nonneg _
  constructor
  · positivity
  constructor
  · linarith
  constructor <;> linarith

theorem allocatedCommonRadiusLog_bounds (m : ℕ) {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) :
    0 ≤ allocatedCommonRadiusLog m p g ∧
      allocatedBufferedRadiusLog m p g ≤ allocatedCommonRadiusLog m p g ∧
      allocatedIdealCoverPrimitiveLog m p g ≤ allocatedCommonRadiusLog m p g := by
  have hP := (allocatedBufferedRadiusInput_bounds m hp hg).1
  have hb : 0 ≤ allocatedBufferedRadiusLog m p g := by
    unfold allocatedBufferedRadiusLog
    positivity
  have hi := (allocatedIdealCoverPrimitiveRadius_bounds m hp hg).1
  dsimp only [allocatedCommonRadiusLog]
  exact ⟨add_nonneg hb hi, le_add_of_nonneg_right hi, le_add_of_nonneg_left hb⟩

theorem allocatedCommonRadius_bounds (m : ℕ) {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) :
    0 < allocatedCommonRadius m p g ∧ allocatedCommonRadius m p g ≤ 1 ∧
      (allocatedCommonRadius m p g)⁻¹ = Real.exp (allocatedCommonRadiusLog m p g) := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (allocatedCommonRadiusLog_bounds m hp hg).1)
  · simp only [allocatedCommonRadius, Real.exp_neg, inv_inv]

theorem allocatedCommonRadiusLog_mono (m : ℕ) {p g p' g' : ℝ}
    (hp : 0 ≤ p) (_hg : 0 ≤ g) (hpp : p ≤ p') (hgg : g ≤ g') :
    allocatedCommonRadiusLog m p g ≤ allocatedCommonRadiusLog m p' g' := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hDD := allocatedComparisonDimension_mono m hp hpp
  unfold allocatedCommonRadiusLog allocatedBufferedRadiusLog allocatedBufferedRadiusInput
    allocatedIdealCoverPrimitiveLog allocatedIdealCoverInputLog allocatedSiteCoefficientLog
  gcongr

theorem exists_allocatedCommonRadiusLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p g : ℝ, 0 ≤ p → 0 ≤ g →
      allocatedCommonRadiusLog m p g ≤ (p + g + a) ^ a := by
  let poly : Polynomial ℕ := allocatedCommonRadiusLog m Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p g hp hg
  apply (allocatedCommonRadiusLog_mono m hp hg
    (le_add_of_nonneg_right hg) (le_add_of_nonneg_left hp)).trans
  simpa [poly, allocatedCommonRadiusLog, allocatedBufferedRadiusLog, allocatedBufferedRadiusInput,
    allocatedIdealCoverPrimitiveLog, allocatedIdealCoverInputLog, allocatedSiteCoefficientLog,
    allocatedComparisonDimension, Polynomial.eval₂_pow] using hbound (p + g) (add_nonneg hp hg)

section Charts

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

theorem allocatedBufferedRadius_inverse_from_primitive {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hq : Fintype.card α ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCg : ∀ j, C j ≤ Real.exp g) (j : Fin m) :
    (allocatedBufferedPhysicalChartRadius (G := G) B α C j)⁻¹ ≤
      Real.exp (allocatedBufferedRadiusLog m p g) := by
  have hd := allocatedComparisonDimensions_of_primitive (G := G) (α := α)
    (O := fun _ => Finset α) B
    (fun _ => id) hq (fun _ => Function.injective_id) hp hvars hI hn
  obtain ⟨hP, hDP, hgP, haP⟩ := allocatedBufferedRadiusInput_bounds m hp hg
  have hpD := (allocatedComparisonDimension_bounds m hp).2.2.1
  have hqreal : (Fintype.card α : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_le.mpr hq
  have hPe : allocatedBufferedRadiusInput m p g ≤ Real.exp (allocatedBufferedRadiusInput m p g) := by
    linarith [Real.add_one_le_exp (allocatedBufferedRadiusInput m p g)]
  have hallow : ((2 * m : ℕ) + 5) * (Fintype.card α : ℝ) + 5 ≤
      allocatedBufferedRadiusInput m p g := by
    have hmul := mul_le_mul_of_nonneg_left hqreal
      (show (0 : ℝ) ≤ (2 * m + 5 : ℕ) by positivity)
    push_cast at haP hmul ⊢
    linarith
  have hi := allocatedBufferedPhysicalChartRadius_inv_le_exp_uniform B α C hC hP
    (hd.degree.trans (hDP.trans hPe)) (hd.cube.trans hDP) hallow
    (fun j => (hCg j).trans (Real.exp_le_exp.mpr hgP))
    (fun j => (hd.coefficients j).trans (hDP.trans hPe))
    (fun j => (hI j).trans (hpD.trans (hDP.trans hPe))) j
  apply hi.trans
  apply Real.exp_le_exp.mpr
  unfold allocatedBufferedRadiusLog
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast at hqreal
  linarith

theorem allocatedCommonRadius_admissible {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hq : Fintype.card α ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCg : ∀ j, C j ≤ Real.exp g) (j : Fin m) :
    allocatedCommonRadius m p g ≤ allocatedBufferedPhysicalChartRadius (G := G) B α C j ∧
      allocatedCommonRadius m p g ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j ∧
      allocatedCommonRadius m p g ≤ allocatedIdealCoverRadius (G := G) B rowSets C j := by
  obtain ⟨_, hb, hi⟩ := allocatedCommonRadiusLog_bounds m hp hg
  have hbuffer : allocatedCommonRadius m p g ≤ allocatedBufferedPhysicalChartRadius (G := G) B α C j := by
    have hinv := (allocatedBufferedRadius_inverse_from_primitive B hp hg hq hvars hI hn C hC hCg j).trans
      (Real.exp_le_exp.mpr hb)
    have hpos := allocatedBufferedPhysicalChartRadius_pos (G := G) B α C hC j
    have h := (inv_le_inv₀ (Real.exp_pos (allocatedCommonRadiusLog m p g)) (inv_pos.mpr hpos)).2 hinv
    simpa only [allocatedCommonRadius, Real.exp_neg, inv_inv] using h
  refine ⟨hbuffer, hbuffer.trans (allocatedBufferedPhysicalChartRadius_le_original B α C hC j), ?_⟩
  apply le_trans _ (allocatedIdealCoverPrimitiveRadius_le B rowSets hp hg hq hvars hI hn C hC hCg j)
  exact Real.exp_le_exp.mpr (neg_le_neg hi)

end Charts

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedCommonProductRadiusLog {A : Type*} [Semiring A]
    (m : ℕ) (p g : A) : A :=
  allocatedCommonRadiusLog m p g +
    allocatedProductChartLog m (allocatedComparisonDimension m p) g

noncomputable def allocatedCommonProductRadius (m : ℕ) (p g : ℝ) : ℝ :=
  Real.exp (-allocatedCommonProductRadiusLog m p g)

theorem allocatedCommonProductRadius_bounds (m : ℕ) {p g : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) :
    0 ≤ allocatedCommonProductRadiusLog m p g ∧
      0 < allocatedCommonProductRadius m p g ∧ allocatedCommonProductRadius m p g ≤ 1 ∧
      (allocatedCommonProductRadius m p g)⁻¹ = Real.exp (allocatedCommonProductRadiusLog m p g) ∧
      allocatedCommonProductRadius m p g ≤ allocatedCommonRadius m p g ∧
      allocatedCommonProductRadius m p g ≤
        allocatedProductChartRadius m (allocatedComparisonDimension m p) g ∧
      allocatedCommonProductRadius m p g ≤ allocatedSourceCoverRadius m p g := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hcommon := (allocatedCommonRadiusLog_bounds m hp hg).1
  have hproduct := (allocatedProductChartLog_bounds m hD hg).2.2.2.2.2.2
  have hlog : 0 ≤ allocatedCommonProductRadiusLog m p g := add_nonneg hcommon hproduct
  have hc : allocatedCommonProductRadius m p g ≤ allocatedCommonRadius m p g :=
    Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right hproduct))
  have hp' : allocatedCommonProductRadius m p g ≤
      allocatedProductChartRadius m (allocatedComparisonDimension m p) g :=
    Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left hcommon))
  refine ⟨hlog, Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlog), ?_, hc, hp', ?_⟩
  · simp only [allocatedCommonProductRadius, Real.exp_neg, inv_inv]
  · exact hp'.trans (allocatedProductChartRadius_bounds m hD hg).2.2.2

theorem allocatedCommonProductRadiusLog_mono (m : ℕ) {p g p' g' : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hpp : p ≤ p') (hgg : g ≤ g') :
    allocatedCommonProductRadiusLog m p g ≤ allocatedCommonProductRadiusLog m p' g' := by
  exact add_le_add (allocatedCommonRadiusLog_mono m hp hg hpp hgg)
    (allocatedProductChartLog_mono m (allocatedComparisonDimension_bounds m hp).1
      (allocatedComparisonDimension_mono m hp hpp) hgg)

theorem exists_allocatedCommonProductRadiusLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p g : ℝ}, 0 ≤ p → 0 ≤ g →
      allocatedCommonProductRadiusLog m p g ≤ (p + g + a) ^ a := by
  let poly : Polynomial ℕ := allocatedCommonProductRadiusLog m Polynomial.X Polynomial.X
  obtain ⟨a, ha, hb⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p g hp hg
  apply (allocatedCommonProductRadiusLog_mono m hp hg (le_add_of_nonneg_right hg)
    (le_add_of_nonneg_left hp)).trans
  simpa [poly, allocatedCommonProductRadiusLog, allocatedCommonRadiusLog,
    allocatedBufferedRadiusLog, allocatedBufferedRadiusInput, allocatedProductChartLog,
    allocatedIdealCoverPrimitiveLog, allocatedIdealCoverInputLog, allocatedSiteCoefficientLog,
    allocatedComparisonDimension, Polynomial.eval₂_pow] using hb (p + g) (add_nonneg hp hg)

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

theorem allocatedCommonProductRadius_admissible {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hq : Fintype.card α ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCg : ∀ j, C j ≤ Real.exp g) (j : Fin m) :
    allocatedCommonProductRadius m p g ≤ allocatedBufferedPhysicalChartRadius (G := G) B α C j ∧
      allocatedCommonProductRadius m p g ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j ∧
      allocatedCommonProductRadius m p g ≤ allocatedIdealCoverRadius (G := G) B rowSets C j ∧
      allocatedCommonProductRadius m p g ≤ allocatedProductGridRadius (G := G) B rowSets C j := by
  obtain ⟨_, _, _, _, hcommon, hproduct, _⟩ := allocatedCommonProductRadius_bounds m hp hg
  obtain ⟨hbuffer, hphysical, hideal⟩ := allocatedCommonRadius_admissible B rowSets
    hp hg hq hvars hI hn C hC hCg j
  have hdim := allocatedComparisonDimensions_of_primitive (G := G) (α := α)
    (O := fun k => (rowSets k : Type _)) B (fun k => (Subtype.val : rowSets k → Finset α))
    hq (fun _ => Subtype.val_injective) hp hvars hI hn
  have hpD := (allocatedComparisonDimension_bounds m hp).2.2.1
  have hgrid := (allocatedProductChartRadius_le_charts B rowSets hdim hg
    (fun k => (hI k).trans hpD) (fun k => (hn k).trans hpD) C hC hCg j).1
  exact ⟨hcommon.trans hbuffer, hcommon.trans hphysical, hcommon.trans hideal, hproduct.trans hgrid⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable [∀ j, Nonempty (rowSets j)]

theorem allocatedCanonicalSlice_source_geometry
    {p g : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) (hdim : Fintype.card α ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCg : ∀ j, C j ≤ Real.exp g)
    {R : Fin m → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hsmall : ∀ j, R j ≤ allocatedCommonProductRadius m p g) :
    let T := allocatedIdealCoverSupport (G := G) B rowSets
    let r := allocatedProductIdealSiteRadius (G := G) B rowSets
    1 ≤ r ∧ (∀ j, 0 ≤ T j) ∧
      (∀ j, partitionedIdealRadius α m + 1 ≤ T j) ∧
      (∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j) ∧
      (∀ j, (rowSets j).card * T j ≤ (r : ℝ)) ∧
      (∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4) ∧
      (∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4) := by
  intro T r
  have hgrid (j) : R j ≤ allocatedProductGridRadius (G := G) B rowSets C j :=
    (hsmall j).trans (allocatedCommonProductRadius_admissible B rowSets hp hg hdim hvars hI hn C hC hCg j).2.2.2
  have hT0 := allocatedIdealCoverSupport_nonneg (G := G) B rowSets
  have hrdom := allocatedProductIdealSiteRadius_dominates (G := G) B rowSets
  refine ⟨allocatedProductIdealSiteRadius_one_le B rowSets, hT0,
    allocatedIdealCoverSupport_ideal B rowSets, allocatedIdealCoverSupport_inactive B rowSets,
    hrdom, ?_, allocatedProductGridRadius_recovery_budget B rowSets C hC hR hgrid⟩
  intro j
  have hrow : (1 : ℝ) ≤ (rowSets j).card := by
    let a : rowSets j := Classical.choice (inferInstance : Nonempty (rowSets j))
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a.val, a.property⟩)
  have hTr : T j ≤ (r : ℝ) := by
    calc
      _ ≤ (rowSets j).card * T j := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hrow (hT0 j)
      _ ≤ _ := hrdom j
  have hT2r : T j ≤ 2 * (r : ℝ) := by linarith [r.coe_nonneg]
  apply le_trans _ (allocatedProductGridRadius_source_budget B rowSets C hC hR hgrid j)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT2r (hR j)) (by positivity)) (hC j)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped Classical

attribute [local instance 2000] fullBooleanRowSetFintype

theorem allocatedComparisonDimension_two_mul (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    2 * p ≤ allocatedComparisonDimension m p := by
  have h := (allocatedComparisonDimension_bounds m hp).2.2.2.2.2.1
  have hm : (2 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
  exact (mul_le_mul_of_nonneg_right hm hp).trans h

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

include hb bW in
theorem allocatedCanonicalSourceGeometry
    {p g : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) (hdim : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ 2 * p) :
    let D := allocatedComparisonDimension m p
    AllocatedComparisonDimensions (G := G) B (Fin dim) (fun j => (rowSets j : Type _)) D ∧
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ D ∧
      (∀ j, (Fintype.card (I j) : ℝ) ≤ D) ∧ (∀ j, (n j : ℝ) ≤ D) ∧
      (∀ j, (Fintype.card (Kcov j) : ℝ) ≤ D) ∧
      allocatedCommonProductRadius m p g ≤ allocatedProductChartRadius m D g := by
  have hpD := (allocatedComparisonDimension_bounds m hp).2.2.1
  refine ⟨allocatedComparisonDimensions_of_primitive B
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
    (by simpa only [Fintype.card_fin] using hdim) (fun _ => Subtype.val_injective)
    hp hvars hI hn, hvars.trans hpD, fun j => (hI j).trans hpD,
    fun j => (hn j).trans hpD, ?_, (allocatedCommonProductRadius_bounds m hp hg).2.2.2.2.2.1⟩
  intro j
  exact (Nat.cast_le.mpr (coefficientLatticeBasis_card_le U b hb bW j)).trans
    ((hJ j).trans (allocatedComparisonDimension_two_mul m hp))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedCommonProductRadiusLogWithCutoff {A : Type*} [Semiring A]
    (m d : ℕ) (p g : A) : A :=
  allocatedCommonProductRadiusLog (max m d) (p + (d + 1 : ℕ)) g

noncomputable def allocatedCommonProductRadiusWithCutoff (m d : ℕ) (p g : ℝ) : ℝ :=
  allocatedCommonProductRadius (max m d) (p + (d + 1 : ℕ)) g

theorem allocatedCommonProductRadiusWithCutoff_bounds (m d : ℕ) {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) :
    0 ≤ allocatedCommonProductRadiusLogWithCutoff m d p g ∧
      0 < allocatedCommonProductRadiusWithCutoff m d p g ∧
      allocatedCommonProductRadiusWithCutoff m d p g ≤ 1 ∧
      (allocatedCommonProductRadiusWithCutoff m d p g)⁻¹ =
        Real.exp (allocatedCommonProductRadiusLogWithCutoff m d p g) := by
  obtain ⟨hlog, hpos, hone, hinv, _⟩ :=
    allocatedCommonProductRadius_bounds (max m d)
      (show 0 ≤ p + (d + 1 : ℕ) by positivity) hg
  exact ⟨hlog, hpos, hone, hinv⟩

theorem exists_allocatedCommonProductRadiusLogWithCutoff_bound (m d : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p g : ℝ}, 0 ≤ p → 0 ≤ g →
      allocatedCommonProductRadiusLogWithCutoff m d p g ≤ (p + g + a) ^ a := by
  let poly : Polynomial ℕ :=
    allocatedCommonProductRadiusLogWithCutoff m d Polynomial.X Polynomial.X
  obtain ⟨a, ha, hb⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p g hp hg
  apply (allocatedCommonProductRadiusLog_mono (max m d)
    (show 0 ≤ p + (d + 1 : ℕ) by positivity) hg
    (show p + (d + 1 : ℕ) ≤ p + g + (d + 1 : ℕ) by linarith)
    (show g ≤ p + g by linarith)).trans
  simpa [poly, allocatedCommonProductRadiusLogWithCutoff, allocatedCommonProductRadiusLog,
    allocatedCommonRadiusLog, allocatedBufferedRadiusLog, allocatedBufferedRadiusInput,
    allocatedProductChartLog, allocatedIdealCoverPrimitiveLog, allocatedIdealCoverInputLog,
    allocatedSiteCoefficientLog, allocatedComparisonDimension, Polynomial.eval₂_pow]
    using hb (p + g) (add_nonneg hp hg)

theorem allocatedProductChartLog_mono_layers {m M : ℕ} (hm : m ≤ M) {D c : ℝ}
    (hD : 0 ≤ D) :
    allocatedProductChartLog m D c ≤ allocatedProductChartLog M D c := by
  unfold allocatedProductChartLog allocatedIdealCoverInputLog
  gcongr

section Charts

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

theorem allocatedBufferedRadius_inverse_from_primitive_with_cutoff (d : ℕ) {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hq : Fintype.card α ≤ d + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCg : ∀ j, C j ≤ Real.exp g) (j : Fin m) :
    (allocatedBufferedPhysicalChartRadius (G := G) B α C j)⁻¹ ≤
      Real.exp (allocatedBufferedRadiusLog (max m d) (p + (d + 1 : ℕ)) g) := by
  let M := max m d
  let p' := p + (d + 1 : ℕ)
  have hp' : 0 ≤ p' := by dsimp [p']; positivity
  have hpp' : p ≤ p' := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hd := allocatedComparisonDimensions_of_primitive_with_cutoff (G := G) (α := α)
    (O := fun _ => Finset α) B d (fun _ => id) hq (fun _ => Function.injective_id)
    hp hvars hI hn
  obtain ⟨hP, hDP, hgP, haP⟩ := allocatedBufferedRadiusInput_bounds M hp' hg
  have hpD := (allocatedComparisonDimension_bounds M hp').2.2.1
  have hqM : Fintype.card α ≤ M + 1 := hq.trans (Nat.add_le_add_right (Nat.le_max_right m d) 1)
  have hqreal : (Fintype.card α : ℝ) ≤ (M + 1 : ℕ) := Nat.cast_le.mpr hqM
  have hmreal : (m : ℝ) ≤ M := Nat.cast_le.mpr (Nat.le_max_left m d)
  have hPe : allocatedBufferedRadiusInput M p' g ≤
      Real.exp (allocatedBufferedRadiusInput M p' g) := by
    linarith [Real.add_one_le_exp (allocatedBufferedRadiusInput M p' g)]
  have hallow : ((2 * m : ℕ) + 5) * (Fintype.card α : ℝ) + 5 ≤
      allocatedBufferedRadiusInput M p' g := by
    have hmul : (((2 * m : ℕ) + 5) : ℝ) * (Fintype.card α : ℝ) ≤
        ((2 * M + 5 : ℕ) : ℝ) * (M + 1 : ℕ) := by
      apply mul_le_mul _ hqreal (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      push_cast
      linarith
    push_cast at haP hmul ⊢
    linarith
  have hi := allocatedBufferedPhysicalChartRadius_inv_le_exp_uniform B α C hC hP
    (hd.degree.trans (hDP.trans hPe)) (hd.cube.trans hDP) hallow
    (fun j => (hCg j).trans (Real.exp_le_exp.mpr hgP))
    (fun j => (hd.coefficients j).trans (hDP.trans hPe))
    (fun j => (hI j).trans (hpp'.trans (hpD.trans (hDP.trans hPe)))) j
  apply hi.trans
  apply Real.exp_le_exp.mpr
  change ((m : ℝ) + 10) * (allocatedBufferedRadiusInput M p' g +
    (Fintype.card α : ℝ) + 2) ≤
    ((M + 10 : ℕ) : ℝ) * (allocatedBufferedRadiusInput M p' g + (M + 3 : ℕ))
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hqreal ⊢
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem allocatedCommonProductRadiusWithCutoff_admissible (d : ℕ) {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hq : Fintype.card α ≤ d + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCg : ∀ j, C j ≤ Real.exp g) (j : Fin m) :
    allocatedCommonProductRadiusWithCutoff m d p g ≤
        allocatedBufferedPhysicalChartRadius (G := G) B α C j ∧
      allocatedCommonProductRadiusWithCutoff m d p g ≤
        allocatedPhysicalChartRadius (G := G) B α C 1 j ∧
      allocatedCommonProductRadiusWithCutoff m d p g ≤
        allocatedIdealCoverRadius (G := G) B rowSets C j ∧
      allocatedCommonProductRadiusWithCutoff m d p g ≤
        allocatedProductGridRadius (G := G) B rowSets C j := by
  let M := max m d
  let p' := p + (d + 1 : ℕ)
  have hp' : 0 ≤ p' := by dsimp [p']; positivity
  have hpp' : p ≤ p' := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨_, _, _, _, hcommon, hproduct, _⟩ := allocatedCommonProductRadius_bounds M hp' hg
  have hb := (allocatedCommonRadiusLog_bounds M hp' hg).2.1
  have hbuffer : allocatedCommonProductRadiusWithCutoff m d p g ≤
      allocatedBufferedPhysicalChartRadius (G := G) B α C j := by
    have hinv := (allocatedBufferedRadius_inverse_from_primitive_with_cutoff B d
      hp hg hq hvars hI hn C hC hCg j).trans (Real.exp_le_exp.mpr hb)
    have hpos := allocatedBufferedPhysicalChartRadius_pos (G := G) B α C hC j
    have h := (inv_le_inv₀ (Real.exp_pos (allocatedCommonRadiusLog M p' g))
      (inv_pos.mpr hpos)).2 hinv
    apply hcommon.trans
    simpa only [allocatedCommonRadius, Real.exp_neg, inv_inv] using h
  have hdim := allocatedComparisonDimensions_of_primitive_with_cutoff (G := G) (α := α)
    (O := fun k => (rowSets k : Type _)) B d
    (fun k => (Subtype.val : rowSets k → Finset α)) hq
    (fun _ => Subtype.val_injective) hp hvars hI hn
  have hD := (allocatedComparisonDimension_bounds M hp').1
  have hpD := (allocatedComparisonDimension_bounds M hp').2.2.1
  have hproduct' : allocatedCommonProductRadiusWithCutoff m d p g ≤
      allocatedProductChartRadius m (allocatedComparisonDimension M p') g := by
    apply hproduct.trans
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (allocatedProductChartLog_mono_layers (Nat.le_max_left m d) hD)
  obtain ⟨hgrid, hphysical, hideal⟩ := allocatedProductChartRadius_le_charts B rowSets hdim hg
    (fun k => (hI k).trans (hpp'.trans hpD))
    (fun k => (hn k).trans (hpp'.trans hpD)) C hC hCg j
  exact ⟨hbuffer, hproduct'.trans hphysical, hproduct'.trans hideal, hproduct'.trans hgrid⟩

end Charts
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem allocatedCommonProductRadiusLog_ge_geometry (m : ℕ) {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) : g ≤ allocatedCommonProductRadiusLog m p g := by
  have hinput := allocatedBufferedRadiusInput_bounds m hp hg
  have hcommon := allocatedCommonRadiusLog_bounds m hp hg
  have hproduct := (allocatedProductChartLog_bounds m (allocatedComparisonDimension_bounds m hp).1 hg).2.2.2.2.2.2
  calc
    g ≤ allocatedBufferedRadiusInput m p g := hinput.2.2.1
    _ ≤ allocatedBufferedRadiusLog m p g := by
      unfold allocatedBufferedRadiusLog
      have hm : (1 : ℝ) ≤ (m + 10 : ℕ) := by exact_mod_cast (show 1 ≤ m + 10 by omega)
      calc
        _ ≤ allocatedBufferedRadiusInput m p g + (m + 3 : ℕ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
        _ ≤ _ := le_mul_of_one_le_left (add_nonneg hinput.1 (Nat.cast_nonneg _)) hm
    _ ≤ allocatedCommonRadiusLog m p g := hcommon.2.1
    _ ≤ allocatedCommonProductRadiusLog m p g := le_add_of_nonneg_right hproduct

theorem allocatedCommonProductRadius_le_exp_neg_geometry (m : ℕ) {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) : allocatedCommonProductRadius m p g ≤ Real.exp (-g) :=
  Real.exp_le_exp.mpr (neg_le_neg (allocatedCommonProductRadiusLog_ge_geometry m hp hg))

theorem allocatedCommonProductRadius_freezing_sum (m : ℕ) (dim rank : Fin m → ℕ)
    {p c q : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hm : (m : ℝ) ≤ p) (hdim : ∀ j, (dim j : ℝ) ≤ p) (hrank : ∀ j, (rank j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCc : ∀ j, C j ≤ Real.exp c) :
    (∑ j, (dim j : ℝ) * (C j * (((rank j : ℝ) + 1) *
      allocatedCommonProductRadius m p (3 * p + c + q)))) ≤ Real.exp (-q) := by
  let R := allocatedCommonProductRadius m p (3 * p + c + q)
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hRupper : R ≤ Real.exp (-(3 * p + c + q)) :=
    allocatedCommonProductRadius_le_exp_neg_geometry m hp (by positivity)
  have hpExp : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hterm (j : Fin m) : (dim j : ℝ) * (C j * (((rank j : ℝ) + 1) * R)) ≤
      Real.exp p * (Real.exp c * (Real.exp p * R)) := by
    apply mul_le_mul ((hdim j).trans hpExp)
    · apply mul_le_mul (hCc j)
      · exact mul_le_mul_of_nonneg_right (by linarith [hrank j, Real.add_one_le_exp p]) hR
      · positivity
      · positivity
    · exact mul_nonneg (hC j) (mul_nonneg (by positivity) hR)
    · positivity
  calc
    _ ≤ ∑ _j : Fin m, Real.exp p * (Real.exp c * (Real.exp p * R)) :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ = (m : ℝ) * (Real.exp p * (Real.exp c * (Real.exp p * R))) := by simp
    _ ≤ Real.exp p * (Real.exp p * (Real.exp c * (Real.exp p * Real.exp (-(3 * p + c + q))))) := by
      apply mul_le_mul (hm.trans hpExp)
      · gcongr
      · positivity
      · positivity
    _ = Real.exp (-q) := by simp only [← Real.exp_add]; congr 1; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem exists_preparedFiniteForwardTailCap_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (x : ℝ) (a n : Fin m → ℕ) (V : Fin m → ℝ),
      0 ≤ x → (m : ℝ) ≤ x →
      (∀ j, (a j : ℝ) ≤ x) → (∀ j, (n j : ℝ) ≤ x) →
      (∀ j, 0 ≤ V j) → (∀ j, V j ≤ Real.exp x) →
      (probabilityProfileLipschitz : ℝ) ≤ Real.exp x →
      4 * (∏ j, earlyConstantDensityCap (a j) (n j)
        (allocatedCommonProductRadius m x x) (V j)) ≤ Real.exp ((x + C) ^ C) := by
  obtain ⟨Ar, hAr, hradius⟩ := exists_allocatedCommonProductRadiusLog_bound m
  let P : Polynomial ℕ := Polynomial.X + (2 * Polynomial.X + Polynomial.C Ar) ^ Ar + 1
  let Q : Polynomial ℕ := 3 * P ^ 3 + 17 * P ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro x a n V hx hm ha hn hV hVx hLipschitz
  let p : ℝ := x + (2 * x + Ar) ^ Ar + 1
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hxp : x ≤ p := by
    have hpow : 0 ≤ (2 * x + Ar) ^ Ar := by positivity
    dsimp only [p]
    linarith only [hpow]
  have hlog : allocatedCommonProductRadiusLog m x x ≤ p := by
    have h : allocatedCommonProductRadiusLog m x x ≤ (2 * x + Ar) ^ Ar := by
      simpa only [two_mul] using hradius hx hx
    dsimp only [p]
    linarith only [h, hx]
  have hb := allocatedCommonProductRadius_bounds m hx hx
  have hexp : Real.exp x ≤ Real.exp p := Real.exp_le_exp.mpr hxp
  have htail := earlyFiberCap_exp_bound a n
    (fun _ => allocatedCommonProductRadius m x x) V hp0 (hm.trans hxp)
    (fun _ => hb.2.1) hV (fun j => (ha j).trans hxp) (fun j => (hn j).trans hxp)
    (hLipschitz.trans hexp)
    (fun _ => hb.2.2.2.1.le.trans (Real.exp_le_exp.mpr hlog))
    (fun j => (hVx j).trans hexp)
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by
    linarith only [Real.add_one_le_exp (4 : ℝ)]
  have hpoly : earlyFiberCapLog p + 4 ≤ (x + C) ^ C := by
    simpa [Q, P, p, earlyFiberCapLog, Polynomial.eval₂_pow] using hbudget x hx
  calc
    4 * (∏ j, earlyConstantDensityCap (a j) (n j)
        (allocatedCommonProductRadius m x x) (V j))
      ≤ 4 * Real.exp (earlyFiberCapLog p) := mul_le_mul_of_nonneg_left htail (by norm_num)
    _ ≤ Real.exp 4 * Real.exp (earlyFiberCapLog p) :=
      mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    _ = Real.exp (earlyFiberCapLog p + 4) := by rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp ((x + C) ^ C) := Real.exp_le_exp.mpr hpoly

noncomputable def preparedFiniteForwardTailCapExponent (m : ℕ) : ℕ :=
  Classical.choose (exists_preparedFiniteForwardTailCap_budget m)

theorem preparedFiniteForwardTailCapExponent_two_le (m : ℕ) :
    2 ≤ preparedFiniteForwardTailCapExponent m :=
  (Classical.choose_spec (exists_preparedFiniteForwardTailCap_budget m)).1

theorem preparedFiniteForwardTailCap_le_exp (m : ℕ)
    (x : ℝ) (a n : Fin m → ℕ) (V : Fin m → ℝ)
    (hx : 0 ≤ x) (hm : (m : ℝ) ≤ x)
    (ha : ∀ j, (a j : ℝ) ≤ x) (hn : ∀ j, (n j : ℝ) ≤ x)
    (hV : ∀ j, 0 ≤ V j) (hVx : ∀ j, V j ≤ Real.exp x)
    (hLipschitz : (probabilityProfileLipschitz : ℝ) ≤ Real.exp x) :
    4 * (∏ j, earlyConstantDensityCap (a j) (n j)
      (allocatedCommonProductRadius m x x) (V j)) ≤
      Real.exp ((x + preparedFiniteForwardTailCapExponent m) ^
        preparedFiniteForwardTailCapExponent m) :=
  (Classical.choose_spec (exists_preparedFiniteForwardTailCap_budget m)).2
    x a n V hx hm ha hn hV hVx hLipschitz

theorem preparedFiniteForward_shiftedPower_le_work (A C : ℕ)
    (stageCountConstant : ℕ → ℕ) (stage : ℕ) {x : ℝ}
    (hA : 2 ≤ A) (hC : C ≤ A) (hx : 0 ≤ x) :
    (x + C) ^ C ≤ preparedFiniteForwardWork A stageCountConstant stage x := by
  have hp := preparedFiniteForwardParameter_nonneg A stageCountConstant stage hx
  have hxp := le_preparedFiniteForwardParameter A stageCountConstant stage hx
  have hAreal : (2 : ℝ) ≤ A := Nat.cast_le.mpr hA
  have hCreal : (C : ℝ) ≤ A := Nat.cast_le.mpr hC
  rw [preparedFiniteForwardWork_eq]
  exact (pow_le_pow_left₀ (add_nonneg hx (Nat.cast_nonneg C))
    (add_le_add hxp hCreal) C).trans
      (pow_le_pow_right₀ (by linarith only [hp, hAreal]) hC)

theorem preparedFiniteForwardTailCap_le_exp_work (m A : ℕ)
    (stageCountConstant : ℕ → ℕ) (stage : ℕ)
    (x : ℝ) (a n : Fin m → ℕ) (V : Fin m → ℝ)
    (hA : 2 ≤ A) (hC : preparedFiniteForwardTailCapExponent m ≤ A)
    (hx : 0 ≤ x) (hm : (m : ℝ) ≤ x)
    (ha : ∀ j, (a j : ℝ) ≤ x) (hn : ∀ j, (n j : ℝ) ≤ x)
    (hV : ∀ j, 0 ≤ V j) (hVx : ∀ j, V j ≤ Real.exp x)
    (hLipschitz : (probabilityProfileLipschitz : ℝ) ≤ Real.exp x) :
    4 * (∏ j, earlyConstantDensityCap (a j) (n j)
      (allocatedCommonProductRadius m x x) (V j)) ≤
      Real.exp (preparedFiniteForwardWork A stageCountConstant stage x) :=
  (preparedFiniteForwardTailCap_le_exp m x a n V hx hm ha hn hV hVx hLipschitz).trans
    (Real.exp_le_exp.mpr (preparedFiniteForward_shiftedPower_le_work A
      (preparedFiniteForwardTailCapExponent m) stageCountConstant stage hA hC hx))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable [∀ j, Nonempty (rowSets j)]

theorem allocatedCanonicalSlice_source_geometry_with_cutoff (d : ℕ)
    {p g : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) (hdim : Fintype.card α ≤ d + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCg : ∀ j, C j ≤ Real.exp g)
    {R : Fin m → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hsmall : ∀ j, R j ≤ allocatedCommonProductRadiusWithCutoff m d p g) :
    let T := allocatedIdealCoverSupport (G := G) B rowSets
    let r := allocatedProductIdealSiteRadius (G := G) B rowSets
    1 ≤ r ∧ (∀ j, 0 ≤ T j) ∧
      (∀ j, partitionedIdealRadius α m + 1 ≤ T j) ∧
      (∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j) ∧
      (∀ j, (rowSets j).card * T j ≤ (r : ℝ)) ∧
      (∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4) ∧
      (∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4) := by
  intro T r
  have hgrid (j) : R j ≤ allocatedProductGridRadius (G := G) B rowSets C j :=
    (hsmall j).trans (allocatedCommonProductRadiusWithCutoff_admissible B rowSets d hp hg hdim hvars hI hn C hC hCg j).2.2.2
  have hT0 := allocatedIdealCoverSupport_nonneg (G := G) B rowSets
  have hrdom := allocatedProductIdealSiteRadius_dominates (G := G) B rowSets
  refine ⟨allocatedProductIdealSiteRadius_one_le B rowSets, hT0,
    allocatedIdealCoverSupport_ideal B rowSets, allocatedIdealCoverSupport_inactive B rowSets,
    hrdom, ?_, allocatedProductGridRadius_recovery_budget B rowSets C hC hR hgrid⟩
  intro j
  have hrow : (1 : ℝ) ≤ (rowSets j).card := by
    let a : rowSets j := Classical.choice (inferInstance : Nonempty (rowSets j))
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a.val, a.property⟩)
  have hTr : T j ≤ (r : ℝ) := by
    calc
      _ ≤ (rowSets j).card * T j := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hrow (hT0 j)
      _ ≤ _ := hrdom j
  have hT2r : T j ≤ 2 * (r : ℝ) := by linarith [r.coe_nonneg]
  apply le_trans _ (allocatedProductGridRadius_source_budget B rowSets C hC hR hgrid j)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT2r (hR j)) (by positivity)) (hC j)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uG uI uB uα
open scoped Classical BigOperators NNReal

theorem exists_preparedUniformEarlyRadius_with_cutoff (m d : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {p g : ℝ}, 0 ≤ p → 0 ≤ g →
      let pRadius := allocatedCommonProductRadiusLogWithCutoff m d p g
      let R : Fin m → ℝ := fun _ => allocatedCommonProductRadiusWithCutoff m d p g
      pRadius ∈ Set.Icc 0 ((p + g + A) ^ A) ∧
      (∀ j, 0 < R j ∧ R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      ∀ {G : Type uG} [Fintype G] {I : Fin m → Type uI} [∀ j, Fintype (I j)]
        {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
        {α : Type uα} [Fintype α] (rowSets : Fin m → Finset (Finset α))
        [∀ j, Nonempty (rowSets j)],
        Fintype.card α ≤ d + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        let T := allocatedIdealCoverSupport (G := G) B rowSets
        let r := allocatedProductIdealSiteRadius (G := G) B rowSets
        1 ≤ r ∧ (∀ j, 0 ≤ T j) ∧
        (∀ j, partitionedIdealRadius α m + 1 ≤ T j) ∧
        (∀ j, (Fintype.card (BoundedCoefficientExponent
          (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
          ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j) ∧
        (∀ j, (rowSets j).card * T j ≤ (r : ℝ)) ∧
        ∀ C : Fin m → ℝ, (∀ j, 0 ≤ C j) → (∀ j, C j ≤ Real.exp g) →
          (∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4) ∧
          (∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4) ∧
          (∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
            (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4) := by
  obtain ⟨A, hA, hbound⟩ := exists_allocatedCommonProductRadiusLogWithCutoff_bound m d
  refine ⟨A, hA, ?_⟩
  intro p g hp hg pRadius R
  obtain ⟨hlog, hpos, hone, hinv⟩ := allocatedCommonProductRadiusWithCutoff_bounds m d hp hg
  refine ⟨⟨hlog, hbound hp hg⟩, fun _ => ⟨hpos, hone, hinv.le⟩, ?_⟩
  intro G _ I _ n B _ α _ rowSets _ hdim hvars hI hn
  dsimp only
  have hgeo := allocatedCanonicalSlice_source_geometry_with_cutoff B rowSets d hp hg hdim hvars hI hn
    (fun _ => 0) (fun _ => le_refl 0) (fun _ => Real.exp_nonneg g)
    (fun _ => hpos.le) (fun _ => le_refl (allocatedCommonProductRadiusWithCutoff m d p g))
  refine ⟨hgeo.1, hgeo.2.1, hgeo.2.2.1, hgeo.2.2.2.1, hgeo.2.2.2.2.1, ?_⟩
  intro C hC hCg
  have hgeometry := allocatedCanonicalSlice_source_geometry_with_cutoff B rowSets d hp hg hdim hvars hI hn
    C hC hCg (fun _ => hpos.le) (fun _ => le_refl (allocatedCommonProductRadiusWithCutoff m d p g))
  refine ⟨?_, hgeometry.2.2.2.2.2.1, hgeometry.2.2.2.2.2.2⟩
  intro j
  have hT : 1 ≤ allocatedIdealCoverSupport (G := G) B rowSets j := by
    linarith [hgeometry.2.2.1 j, partitionedIdealRadius_nonneg α m]
  calc
    _ = C j * (((Fintype.card (I j) : ℝ) + 1) * (1 * R j)) := by ring
    _ ≤ C j * (((Fintype.card (I j) : ℝ) + 1) *
        (allocatedIdealCoverSupport (G := G) B rowSets j * R j)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hpos.le) (by positivity)) (hC j)
    _ ≤ _ := hgeometry.2.2.2.2.2.1 j

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProductPrefactorMeasurable
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr

theorem allocatedProductSiteCutoff_measurable :
    Measurable (allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr) := by
  unfold allocatedProductSiteCutoff
  apply Finset.measurable_prod
  intro s _
  apply (allocatedBufferedSiteChartFactor_measurable B U b S o hb bW d r hr
    (fun _ => 1) (LipschitzWith.const 1) (fun _ => by simp)).comp
  have hcont : Continuous (fun y : EuclideanJetLayers U rowTypes => coveredRowsSiteValue rowSets U y s) := by
    unfold coveredRowsSiteValue
    fun_prop
  exact hcont.measurable

theorem allocatedProductFullGridPrefactor_measurable (hf : Measurable f) :
    Measurable (allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f) := by
  unfold allocatedProductFullGridPrefactor
  apply (allocatedProductSiteCutoff_measurable B U b S rowSets d r hr hb o bW).mul
  apply measurable_const.mul
  exact Complex.measurable_ofReal.comp
    (allocatedWholeMaskedGridlessProfile_measurable B U b S x y₀ rows hb o bW d q f hf)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedRecenteredSeparatedMass
noncomputable section
namespace OAI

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

theorem allocatedWholeProfile_recentered_mass :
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
    (allocatedErrorKernelLip B U b S (O := rowTypes) 1 A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) 1 A V ≤ Real.exp P₀ →
    let mass := A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∀ (W : ℝ) (_hW : 0 ≤ W) (ξ : ℝ), 0 < ξ →
    let H := trimmedSpatialRootScale ρ N stride
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y q f z : ℂ)
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    ∀ (reference : (PrincipalTupleIndex B (layerSamplerDegree I n) →
        Option (Fin dim) → ZMod (residueRefinedPeriod q stride)) →
        PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
      (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    law.mean (allocatedRecenteredProfileMass (W := W) (τ := ρ) (ξ := ξ)
      B U b S X q stride reference x N base cells point profile) ≤
      factor * (mass + 2 * δFourier + ε) := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride N hsize₁ hrank hR₁
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP
    mass W hW ξ hξ H law point profile factor reference base cells V₀ hZ₀ hrows hscale
  let T := trimmedSpatialSlopeScale W ρ N stride
  have hprevious := allocatedWholeProfile_reference_envelope_mass B U b hR hσ S q (K := K) hSampling
  have henv := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride N hsize₁ hrank hR₁
    δFourier LFourier hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
  have hN (t : X) : 0 < N t := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  have hscales (t : X) : 0 < H t ∧ 0 < T t := trimmedSpatial_scales_pos hW hρ N stride t (hN t) (hs t)
  let volumeOut := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
  have hA : 0 < volumeOut := Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales t).1 (hscales t).2 (Nat.cast_pos.mpr S.positive) i))
  have hfactor : 0 ≤ factor := mul_nonneg
    (pow_nonneg (div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le) _)
    (pow_nonneg (pow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg S.value)) _) _)
  have hV₀ : ∀ z, 0 < V₀ z := narrowTrimmedSpatialWidths_pos hW hρ hξ N hN
  have hcell (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
      (a : cells) :
      (∑ v ∈ spatialWindow H 4, ‖profile y (point
        (allocatedWholeResidueReconstruction B U b S X q stride reference x base
          (principalResidueLabel (residueRefinedPeriod q stride) y) a.val v))‖) / volumeOut ≤
        factor * (mass + 2 * δFourier + ε) := by
    let y₀ := reference (principalResidueLabel (residueRefinedPeriod q stride) y)
    let root := allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀
    let dirs := allocatedPhysicalCubeDirections B U b S x y₀
    let cell := columnResiduePattern stride (standardPhysicalCubeFrame
      (physicalCubeRootDifferences root dirs 0 (boundedColumnResidueRepresentative stride a.val)))
    have sampled := henv base cell y
    have hraw := physicalReconstruction_sum_le_sampled_mass stride hs root dirs a.val H
      (fun t => (hscales t).1)
      (fun t i => (allocatedPhysicalCube_coefficient_row_sum B U b S (fun _ => 0) x y₀ i).trans (hrows t))
      hscale (fun v => |allocatedWholeMaskedCoveredProfile (O := rowTypes)
        B U b hR hσ S x (rows) hb o bW d y q f (point (translatePhysicalCube base v))|)
      (fun _ => abs_nonneg _) sampled.1
    rw [referenceJetEnvelope_anisotropic_volume stride hs H T (Nat.cast_pos.mpr S.positive).ne'
      (trimmedSpatial_scale_ratio hW N stride)] at hraw
    have hbig := hraw.trans (mul_le_mul_of_nonneg_left sampled.2 (mul_nonneg hfactor hA.le))
    have hrec (v) : allocatedWholeResidueReconstruction B U b S X q stride reference x base
        (principalResidueLabel (residueRefinedPeriod q stride) y) a.val v =
        translatePhysicalCube base (physicalResidueReconstruction root dirs 0
          (boundedColumnResidueRepresentative stride a.val) stride v) :=
      physicalResidueReconstruction_translate _ _ _ _ _ _
    have hsum : (∑ v ∈ spatialWindow H 4, ‖profile y (point
        (allocatedWholeResidueReconstruction B U b S X q stride reference x base
          (principalResidueLabel (residueRefinedPeriod q stride) y) a.val v))‖) ≤
        (factor * volumeOut) * (mass + 2 * δFourier + ε) := by
      simpa only [hrec, profile, Complex.norm_real, Real.norm_eq_abs] using hbig
    calc
      _ ≤ ((factor * volumeOut) * (mass + 2 * δFourier + ε)) / volumeOut :=
        div_le_div_of_nonneg_right hsum hA.le
      _ = _ := by field_simp [hA.ne']
  have hlocal (y) : allocatedRecenteredProfileMass (W := W) (τ := ρ) (ξ := ξ)
      B U b S X q stride reference x N base cells point profile y ≤ factor * (mass + 2 * δFourier + ε) := by
    change (∑ a : cells, selectedResidueCellWeight stride cells V₀ a *
      ((∑ v ∈ spatialWindow H 4, ‖profile y (point
        (allocatedWholeResidueReconstruction B U b S X q stride reference x base
          (principalResidueLabel (residueRefinedPeriod q stride) y) a.val v))‖) / volumeOut)) ≤ _
    calc
      _ ≤ ∑ a : cells, selectedResidueCellWeight stride cells V₀ a * (factor * (mass + 2 * δFourier + ε)) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hcell y a)
          (selectedResidueCellWeight_nonneg stride cells V₀ a))
      _ = _ := by rw [← Finset.sum_mul, selectedResidueCellWeight_sum stride cells V₀ hV₀ hZ₀, one_mul]
  exact (law.mean_mono hlocal).trans_eq (law.mean_const _)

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

theorem allocatedWholeProfile_recentered_primitive_mass
    {p₁ w v : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hp₁four : 4 ≤ p₁)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁) :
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
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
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
    ∀ (W : ℝ) (_hW : 0 ≤ W) (ξ : ℝ), 0 < ξ →
    let H := trimmedSpatialRootScale ρ N stride
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y q f z : ℂ)
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    ∀ (reference : (PrincipalTupleIndex B (layerSamplerDegree I n) →
        Option (Fin dim) → ZMod (residueRefinedPeriod q stride)) →
        PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
      (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    law.mean (allocatedRecenteredProfileMass (W := W) (τ := ρ) (ξ := ξ)
      B U b S X q stride reference x N base cells point profile) ≤
      factor * Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v + 1) := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp X _ _ P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW ξ hξ H law point profile factor
    reference base cells V₀ hZ₀ hrows hscale
  have hquarter : (1 / 4 : ℝ)⁻¹ ≤ Real.exp p₁ := by
    norm_num
    linarith [Real.add_one_le_exp p₁]
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  obtain ⟨hLF, hpP, hamb, hδL, hLip, hfreq, hcoeff⟩ :=
    allocatedSiteErrorPrimitive_fourier_budget B U b S (rows) hrowdim
      (fun _ => Subtype.val_injective) hb bW M₀ q hqM 1 CM Cf C V
      hp₁ hw hv hvars hI hn₁ hJ (le_refl _) hM₀ hS₁ hCexp hVexp hCMexp hCfexp hquarter
  have heP := Real.exp_le_exp.mpr hbudget
  have hquarterP : 1 / (1 / 4 : ℝ) ≤ Real.exp P₀ := by
    simpa only [one_div] using hquarter.trans (Real.exp_le_exp.mpr (hpP.trans hbudget))
  have hprevious := allocatedWholeProfile_recentered_mass B U b hR hσ S q (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ (1 / 4)
    hS hSP hρ (by norm_num) hρP hquarterP hstride N hsize₁ hrank hR₁
    (1 / 4) (allocatedSiteErrorFourierInput m p₁ w v) (by norm_num) hLF hamb hδL
    hLip (hfreq.trans heP) (hcoeff.trans heP) W hW ξ hξ reference base cells hZ₀ hrows hscale
  have hmass := allocatedSiteSpatialMass_primitive_bound B U b (rows) hrowdim
    (fun _ => Subtype.val_injective) hb bW M₀ q hqM CM Cf C hp₁ hw hvars hI hn₁ hJ hM₀ hCexp hCMexp hCfexp
  let L := allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v
  have hL : 0 ≤ L := allocatedSiteSpatialMassLog_nonneg (allocatedComparisonDimension_bounds m hp₁).1 hw hv
  have hOne : 1 ≤ Real.exp L := Real.one_le_exp hL
  have htotal :
      ((Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
        CM ^ Fintype.card (LayerSamplerAxis I n) * Cf : ℝ≥0) : ℝ) *
        (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
          Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1) +
        2 * (1 / 4 : ℝ) + 1 / 4 ≤ Real.exp (L + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hfactor : 0 ≤ factor := mul_nonneg
    (pow_nonneg (div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le) _)
    (pow_nonneg (pow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg S.value)) _) _)
  exact hbound.trans (mul_le_mul_of_nonneg_left htotal hfactor)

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

theorem allocatedWholeProfile_recentered_separated_mass
    {pAccuracy pSampling w v : ℝ} (hpAccuracy : 0 ≤ pAccuracy)
    (hAccuracySampling : pAccuracy ≤ pSampling) (hw : 0 ≤ w) (hv : 0 ≤ v) (hpAccuracyfour : 4 ≤ pAccuracy)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pAccuracy)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pAccuracy) (hn₁ : ∀ j, (n j : ℝ) ≤ pAccuracy)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ pAccuracy)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp pAccuracy)
    (hS₁ : (S.value : ℝ) ≤ Real.exp pSampling) :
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
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp pAccuracy) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp pAccuracy)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m pSampling w v ≤ P₀)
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
    ∀ (W : ℝ) (_hW : 0 ≤ W) (ξ : ℝ), 0 < ξ →
    let H := trimmedSpatialRootScale ρ N stride
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y q f z : ℂ)
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    ∀ (reference : (PrincipalTupleIndex B (layerSamplerDegree I n) →
        Option (Fin dim) → ZMod (residueRefinedPeriod q stride)) →
        PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
      (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    law.mean (allocatedRecenteredProfileMass (W := W) (τ := ρ) (ξ := ξ)
      B U b S X q stride reference x N base cells point profile) ≤
      factor * Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m pAccuracy) w v + 1) := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp X _ _ P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW ξ hξ H law point profile factor
    reference base cells V₀ hZ₀ hrows hscale
  have hquarter : (1 / 4 : ℝ)⁻¹ ≤ Real.exp pSampling := by
    norm_num
    linarith [Real.add_one_le_exp pSampling]
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  obtain ⟨hLF, hpP, hamb, hδL, hLip, hfreq, hcoeff⟩ :=
    allocatedSiteErrorPrimitive_fourier_budget B U b S (rows) hrowdim
      (fun _ => Subtype.val_injective) hb bW M₀ q hqM 1 CM Cf C V
      (hpAccuracy.trans hAccuracySampling) hw hv (hvars.trans hAccuracySampling)
      (fun j => (hI j).trans hAccuracySampling) (fun j => (hn₁ j).trans hAccuracySampling)
      (fun j => (hJ j).trans hAccuracySampling) (le_refl _)
      (hM₀.trans (Real.exp_le_exp.mpr hAccuracySampling)) hS₁
      (fun j => (hCexp j).trans (Real.exp_le_exp.mpr hAccuracySampling))
      (fun j => (hVexp j).trans (Real.exp_le_exp.mpr hAccuracySampling)) hCMexp hCfexp hquarter
  have heP := Real.exp_le_exp.mpr hbudget
  have hquarterP : 1 / (1 / 4 : ℝ) ≤ Real.exp P₀ := by
    simpa only [one_div] using hquarter.trans (Real.exp_le_exp.mpr (hpP.trans hbudget))
  have hprevious := allocatedWholeProfile_recentered_mass B U b hR hσ S q (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ (1 / 4)
    hS hSP hρ (by norm_num) hρP hquarterP hstride N hsize₁ hrank hR₁
    (1 / 4) (allocatedSiteErrorFourierInput m pSampling w v) (by norm_num) hLF hamb hδL
    hLip (hfreq.trans heP) (hcoeff.trans heP) W hW ξ hξ reference base cells hZ₀ hrows hscale
  have hmass := allocatedSiteSpatialMass_primitive_bound B U b (rows) hrowdim
    (fun _ => Subtype.val_injective) hb bW M₀ q hqM CM Cf C hpAccuracy hw hvars hI hn₁ hJ hM₀ hCexp hCMexp hCfexp
  let L := allocatedSiteSpatialMassLog (allocatedComparisonDimension m pAccuracy) w v
  have hL : 0 ≤ L := allocatedSiteSpatialMassLog_nonneg (allocatedComparisonDimension_bounds m hpAccuracy).1 hw hv
  have hOne : 1 ≤ Real.exp L := Real.one_le_exp hL
  have htotal :
      ((Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
        CM ^ Fintype.card (LayerSamplerAxis I n) * Cf : ℝ≥0) : ℝ) *
        (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
          Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1) +
        2 * (1 / 4 : ℝ) + 1 / 4 ≤ Real.exp (L + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hfactor : 0 ≤ factor := mul_nonneg
    (pow_nonneg (div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le) _)
    (pow_nonneg (pow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg S.value)) _) _)
  exact hbound.trans (mul_le_mul_of_nonneg_left htotal hfactor)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedIdealRowTransport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (X : Type*) [Fintype X]
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
    (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
    (allocatedPrincipalSides B U b S))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Z : ℝ)
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (p j) e ∈ U j)

local notation "standardRows" => (fun j : Fin m =>
  (Subtype.val : BoundedBooleanJet (Fin dim) (Fin.val j + 1) → Finset (Fin dim)))
local notation "fullRows" => (fun j : Fin m =>
  (Subtype.val : boundedBooleanJetRows (Fin dim) (Fin.val j + 1) → Finset (Fin dim)))

theorem allocatedWholeIdealReference_full_rows (δ : ℝ≥0) :
    allocatedWholeIdealReference (τ := τ) (ξ := ξ)
      B U b hR hσ S x standardRows X hM selection hx modulus q reference hb o bW d
      N hW mesh base cells (physicalCubeEuclideanSample U d p hmem) test Z δ =
    allocatedWholeIdealReference (τ := τ) (ξ := ξ)
      B U b hR hσ S x fullRows X hM selection hx modulus q reference hb o bW d
      N hW mesh base cells (physicalCubeRowSample U d fullRows p hmem) test Z δ := by
  let P (O : Fin m → Type) [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset (Fin dim)) : Prop :=
    allocatedWholeIdealReference (τ := τ) (ξ := ξ)
      B U b hR hσ S x standardRows X hM selection hx modulus q reference hb o bW d
      N hW mesh base cells (physicalCubeEuclideanSample U d p hmem) test Z δ =
    allocatedWholeIdealReference (τ := τ) (ξ := ξ)
      B U b hR hσ S x rows X hM selection hx modulus q reference hb o bW d
      N hW mesh base cells (physicalCubeRowSample U d rows p hmem) test Z δ
  have hP : P (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1)) standardRows := by
    rfl
  exact boundedBooleanJetRows_family_transport (fun j : Fin m => Fin.val j + 1) P hP
    (fun j => fullBooleanRowSetFintype dim (Fin.val j + 1))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedSlicedNaturalSiteError
noncomputable section
namespace OAI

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

theorem allocatedSupportedSlicedFullGridNaturalSite_error
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hcap : ∀ a (x : G → IntegerScalarCubeBox α S.value) z,
      ‖(((axisN a : ℝ) ^ (rowSets (ig a).1).card *
        (allocatedSupportedSlicedPhysicalGridPMF B U b hR hσ S q r H step c hH hsubset hcell
          (ig a).1 (ig a).2 (rowSets (ig a).1) x z).toReal : ℝ) : ℂ)‖ ≤ C)
    (he : ∀ a (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
      (∀ t ∉ rowSets (ig a).1, booleanCoefficient y t = 0) →
      ‖(((axisN a : ℝ) ^ (rowSets (ig a).1).card *
        (allocatedSupportedSlicedPhysicalGridPMF B U b hR hσ S q r H step c hH hsubset hcell
          (ig a).1 (ig a).2 (rowSets (ig a).1) x (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) -
        (e a).integerEval (axisN a) y‖ ≤ uniformProductAccuracy (Fintype.card gridAxes) C δ)
    (x : G → IntegerScalarCubeBox α S.value) (z : AllocatedFrozenJetRows B U b S rowTypes) :
    ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
        (allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x z : ℂ) -
      allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ δ := by
  let y := allocatedFullGridSiteValues B U b S rowSets z
  have hc (a : gridAxes) (t : rowSets (ig a).1) :
      booleanCoefficient (fun s => y s a) t.val = allocatedGridIntegerValues B U b S rowSets a (z a) t :=
    integerBooleanSitesFromRows_coefficient_mem _ _ t
  have hy (a : gridAxes) (t : Finset α) (ht : t ∉ rowSets (ig a).1) :
      booleanCoefficient (fun s => y s a) t = 0 := integerBooleanSitesFromRows_coefficient_outside _ _ t ht
  have h := allocatedSupportedSlicedJointGrid_site_approximation B U b hR hσ S q r H step c hH hsubset hcell
    ig (fun a => rowSets (ig a).1) (allocatedGridIntegerAxis_injective B U b S)
    (allocatedGridIntegerAxis_grid B U b S) axisN e hC hδ hcap he x y hy
  have hmass := allocatedSupportedSlicedPhysicalGrid_joint_mass B U b hR hσ S q r H step c hH hsubset hcell
    ig (fun a => rowSets (ig a).1) x (allocatedGridIntegerAxis_injective B U b S)
    (allocatedGridIntegerAxis_grid B U b S) (fun a t => booleanCoefficient (fun s => y s a) t)
  have heq : (∏ a : gridAxes, (allocatedSupportedSlicedPhysicalGridPMF B U b hR hσ S q r H step c hH hsubset hcell
        (ig a).1 (ig a).2 (rowSets (ig a).1) x (fun t => booleanCoefficient (fun s => y s a) t)).toReal) =
      allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x z := by
    apply Finset.prod_congr rfl
    intro a _
    congr 2
    funext t
    exact hc a t
  rw [hmass, heq, Complex.ofReal_mul] at h
  exact h

end Erdos3.VectorPolynomial

end

end OAI
end

