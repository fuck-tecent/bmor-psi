import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Lemmas
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T36

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.VariableChange
section
section
open MvPolynomial
namespace WeierstrassCurve
variable {R : Type*} [CommRing R]
namespace VariableChange
def toMatrix (C : VariableChange R) : Matrix (Fin 3) (Fin 3) R :=
  !![(C.u : R) ^ 2, 0, C.r; (C.u : R) ^ 2 * C.s, (C.u : R) ^ 3, C.t; 0, 0, 1]
theorem toMatrix_def (C : VariableChange R) :
    C.toMatrix = !![(C.u : R) ^ 2, 0, C.r; (C.u : R) ^ 2 * C.s, (C.u : R) ^ 3, C.t; 0, 0, 1] :=
  (rfl)
@[simp]
theorem toMatrix_one : toMatrix (1 : VariableChange R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, one_def]
@[simp]
theorem toMatrix_mul (C C' : VariableChange R) : toMatrix (C * C') = toMatrix C' * toMatrix C := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, mul_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring
theorem toMatrix_mul_toMatrix_inv (C : VariableChange R) : toMatrix C * toMatrix C⁻¹ = 1 := by
  rw [← toMatrix_mul, inv_mul_cancel, toMatrix_one]
theorem toMatrix_inv_mul_toMatrix (C : VariableChange R) : toMatrix C⁻¹ * toMatrix C = 1 := by
  rw [← toMatrix_mul, mul_inv_cancel, toMatrix_one]
@[simp]
theorem toMatrix_map {S : Type*} [CommRing S] (C : VariableChange R) (f : R →+* S) :
    (C.map f).toMatrix = C.toMatrix.map f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix]
theorem toMatrix_injective :
    Function.Injective (toMatrix : VariableChange R → Matrix (Fin 3) (Fin 3) R) := by
  intro C C' h
  simp only [toMatrix_def, Equiv.apply_eq_iff_eq, Matrix.vecCons_inj, and_true, true_and] at h
  obtain ⟨⟨h00, h02⟩, h10, h11, h12⟩ := h
  have hu : (C.u : R) = C'.u :=
    (C.u.isUnit.pow 2).mul_left_cancel (by linear_combination h11 - (C'.u : R) * h00)
  exact VariableChange.ext (Units.ext hu) h02
    ((C.u.isUnit.pow 2).mul_left_cancel (by rw [h10, h00])) h12
@[simp]
theorem toMatrix_inj {C C' : VariableChange R} : C.toMatrix = C'.toMatrix ↔ C = C' :=
  toMatrix_injective.eq_iff
open Matrix in
@[simp]
theorem toMatrix_mulVec_two (C : VariableChange R) (P : Fin 3 → R) :
    (C.toMatrix *ᵥ P) 2 = P 2 := by
  simp [toMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
section Field
variable {F : Type*} [Field F] (C : VariableChange F) {P : Fin 3 → F}
open Matrix
theorem toMatrix_mulVec_zero_div (hP : P 2 ≠ 0) :
    (C.toMatrix *ᵥ P) 0 / P 2 = (C.u : F) ^ 2 * (P 0 / P 2) + C.r := by
  field_simp
  simp [toMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring
theorem toMatrix_mulVec_one_div (hP : P 2 ≠ 0) :
    (C.toMatrix *ᵥ P) 1 / P 2 =
      (C.u : F) ^ 3 * (P 1 / P 2) + (C.u : F) ^ 2 * C.s * (P 0 / P 2) + C.t := by
  field_simp
  simp [toMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring
end Field
end VariableChange
namespace Projective
variable (W : WeierstrassCurve R) (C : VariableChange R)
theorem linearSubst_polynomial :
    linearSubst C.toMatrix W.toProjective.polynomial =
      MvPolynomial.C ((C.u : R) ^ 6) * (C • W).toProjective.polynomial := by
  have h₁ : (C.u : R) * (C • W).a₁ = W.a₁ + 2 * C.s := by
    simp only [variableChange_a₁, Units.mul_inv_cancel_left]
  have h₂ : (C.u : R) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
    simp only [variableChange_a₂, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
  have h₃ : (C.u : R) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
    simp only [variableChange_a₃, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
  have h₄ : (C.u : R) ^ 4 * (C • W).a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂
      - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
    simp only [variableChange_a₄, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
  have h₆ : (C.u : R) ^ 6 * (C • W).a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3
      - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
    simp only [variableChange_a₆, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]
  replace h₁ := congr((MvPolynomial.C $h₁ : MvPolynomial (Fin 3) R))
  replace h₂ := congr((MvPolynomial.C $h₂ : MvPolynomial (Fin 3) R))
  replace h₃ := congr((MvPolynomial.C $h₃ : MvPolynomial (Fin 3) R))
  replace h₄ := congr((MvPolynomial.C $h₄ : MvPolynomial (Fin 3) R))
  replace h₆ := congr((MvPolynomial.C $h₆ : MvPolynomial (Fin 3) R))
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h₁ h₂ h₃ h₄ h₆
  simp [polynomial, VariableChange.toMatrix, Fin.sum_univ_three]
  linear_combination -(MvPolynomial.C (C.u : R) ^ 5 * X 0 * X 1 * X 2) * h₁
    + MvPolynomial.C (C.u : R) ^ 4 * X 0 ^ 2 * X 2 * h₂
    - MvPolynomial.C (C.u : R) ^ 3 * X 1 * X 2 ^ 2 * h₃
    + MvPolynomial.C (C.u : R) ^ 2 * X 0 * X 2 ^ 2 * h₄ + X 2 ^ 3 * h₆
private noncomputable def linearSubstEquiv : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  AlgEquiv.ofAlgHom (linearSubst C.toMatrix) (linearSubst C⁻¹.toMatrix)
    (by rw [← linearSubst_mul, VariableChange.toMatrix_inv_mul_toMatrix, linearSubst_one])
    (by rw [← linearSubst_mul, VariableChange.toMatrix_mul_toMatrix_inv, linearSubst_one])
private theorem linearSubstEquiv_apply (p : MvPolynomial (Fin 3) R) :
    linearSubstEquiv C p = linearSubst C.toMatrix p :=
  rfl
noncomputable def variableChangeEquiv :
    W.toProjective.CoordinateRing ≃ₐ[R] (C • W).toProjective.CoordinateRing :=
  Ideal.quotientEquivAlg _ _ (linearSubstEquiv C) <| by
    rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, linearSubstEquiv_apply,
      linearSubst_polynomial, Ideal.span_singleton_mul_left_unit
      ((C.u.isUnit.pow 6).map MvPolynomial.C)]
@[simp]
theorem variableChangeEquiv_mk (p : MvPolynomial (Fin 3) R) :
    variableChangeEquiv W C (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (linearSubst C.toMatrix p) :=
  (rfl)
@[simp]
theorem variableChangeEquiv_symm_mk (p : MvPolynomial (Fin 3) R) :
    (variableChangeEquiv W C).symm (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (linearSubst C⁻¹.toMatrix p) :=
  (rfl)
@[simp]
theorem variableChangeEquiv_one :
    variableChangeEquiv W 1 = Ideal.quotientEquivAlgOfEq R (by rw [one_smul]) := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp
@[simp]
theorem variableChangeEquiv_mul (C' : VariableChange R) :
    variableChangeEquiv W (C * C') =
      ((variableChangeEquiv W C').trans (variableChangeEquiv (C' • W) C)).trans
        (Ideal.quotientEquivAlgOfEq R (by rw [mul_smul])) := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [linearSubst_mul_apply]
theorem variableChangeEquiv_mem_grading {n : ℕ} {x : W.toProjective.CoordinateRing}
    (hx : x ∈ W.toProjective.grading n) :
    variableChangeEquiv W C x ∈ (C • W).toProjective.grading n := by
  obtain ⟨p, hp, rfl⟩ := W.toProjective.mem_grading_iff.mp hx
  rw [variableChangeEquiv_mk]
  exact mk_mem_grading _ (hp.linearSubst _)
theorem variableChangeEquiv_symm_mem_grading {n : ℕ} {x : (C • W).toProjective.CoordinateRing}
    (hx : x ∈ (C • W).toProjective.grading n) :
    (variableChangeEquiv W C).symm x ∈ W.toProjective.grading n := by
  obtain ⟨p, hp, rfl⟩ := (C • W).toProjective.mem_grading_iff.mp hx
  rw [variableChangeEquiv_symm_mk]
  exact mk_mem_grading _ (hp.linearSubst _)
open Matrix in
theorem equation_variableChange (P : Fin 3 → R) :
    (C • W).toProjective.Equation P ↔ W.toProjective.Equation (C.toMatrix *ᵥ P) := by
  rw [Projective.Equation, Projective.Equation, ← eval_linearSubst, linearSubst_polynomial,
    eval_mul, eval_C, (C.u.isUnit.pow 6).mul_right_eq_zero]
open Matrix in
theorem evalZero_variableChangeEquiv {n : ℕ} {x : W.toProjective.CoordinateRing}
    (hx : x ∈ W.toProjective.grading n) :
    (C • W).toProjective.evalZero (variableChangeEquiv W C x) =
      ((C.u : R) ^ 3) ^ n * W.toProjective.evalZero x := by
  obtain ⟨p, hp, rfl⟩ := W.toProjective.mem_grading_iff.mp hx
  have h : C.toMatrix *ᵥ ![0, 1, 0] = ((C.u : R) ^ 3 • (1 : Matrix (Fin 3) (Fin 3) R)) *ᵥ
      ![0, 1, 0] := by
    ext i
    fin_cases i <;> simp [VariableChange.toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [variableChangeEquiv_mk, evalZero_mk, evalZero_mk, eval_linearSubst, h, ← eval_linearSubst,
    hp.linearSubst_smul, linearSubst_one, AlgHom.id_apply, smul_eq_C_mul, eval_mul, eval_C]
section Field
variable {F : Type*} [Field F]
open Matrix
private theorem nonsingular_toMatrix_mulVec {W : WeierstrassCurve F} {C : VariableChange F}
    {P : Fin 3 → F} (hP : (C • W).toProjective.Nonsingular P) :
    W.toProjective.Nonsingular (C.toMatrix *ᵥ P) := by
  by_cases hPz : P 2 = 0
  ·
    have hPx : P 0 = 0 := X_eq_zero_of_Z_eq_zero hP.1 hPz
    have h : C.toMatrix *ᵥ P = ((C.u : F) ^ 3 * P 1) • ![0, 1, 0] := by
      ext k
      fin_cases k <;> simp [VariableChange.toMatrix_def, mulVec, dotProduct, Fin.sum_univ_three,
        hPx, hPz]
    rw [h, nonsingular_smul _ ((C.u.isUnit.pow 3).mul (isUnit_Y_of_Z_eq_zero hP hPz))]
    exact nonsingular_zero
  ·
    rw [nonsingular_of_Z_ne_zero hPz] at hP
    rw [nonsingular_of_Z_ne_zero (by rwa [VariableChange.toMatrix_mulVec_two]),
      VariableChange.toMatrix_mulVec_two, VariableChange.toMatrix_mulVec_zero_div C hPz,
      VariableChange.toMatrix_mulVec_one_div C hPz]
    exact (Affine.variableChange_nonsingular W C _ _).mpr hP
theorem nonsingular_variableChange (W : WeierstrassCurve F) (C : VariableChange F)
    (P : Fin 3 → F) :
    (C • W).toProjective.Nonsingular P ↔ W.toProjective.Nonsingular (C.toMatrix *ᵥ P) := by
  refine ⟨nonsingular_toMatrix_mulVec, fun h ↦ ?_⟩
  have h' := nonsingular_toMatrix_mulVec (W := C • W) (C := C⁻¹) (by rwa [inv_smul_smul])
  rwa [mulVec_mulVec, VariableChange.toMatrix_inv_mul_toMatrix, one_mulVec] at h'
end Field
end Projective
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.VariableChange
section
section
open Polynomial
namespace WeierstrassCurve.Affine.CoordinateRing
variable {R : Type*} [CommRing R]
private theorem coeff_eq_zero_of_relation (W : Affine R) {c₀ c₁ c₂ c₃ d₀ d₁ : R}
    (h : algebraMap R W.CoordinateRing c₀ + algebraMap R _ c₁ * AdjoinRoot.of W.polynomial X
      + algebraMap R _ c₂ * AdjoinRoot.of W.polynomial X ^ 2
      + algebraMap R _ c₃ * AdjoinRoot.of W.polynomial X ^ 3
      + algebraMap R _ d₀ * AdjoinRoot.root W.polynomial
      + algebraMap R _ d₁ * (AdjoinRoot.of W.polynomial X * AdjoinRoot.root W.polynomial) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ d₀ = 0 ∧ d₁ = 0 := by
  have hli := (CoordinateRing.basisMonomials W).linearIndependent.comp
    ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1)] (by decide)
  have key := Fintype.linearIndependent_iff.mp hli ![c₀, c₁, c₂, c₃, d₀, d₁]
    (by simpa only [Fin.sum_univ_six, Function.comp_apply, Matrix.cons_val, basisMonomials_apply,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, one_mul, Algebra.smul_def] using h)
  exact ⟨key 0, key 1, key 2, key 3, key 4, key 5⟩
variable {W W' V : WeierstrassCurve R}
@[simp]
theorem equation_X_root_iff :
    (V⁄W.toAffine.CoordinateRing).toAffine.Equation (AdjoinRoot.of W.toAffine.polynomial X)
      (AdjoinRoot.root W.toAffine.polynomial) ↔ V = W := by
  have hW := equation_X_root W
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [h]⟩
  rw [equation_iff'] at h hW
  simp only [baseChange_a₁, baseChange_a₂, baseChange_a₃, baseChange_a₄, baseChange_a₆] at h hW
  obtain ⟨h₆, h₄, h₂, -, h₃, h₁⟩ := coeff_eq_zero_of_relation W.toAffine (c₀ := W.a₆ - V.a₆)
    (c₁ := W.a₄ - V.a₄) (c₂ := W.a₂ - V.a₂) (c₃ := 0) (d₀ := V.a₃ - W.a₃) (d₁ := V.a₁ - W.a₁)
    (by linear_combination (norm := (simp only [map_sub, map_zero]; ring1)) h - hW)
  exact WeierstrassCurve.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂).symm (sub_eq_zero.mp h₃)
    (sub_eq_zero.mp h₄).symm (sub_eq_zero.mp h₆).symm
theorem sq_eq_pow_three_of_equation {α β γ δ ε : R}
    (h : (W'⁄W.toAffine.CoordinateRing).toAffine.Equation
      (algebraMap R W.toAffine.CoordinateRing α * AdjoinRoot.of W.toAffine.polynomial X
        + algebraMap R _ β)
      (algebraMap R W.toAffine.CoordinateRing γ * AdjoinRoot.root W.toAffine.polynomial
        + algebraMap R _ δ * AdjoinRoot.of W.toAffine.polynomial X + algebraMap R _ ε)) :
    γ ^ 2 = α ^ 3 := by
  have hW := equation_X_root W
  rw [equation_iff'] at h hW
  simp only [baseChange_a₁, baseChange_a₂, baseChange_a₃, baseChange_a₄, baseChange_a₆] at h hW
  obtain ⟨-, -, -, h₃, -, -⟩ := coeff_eq_zero_of_relation W.toAffine
    (c₀ := ε ^ 2 + W'.a₁ * β * ε + W'.a₃ * ε - (β ^ 3 + W'.a₂ * β ^ 2 + W'.a₄ * β + W'.a₆)
      + γ ^ 2 * W.a₆)
    (c₁ := 2 * δ * ε + W'.a₁ * (α * ε + β * δ) + W'.a₃ * δ
      - (3 * α * β ^ 2 + 2 * W'.a₂ * α * β + W'.a₄ * α) + γ ^ 2 * W.a₄)
    (c₂ := δ ^ 2 + W'.a₁ * α * δ - (3 * α ^ 2 * β + W'.a₂ * α ^ 2) + γ ^ 2 * W.a₂)
    (c₃ := γ ^ 2 - α ^ 3)
    (d₀ := 2 * γ * ε + W'.a₁ * β * γ + W'.a₃ * γ - γ ^ 2 * W.a₃)
    (d₁ := 2 * γ * δ + W'.a₁ * α * γ - γ ^ 2 * W.a₁)
    (by linear_combination (norm := (simp only [map_sub, map_mul, map_pow, map_ofNat, map_add]; ring1)) h - algebraMap R _ γ ^ 2 * hW)
  exact sub_eq_zero.mp h₃
theorem exists_variableChange_of_equation {α β γ δ ε : R} (hα : IsUnit α)
    (h : (W'⁄W.toAffine.CoordinateRing).toAffine.Equation
      (algebraMap R W.toAffine.CoordinateRing α * AdjoinRoot.of W.toAffine.polynomial X
        + algebraMap R _ β)
      (algebraMap R W.toAffine.CoordinateRing γ * AdjoinRoot.root W.toAffine.polynomial
        + algebraMap R _ δ * AdjoinRoot.of W.toAffine.polynomial X + algebraMap R _ ε)) :
    ∃ C : VariableChange R, C • W' = W ∧ (C.u : R) ^ 2 = α ∧ (C.u : R) ^ 3 = γ ∧ C.r = β ∧
      (C.u : R) ^ 2 * C.s = δ ∧ C.t = ε := by
  have hγα := sq_eq_pow_three_of_equation h
  obtain ⟨v, hv⟩ := hα.exists_right_inv
  obtain ⟨u, rfl, rfl⟩ : ∃ u : Rˣ, (u : R) ^ 2 = α ∧ (u : R) ^ 3 = γ := by
    refine ⟨Units.mkOfMulEqOne (γ * v) (γ * v ^ 2) ?_, ?_, ?_⟩
    · linear_combination v ^ 3 * hγα + (α ^ 2 * v ^ 2 + α * v + 1) * hv
    · rw [Units.val_mkOfMulEqOne]
      linear_combination v ^ 2 * hγα + α * (α * v + 1) * hv
    · rw [Units.val_mkOfMulEqOne]
      linear_combination γ * v ^ 3 * hγα + γ * (α ^ 2 * v ^ 2 + α * v + 1) * hv
  obtain ⟨s, rfl⟩ : (u : R) ^ 2 ∣ δ := (u.isUnit.pow 2).dvd
  simp only [map_mul, map_pow] at h
  exact ⟨⟨u, β, s, ε⟩,
    equation_X_root_iff.mp ((baseChange_variableChange_equation W' ⟨u, β, s, ε⟩ _ _).mp h),
    rfl, rfl, rfl, rfl, rfl⟩
section VariableChangeEquiv
variable {W'' : WeierstrassCurve R} (C C' : VariableChange R)
private theorem equation_variableChange (h : C • W' = W) :
    (W'⁄W.toAffine.CoordinateRing).toAffine.Equation
      (algebraMap R W.toAffine.CoordinateRing C.u ^ 2 * AdjoinRoot.of W.toAffine.polynomial X
        + algebraMap R _ C.r)
      (algebraMap R W.toAffine.CoordinateRing C.u ^ 3 * AdjoinRoot.root W.toAffine.polynomial
        + algebraMap R _ C.u ^ 2 * algebraMap R _ C.s * AdjoinRoot.of W.toAffine.polynomial X
        + algebraMap R _ C.t) :=
  (baseChange_variableChange_equation W' C _ _).mpr (by rw [h]; exact equation_X_root W)
private noncomputable def variableChangeAlgHom (h : C • W' = W) :
    W'.toAffine.CoordinateRing →ₐ[R] W.toAffine.CoordinateRing :=
  evalAlgHom (equation_variableChange C h)
private theorem variableChangeAlgHom_comp (h : C • W' = W) (h' : C' • W'' = W') :
    (variableChangeAlgHom C h).comp (variableChangeAlgHom C' h') =
      variableChangeAlgHom (C * C') (by rw [mul_smul, h', h]) := by
  refine algHom_ext ?_ ?_ <;>
  · simp only [variableChangeAlgHom, AlgHom.comp_apply, evalAlgHom_of_X, evalAlgHom_root, map_add,
      map_mul, map_pow, AlgHom.commutes, VariableChange.mul_def, Units.val_mul]
    ring
private theorem variableChangeAlgHom_eq_id (h : C • W = W) (hC : C = 1) :
    variableChangeAlgHom C h = AlgHom.id R W.toAffine.CoordinateRing := by
  subst hC
  refine algHom_ext ?_ ?_ <;>
  · simp [variableChangeAlgHom, VariableChange.one_def]
noncomputable def variableChangeEquiv (h : C • W' = W) :
    W'.toAffine.CoordinateRing ≃ₐ[R] W.toAffine.CoordinateRing :=
  AlgEquiv.ofAlgHom (variableChangeAlgHom C h)
    (variableChangeAlgHom C⁻¹ (by rw [← h, inv_smul_smul]))
    (by rw [variableChangeAlgHom_comp]; exact variableChangeAlgHom_eq_id _ _ (mul_inv_cancel C))
    (by rw [variableChangeAlgHom_comp]; exact variableChangeAlgHom_eq_id _ _ (inv_mul_cancel C))
@[simp]
theorem variableChangeEquiv_of_X (h : C • W' = W) :
    variableChangeEquiv C h (AdjoinRoot.of W'.toAffine.polynomial X) =
      algebraMap R W.toAffine.CoordinateRing C.u ^ 2 * AdjoinRoot.of W.toAffine.polynomial X
        + algebraMap R _ C.r :=
  evalAlgHom_of_X (equation_variableChange C h)
@[simp]
theorem variableChangeEquiv_root (h : C • W' = W) :
    variableChangeEquiv C h (AdjoinRoot.root W'.toAffine.polynomial) =
      algebraMap R W.toAffine.CoordinateRing C.u ^ 3 * AdjoinRoot.root W.toAffine.polynomial
        + algebraMap R _ C.u ^ 2 * algebraMap R _ C.s * AdjoinRoot.of W.toAffine.polynomial X
        + algebraMap R _ C.t :=
  evalAlgHom_root (equation_variableChange C h)
theorem variableChangeEquiv_symm (h : C • W' = W) (h' : C⁻¹ • W = W') :
    (variableChangeEquiv C h).symm = variableChangeEquiv C⁻¹ h' := by
  ext
  rfl
@[simp]
theorem variableChangeEquiv_symm_of_X (h : C • W' = W) :
    (variableChangeEquiv C h).symm (AdjoinRoot.of W.toAffine.polynomial X) =
      algebraMap R W'.toAffine.CoordinateRing C⁻¹.u ^ 2 * AdjoinRoot.of W'.toAffine.polynomial X
        + algebraMap R _ C⁻¹.r := by
  rw [variableChangeEquiv_symm C h (by rw [← h, inv_smul_smul]), variableChangeEquiv_of_X]
@[simp]
theorem variableChangeEquiv_symm_root (h : C • W' = W) :
    (variableChangeEquiv C h).symm (AdjoinRoot.root W.toAffine.polynomial) =
      algebraMap R W'.toAffine.CoordinateRing C⁻¹.u ^ 3 * AdjoinRoot.root W'.toAffine.polynomial
        + algebraMap R _ C⁻¹.u ^ 2 * algebraMap R _ C⁻¹.s * AdjoinRoot.of W'.toAffine.polynomial X
        + algebraMap R _ C⁻¹.t := by
  rw [variableChangeEquiv_symm C h (by rw [← h, inv_smul_smul]), variableChangeEquiv_root]
@[simp]
theorem variableChangeEquiv_trans (h : C • W' = W) (h' : C' • W'' = W') :
    (variableChangeEquiv C' h').trans (variableChangeEquiv C h) =
      variableChangeEquiv (C * C') (by rw [mul_smul, h', h]) :=
  AlgEquiv.coe_toAlgHom_injective (variableChangeAlgHom_comp C C' h h')
@[simp]
theorem variableChangeEquiv_one (h : (1 : VariableChange R) • W = W) :
    variableChangeEquiv 1 h = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (variableChangeAlgHom_eq_id 1 h rfl)
theorem variableChangeEquiv_inj (h : C • W' = W) (h' : C' • W' = W) :
    variableChangeEquiv C h = variableChangeEquiv C' h' ↔ C = C' := by
  refine ⟨fun he ↦ ?_, fun hC ↦ by subst hC; rfl⟩
  have hX := congr($he (AdjoinRoot.of W'.toAffine.polynomial X))
  have hY := congr($he (AdjoinRoot.root W'.toAffine.polynomial))
  rw [variableChangeEquiv_of_X, variableChangeEquiv_of_X] at hX
  rw [variableChangeEquiv_root, variableChangeEquiv_root] at hY
  have hli := linearIndependent_X_root_one (W := W.toAffine)
  refine VariableChange.toMatrix_injective (Matrix.ext fun i ↦ hli.eq_coords_of_eq ?_)
  fin_cases i <;> simp [VariableChange.toMatrix_def, Fin.sum_univ_three, Algebra.smul_def]
  · linear_combination hX
  · linear_combination hY
end VariableChangeEquiv
end WeierstrassCurve.Affine.CoordinateRing
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Aut
section
section
namespace WeierstrassCurve
section Field
variable {K : Type*} [Field K] (E : WeierstrassCurve K)
private lemma r_eq_zero_of_u_eq_one (hc6 : E.c₆ ≠ 0) {C : VariableChange K} (hu : C.u = 1)
    (hCE : C • E = E) : C.r = 0 := by
  rw [c₆] at hc6
  have eb4 := congrArg b₄ hCE
  have eb6 := congrArg b₆ hCE
  have eb8 := congrArg b₈ hCE
  simp only [variableChange_b₄, hu, inv_one, Units.val_one, one_pow, one_mul,
    variableChange_b₆, variableChange_b₈] at eb4 eb6 eb8
  grobner
private lemma eq_one_or_eq_negVariableChange_of_u_eq_one (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0)
    {C : VariableChange K} (hu : C.u = 1) (hCE : C • E = E) :
    C = 1 ∨ C = E.negVariableChange := by
  have hr : C.r = 0 := E.r_eq_zero_of_u_eq_one hc6 hu hCE
  obtain ⟨e1, e2, e3, e4, -⟩ := WeierstrassCurve.ext_iff.mp hCE
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, hu,
    inv_one, Units.val_one, one_pow, one_mul] at e1 e2 e3 e4
  rcases eq_or_ne (2 : K) 0 with h2 | h2
  ·
    have ha1 : E.a₁ ≠ 0 := by rw [c₄, b₂, b₄] at hc4; grobner
    have hq2 : C.s * (E.a₁ + C.s) = 0 := by linear_combination -e2 + 3 * hr
    have hq4 : C.s * E.a₃ + C.t * E.a₁ = 0 := by
      linear_combination -e4 + (2 * E.a₂ - C.s * E.a₁ + 3 * C.r) * hr - C.s * C.t * h2
    rcases (mul_eq_zero.mp hq2).imp id eq_neg_of_add_eq_zero_right with hs | hs
    · have ht : C.t = 0 := by grobner
      exact .inl (VariableChange.ext hu hr hs ht)
    · have ht : C.t = -E.a₃ := by grobner
      have hu1neg : (1 : Kˣ) = -1 := by ext; push_cast; linear_combination h2
      exact .inr (VariableChange.ext (by simpa using hu.trans hu1neg) (by simpa using hr)
        (by simpa using hs) (by simpa using ht))
  ·
    have hs : C.s = 0 := by grobner
    have ht : C.t = 0 := by grobner
    exact .inl (VariableChange.ext hu hr hs ht)
private lemma u_eq_one_or_eq_neg_one (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0) {C : VariableChange K}
    (hCE : C • E = E) : C.u = 1 ∨ C.u = -1 := by
  have hu4 : (C.u : K) ^ 4 = 1 := by
    have h := congrArg c₄ hCE
    rwa [variableChange_c₄, Units.val_inv_eq_inv_val, mul_eq_right₀ hc4, inv_pow, inv_eq_one] at h
  have hu6 : (C.u : K) ^ 6 = 1 := by
    have h := congrArg c₆ hCE
    rwa [variableChange_c₆, Units.val_inv_eq_inv_val, mul_eq_right₀ hc6, inv_pow, inv_eq_one] at h
  have hu2 : (C.u : K) * (C.u : K) = 1 := by linear_combination hu6 - (C.u : K) ^ 2 * hu4
  exact (mul_self_eq_one_iff.mp hu2).imp Units.val_eq_one.mp Units.val_eq_neg_one.mp
private theorem eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq_field
    (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0) {C : VariableChange K} (hC : C • E = E) :
    C = 1 ∨ C = E.negVariableChange := by
  rcases E.u_eq_one_or_eq_neg_one hc4 hc6 hC with hu | hu
  · exact E.eq_one_or_eq_negVariableChange_of_u_eq_one hc4 hc6 hu hC
  ·
    have hDu : (E.negVariableChange * C).u = 1 := by
      simp [VariableChange.mul_def, hu]
    have hDE : (E.negVariableChange * C) • E = E := by
      rw [mul_smul, hC, negVariableChange_smul_self]
    have hCeq : C = E.negVariableChange * (E.negVariableChange * C) := by
      rw [← mul_assoc, negVariableChange_mul_self, one_mul]
    rcases E.eq_one_or_eq_negVariableChange_of_u_eq_one hc4 hc6 hDu hDE with h | h
    · right; rw [hCeq, h, mul_one]
    · left; rw [hCeq, h, negVariableChange_mul_self]
end Field
section Domain
variable {A : Type*} [CommRing A] [IsDomain A] (E : WeierstrassCurve A)
theorem eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq
    (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0) {C : VariableChange A} (hC : C • E = E) :
    C = 1 ∨ C = E.negVariableChange := by
  set φ := algebraMap A (FractionRing A)
  have hinj : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hC' : (C.map φ) • (E.map φ) = E.map φ := by
    rw [map_variableChange, hC]
  have h4 : (E.map φ).c₄ ≠ 0 := by rw [map_c₄]; exact fun h ↦ hc4 (hinj (by simpa using h))
  have h6 : (E.map φ).c₆ ≠ 0 := by rw [map_c₆]; exact fun h ↦ hc6 (hinj (by simpa using h))
  rcases (E.map φ).eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq_field
    h4 h6 hC' with h | h
  ·
    have hone : (1 : VariableChange A).map φ = 1 := map_one (VariableChange.mapHom φ)
    exact .inl (VariableChange.map_injective hinj (by simpa only [hone] using h))
  · refine .inr (VariableChange.map_injective hinj ?_)
    rwa [negVariableChange_map] at h
theorem eq_one_or_eq_negVariableChange_of_smul_eq [E.IsElliptic] (hj₀ : E.j ≠ 0)
    (hj₁₇₂₈ : E.j ≠ 1728) {C : VariableChange A} (hC : C • E = E) :
    C = 1 ∨ C = E.negVariableChange :=
  E.eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq
    (E.j_eq_zero_iff.not.mp hj₀) (E.j_eq_1728_iff.not.mp hj₁₇₂₈) hC
omit [IsDomain A] in
variable {B : Type*} [CommRing B] [IsDomain B] in
theorem eq_one_or_eq_negVariableChange_map [E.IsElliptic] {f : A →+* B}
    (hf : Function.Injective f) (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728)
    {D : VariableChange B} (hD : D • E.map f = E.map f) :
    D = 1 ∨ D = (E.map f).negVariableChange := by
  have hj : (E.map f).j = f E.j := E.map_j f
  refine (E.map f).eq_one_or_eq_negVariableChange_of_smul_eq ?_ ?_ hD
  · rw [hj]; exact fun h ↦ hj₀ (hf (by rw [h, map_zero]))
  · rw [hj]; exact fun h ↦ hj₁₇₂₈ (hf (by rw [h, map_ofNat]))
section AutGroup
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
open MulAction in
abbrev autGroup : Subgroup (VariableChange R) := stabilizer (VariableChange R) W
end AutGroup
open Polynomial in
private theorem finite_setOf_r (b₂ b₄ b₆ c d : A) :
    {r : A | 3 * r ^ 4 + b₂ * r ^ 3 + 3 * b₄ * r ^ 2 + 3 * b₆ * r + c = 0 ∧
      4 * r ^ 3 + b₂ * r ^ 2 + 2 * b₄ * r + d = 0}.Finite := by
  by_cases h3 : (3 : A) = 0
  · have h4 : (4 : A) ≠ 0 := fun h4 ↦ one_ne_zero (α := A) (by linear_combination h4 - h3)
    have hp : (C 4 * X ^ 3 + C b₂ * X ^ 2 + C (2 * b₄) * X ^ 1 + C d : A[X]) ≠ 0 := fun h ↦
      h4 (by simpa [coeff_C_mul_X_pow, coeff_C, -map_mul] using
        congrArg (fun p : A[X] ↦ p.coeff 3) h)
    exact (finite_setOfPred_isRoot hp).subset fun r hr ↦ by simpa using hr.2
  · have hp : (C 3 * X ^ 4 + C b₂ * X ^ 3 + C (3 * b₄) * X ^ 2 + C (3 * b₆) * X ^ 1 + C c :
        A[X]) ≠ 0 := fun h ↦
      h3 (by simpa [coeff_C_mul_X_pow, coeff_C, -map_mul] using
        congrArg (fun p : A[X] ↦ p.coeff 4) h)
    exact (finite_setOfPred_isRoot hp).subset fun r hr ↦ by simpa using hr.1
instance finite_autGroup [E.IsElliptic] : Finite E.autGroup := by
  set V : Set A := {v | v ^ 12 = 1}
  set R : Set A := ⋃ v ∈ V, {r | 3 * r ^ 4 + E.b₂ * r ^ 3 + 3 * E.b₄ * r ^ 2 + 3 * E.b₆ * r +
    (E.b₈ - v ^ 4 * E.b₈) = 0 ∧ 4 * r ^ 3 + E.b₂ * r ^ 2 + 2 * E.b₄ * r + (E.b₆ - v ^ 6 * E.b₆) = 0}
  set S : Set A := ⋃ v ∈ V, ⋃ r ∈ R, {s | s ^ 2 + E.a₁ * s + (v ^ 10 * E.a₂ - E.a₂ - 3 * r) = 0}
  set T : Set A := ⋃ v ∈ V, ⋃ r ∈ R, {t | t ^ 2 + (E.a₃ + r * E.a₁) * t +
    (v ^ 6 * E.a₆ - E.a₆ - r * E.a₄ - r ^ 2 * E.a₂ - r ^ 3) = 0}
  have quad (a b : A) : {x : A | x ^ 2 + a * x + b = 0}.Finite := by
    have hp : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b :
        Polynomial A) ≠ 0 := fun h ↦ by simpa using congrArg (fun p : Polynomial A ↦ p.coeff 2) h
    exact (Polynomial.finite_setOfPred_isRoot hp).subset fun x hx ↦ by simpa using hx
  have hV : V.Finite := (Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 12) (1 : A))).subset
      fun v (hv : v ^ 12 = 1) ↦ by simpa [sub_eq_zero] using hv
  have hR : R.Finite := hV.biUnion fun v _ ↦ finite_setOf_r _ _ _ _ _
  have hS : S.Finite := hV.biUnion fun v _ ↦ hR.biUnion fun r _ ↦ quad _ _
  have hT : T.Finite := hV.biUnion fun v _ ↦ hR.biUnion fun r _ ↦ quad _ _
  let f : E.autGroup → A × A × A × A := fun C ↦ ((C.1.u⁻¹ : Aˣ), C.1.r, C.1.s, C.1.t)
  have hf : Function.Injective f := fun C D h ↦ by
    simp only [f, Prod.mk.injEq] at h
    exact Subtype.ext (VariableChange.ext (inv_injective (Units.ext h.1)) h.2.1 h.2.2.1 h.2.2.2)
  suffices hrange : Set.range f ⊆ V ×ˢ R ×ˢ S ×ˢ T by
    have := ((hV.prod (hR.prod (hS.prod hT))).subset hrange).to_subtype
    exact Finite.of_injective_finite_range hf
  rintro _ ⟨⟨C, hC⟩, rfl⟩
  rw [MulAction.mem_stabilizer_iff] at hC
  set v : A := ((C.u⁻¹ : Aˣ) : A)
  have hΔ := congrArg WeierstrassCurve.Δ hC
  have h₂ := congrArg WeierstrassCurve.a₂ hC
  have h₆ := congrArg WeierstrassCurve.a₆ hC
  have hb₆ := congrArg WeierstrassCurve.b₆ hC
  have hb₈ := congrArg WeierstrassCurve.b₈ hC
  simp only [variableChange_Δ, variableChange_a₂, variableChange_a₆, variableChange_b₆,
    variableChange_b₈] at hΔ h₂ h₆ hb₆ hb₈
  have hv : v ^ 12 = 1 :=
    (mul_left_eq_self₀.mp hΔ).resolve_right E.isUnit_Δ.ne_zero
  have hr : C.r ∈ R := Set.mem_biUnion hv
    ⟨by linear_combination v ^ 4 * hb₈ - (E.b₈ + 3 * C.r * E.b₆ + 3 * C.r ^ 2 * E.b₄ +
        C.r ^ 3 * E.b₂ + 3 * C.r ^ 4) * hv,
      by linear_combination v ^ 6 * hb₆ - (E.b₆ + 2 * C.r * E.b₄ + C.r ^ 2 * E.b₂ +
        4 * C.r ^ 3) * hv⟩
  have hs : C.s ^ 2 + E.a₁ * C.s + (v ^ 10 * E.a₂ - E.a₂ - 3 * C.r) = 0 := by
    linear_combination (-v ^ 10) * h₂ + (E.a₂ - C.s * E.a₁ + 3 * C.r - C.s ^ 2) * hv
  have ht : C.t ^ 2 + (E.a₃ + C.r * E.a₁) * C.t +
      (v ^ 6 * E.a₆ - E.a₆ - C.r * E.a₄ - C.r ^ 2 * E.a₂ - C.r ^ 3) = 0 := by
    linear_combination (-v ^ 6) * h₆ + (E.a₆ + C.r * E.a₄ + C.r ^ 2 * E.a₂ + C.r ^ 3 - C.t * E.a₃ -
      C.t ^ 2 - C.r * C.t * E.a₁) * hv
  exact ⟨hv, hr, Set.mem_biUnion hv (Set.mem_biUnion hr hs),
    Set.mem_biUnion hv (Set.mem_biUnion hr ht)⟩
noncomputable def autGroupMulEquiv [E.IsElliptic] (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728) :
    E.autGroup ≃* Multiplicative (ZMod 2) :=
  let g : E.autGroup := ⟨E.negVariableChange, E.negVariableChange_smul_self⟩
  have hg : g ≠ 1 := fun h ↦ E.negVariableChange_ne_one (congrArg Subtype.val h)
  have key : ∀ C : E.autGroup, C = 1 ∨ C = g := fun C ↦
    (E.eq_one_or_eq_negVariableChange_of_smul_eq hj₀ hj₁₇₂₈ C.2).imp Subtype.ext Subtype.ext
  (zmodMulEquivOfGenerator (g := g) (fun x ↦ by rcases key x with h | h <;> subst h <;> simp)
    ((Nat.card_eq_two_iff' 1).mpr ⟨g, hg, fun y hy ↦ (key y).resolve_left hy⟩)).symm
variable [E.IsElliptic] (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728)
@[simp] lemma autGroupMulEquiv_symm_apply_ofAdd_one :
    (E.autGroupMulEquiv hj₀ hj₁₇₂₈).symm (Multiplicative.ofAdd 1)
      = ⟨E.negVariableChange, E.negVariableChange_smul_self⟩ := by
  simp only [autGroupMulEquiv, MulEquiv.symm_symm, zmodMulEquivOfGenerator_apply_ofAdd_one]
@[simp] lemma autGroupMulEquiv_apply_negVariableChange :
    E.autGroupMulEquiv hj₀ hj₁₇₂₈ ⟨E.negVariableChange, E.negVariableChange_smul_self⟩
      = Multiplicative.ofAdd 1 := by
  rw [← autGroupMulEquiv_symm_apply_ofAdd_one E hj₀ hj₁₇₂₈, MulEquiv.apply_symm_apply]
end Domain
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.PoleOrder
section
section
open Polynomial
open scoped Polynomial.Bivariate
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
private theorem smul_one_eq_of_natDegree_le_one {p : F[X]} (hp : p.natDegree ≤ 1) :
    p • (1 : W.CoordinateRing) = algebraMap F W.CoordinateRing (p.coeff 1) *
      AdjoinRoot.of W.polynomial Polynomial.X + algebraMap F W.CoordinateRing (p.coeff 0) := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hp]
  rw [Algebra.smul_def, mul_one, map_add, map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AdjoinRoot.algebraMap_eq]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation W.FunctionField Γ) [v.IsTrivialOn F]
  (hx : 1 < v (algebraMap F[X] W.FunctionField Polynomial.X))
include hx
private theorem val_smul_one_add_smul_mk_Y (p q : F[X]) :
    v (algebraMap W.CoordinateRing W.FunctionField (p • 1 + q • CoordinateRing.mk W Y)) =
      max (v (algebraMap F[X] W.FunctionField p))
        (v (algebraMap F[X] W.FunctionField q) *
          v (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))) := by
  have h := val_add_mul_mk_Y v hx (algebraMap F[X] (RatFunc F) p) (algebraMap F[X] (RatFunc F) q)
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, map_mul] at h
  rw [← h, map_add, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul,
    ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField]
theorem val_mk_Y_lt_val_X_sq :
    v (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))
      < v (algebraMap F[X] W.FunctionField Polynomial.X) ^ 2 := by
  refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
  rw [val_mk_Y_sq v hx, ← pow_mul]
  exact pow_lt_pow_right₀ hx (by norm_num)
private theorem natDegree_le_one_of_val_lt {p : F[X]} (hp : p ≠ 0)
    (h : v (algebraMap F[X] W.FunctionField p)
      < v (algebraMap F[X] W.FunctionField Polynomial.X) ^ 2) : p.natDegree ≤ 1 := by
  rw [val_algebraMap_eq_pow_natDegree v hx hp, pow_lt_pow_iff_right₀ hx] at h
  omega
private theorem val_mk_Y_le_mul {q : F[X]} (hq : q ≠ 0) :
    v (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))
      ≤ v (algebraMap F[X] W.FunctionField q) *
        v (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) := by
  rw [val_algebraMap_eq_pow_natDegree v hx hq]
  exact le_mul_of_one_le_left zero_le (one_le_pow₀ hx.le)
theorem val_X_le_of_one_lt {z : W.CoordinateRing}
    (hz : 1 < v (algebraMap W.CoordinateRing W.FunctionField z)) :
    v (algebraMap F[X] W.FunctionField Polynomial.X)
      ≤ v (algebraMap W.CoordinateRing W.FunctionField z) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  rw [val_smul_one_add_smul_mk_Y v hx] at hz ⊢
  rcases eq_or_ne q 0 with rfl | hq
  · rcases eq_or_ne p 0 with rfl | hp
    · simp at hz
    simp only [map_zero, zero_mul, zero_le, max_eq_left] at hz ⊢
    rw [val_algebraMap_eq_pow_natDegree v hx hp] at hz ⊢
    refine le_self_pow₀ hx.le fun h => ?_
    rw [h, pow_zero] at hz
    exact hz.false
  · exact (val_X_lt_val_mk_Y v hx).le.trans ((val_mk_Y_le_mul v hx hq).trans (le_max_right _ _))
theorem exists_eq_of_val_lt_val_mk_Y {z : W.CoordinateRing}
    (hz : v (algebraMap W.CoordinateRing W.FunctionField z)
      < v (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))) :
    ∃ α β : F, z = algebraMap F W.CoordinateRing α * AdjoinRoot.of W.polynomial Polynomial.X
      + algebraMap F W.CoordinateRing β := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  rw [val_smul_one_add_smul_mk_Y v hx] at hz
  obtain rfl : q = 0 := by
    by_contra hq
    exact (lt_of_le_of_lt ((val_mk_Y_le_mul v hx hq).trans (le_max_right _ _)) hz).false
  rw [zero_smul, add_zero]
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, 0, by simp⟩
  have hp' := natDegree_le_one_of_val_lt v hx hp
    (((le_max_left _ _).trans_lt hz).trans (val_mk_Y_lt_val_X_sq v hx))
  exact ⟨_, _, smul_one_eq_of_natDegree_le_one hp'⟩
theorem exists_eq_of_val_le_val_mk_Y {z : W.CoordinateRing}
    (hz : v (algebraMap W.CoordinateRing W.FunctionField z)
      ≤ v (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))) :
    ∃ α β γ : F, z = algebraMap F W.CoordinateRing γ * AdjoinRoot.root W.polynomial
      + algebraMap F W.CoordinateRing α * AdjoinRoot.of W.polynomial Polynomial.X
      + algebraMap F W.CoordinateRing β := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  rw [val_smul_one_add_smul_mk_Y v hx] at hz
  have hq : q.natDegree = 0 := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    have h := (le_max_right _ _).trans hz
    rw [val_algebraMap_eq_pow_natDegree v hx hq] at h
    have h1 : v (algebraMap F[X] W.FunctionField Polynomial.X) ^ q.natDegree ≤ 1 :=
      (mul_le_iff_le_one_left (zero_lt_one.trans (hx.trans (val_X_lt_val_mk_Y v hx)))).mp h
    by_contra h0
    exact (one_lt_pow₀ hx h0).not_ge h1
  have hp : p.natDegree ≤ 1 := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    exact natDegree_le_one_of_val_lt v hx hp
      (((le_max_left _ _).trans hz).trans_lt (val_mk_Y_lt_val_X_sq v hx))
  obtain ⟨c, rfl⟩ : ∃ c, q = C c := ⟨_, eq_C_of_natDegree_eq_zero hq⟩
  refine ⟨p.coeff 1, p.coeff 0, c, ?_⟩
  rw [smul_one_eq_of_natDegree_le_one hp, Algebra.smul_def, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, CoordinateRing.mk, AdjoinRoot.mk_X]
  ring
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
section
section
namespace TauCeti.Isogeny.Hom
variable {F : Type*} [Field F] {W₁ : WeierstrassCurve.Affine F}
@[simp]
theorem isUnit_iff_degree_eq_one {f : Hom W₁ W₁} : IsUnit f ↔ f.degree = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : (u : Hom W₁ W₁).degree * (↑u⁻¹ : Hom W₁ W₁).degree = 1 := by
      rw [← degree_comp, ← mul_def, u.mul_inv, one_def, degree_id]
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro hd
    obtain ⟨φ, rfl⟩ := f.eq_zero_or_exists_ofIsogeny.resolve_left fun h => by simp [h] at hd
    rw [degree_ofIsogeny] at hd
    obtain ⟨χ, h1, h2⟩ := Isogeny.exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one φ hd
    exact ⟨⟨ofIsogeny φ, ofIsogeny χ,
      by rw [mul_def, ofIsogeny_comp_ofIsogeny, h2, one_def, id_def],
      by rw [mul_def, ofIsogeny_comp_ofIsogeny, h1, one_def, id_def]⟩, rfl⟩
@[simp]
theorem degree_coe_units (u : (Hom W₁ W₁)ˣ) : (u : Hom W₁ W₁).degree = 1 :=
  isUnit_iff_degree_eq_one.mp u.isUnit
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
section
open Polynomial
section
open WeierstrassCurve WeierstrassCurve.Affine.CoordinateRing
namespace TauCeti
variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F} (C C' : VariableChange F)
namespace Isogeny
noncomputable def variableChangePullback (h : C • W₁ = W₂) : CoordinatePullback W₁ W₂ :=
  (IsScalarTower.toAlgHom F W₁.CoordinateRing W₁.FunctionField).comp
    ((variableChangeEquiv C h).symm : W₂.CoordinateRing →ₐ[F] W₁.CoordinateRing)
@[simp]
theorem variableChangePullback_apply (h : C • W₁ = W₂) (z : W₂.CoordinateRing) :
    variableChangePullback C h z =
      algebraMap W₁.CoordinateRing W₁.FunctionField ((variableChangeEquiv C h).symm z) :=
  (rfl)
theorem mapsInfinity_variableChangePullback (h : C • W₁ = W₂) :
    (variableChangePullback C h).MapsInfinity :=
  CoordinatePullback.mapsInfinity_of_pow _ Nat.one_pos fun z =>
    ⟨variableChangeEquiv C h z, by simp⟩
noncomputable def variableChangeIsogeny (h : C • W₁ = W₂) : Isogeny W₁ W₂ where
  pullback := variableChangePullback C h
  mapsInfinity := mapsInfinity_variableChangePullback C h
@[simp]
theorem variableChangeIsogeny_pullback (h : C • W₁ = W₂) :
    (variableChangeIsogeny C h).pullback = variableChangePullback C h :=
  (rfl)
open WeierstrassCurve.Affine in
@[simp]
theorem tautologicalPoint_variableChangePullback [W₁.IsElliptic] :
    (variableChangePullback C (rfl : C • W₁ = C • W₁)).tautologicalPoint =
      (W₁.pointEquivVariableChange W₁.FunctionField C).symm (genericPoint W₁) := by
  have hinv : (C.baseChange W₁.FunctionField)⁻¹ = C⁻¹.baseChange W₁.FunctionField :=
    (map_inv (VariableChange.mapHom (algebraMap F W₁.FunctionField)) C).symm
  rw [← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _), genericPoint_eq_some,
    pointEquivVariableChange_symm_some]
  simp only [Point.some.injEq, CoordinatePullback.xCoord_tautologicalPoint,
    CoordinatePullback.yCoord_tautologicalPoint, variableChangePullback_apply,
    variableChangeEquiv_symm_of_X, variableChangeEquiv_symm_root]
  rw [hinv]
  simp only [VariableChange.baseChange, VariableChange.map_u, VariableChange.map_r,
    VariableChange.map_s, VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass, map_add,
    map_mul, map_pow, ← IsScalarTower.algebraMap_apply, genericX_def, genericY_def,
    CoordinateRing.mk, AdjoinRoot.mk_C, AdjoinRoot.mk_X, and_self]
@[simp]
theorem variableChangeIsogeny_comp (h : C • W₁ = W₂) (h' : C' • W₂ = W₃) :
    (variableChangeIsogeny C' h').comp (variableChangeIsogeny C h) =
      variableChangeIsogeny (C' * C) (by rw [mul_smul, h, h']) := by
  refine Isogeny.ext (AlgHom.ext fun z => ?_)
  rw [comp_pullback, AlgHom.comp_apply, variableChangeIsogeny_pullback,
    variableChangePullback_apply, fieldPullback_algebraMap, variableChangeIsogeny_pullback,
    variableChangePullback_apply, variableChangeIsogeny_pullback, variableChangePullback_apply,
    ← variableChangeEquiv_trans C' C h' h, AlgEquiv.symm_trans_apply]
@[simp]
theorem variableChangeIsogeny_one (h : (1 : VariableChange F) • W₁ = W₁) :
    variableChangeIsogeny 1 h = id W₁ := by
  refine Isogeny.ext (AlgHom.ext fun z => ?_)
  simp
theorem variableChangeIsogeny_inv_comp (h : C • W₁ = W₂) (h' : C⁻¹ • W₂ = W₁) :
    (variableChangeIsogeny C⁻¹ h').comp (variableChangeIsogeny C h) = id W₁ := by
  rw [variableChangeIsogeny_comp C C⁻¹ h h']
  convert variableChangeIsogeny_one (one_smul _ W₁) using 2
  exact inv_mul_cancel C
@[simp]
theorem degree_variableChangeIsogeny (h : C • W₁ = W₂) :
    (variableChangeIsogeny C h).degree = 1 :=
  (degree_eq_one_of_comp_eq_id
    (variableChangeIsogeny_inv_comp C h (by rw [← h, inv_smul_smul]))).2
theorem variableChangeIsogeny_inj (h : C • W₁ = W₂) (h' : C' • W₁ = W₂) :
    variableChangeIsogeny C h = variableChangeIsogeny C' h' ↔ C = C' := by
  refine ⟨fun he => ?_, fun hC => by subst hC; rfl⟩
  rw [← variableChangeEquiv_inj C C' h h', ← AlgEquiv.symm_symm (variableChangeEquiv C h),
    ← AlgEquiv.symm_symm (variableChangeEquiv C' h')]
  refine congrArg AlgEquiv.symm ?_
  apply AlgEquiv.ext
  intro z
  exact IsFractionRing.injective W₁.CoordinateRing W₁.FunctionField
    (by simpa using congrArg (fun φ : Isogeny W₁ W₂ => φ.pullback z) he)
@[simp]
theorem variableChangeIsogeny_negVariableChange (h : W₁.negVariableChange • W₁ = W₁) :
    variableChangeIsogeny W₁.negVariableChange h = negIsogeny W₁ := by
  refine Isogeny.ext (Affine.CoordinateRing.algHom_ext ?_ ?_)
  · simp [variableChangeEquiv_symm_of_X, conj_mk_C]
  · simp [variableChangeEquiv_symm_root, conj_mk_Y, Affine.negPolynomial,
      IsScalarTower.algebraMap_apply F (Polynomial F) W₁.CoordinateRing]
    ring
open WeierstrassCurve.Affine in
theorem pullbackDifferential_variableChangeIsogeny_invariantDifferential (h : C • W₁ = W₂) :
    (variableChangeIsogeny C h).pullbackDifferential (invariantDifferential W₂) =
      (C.u : F) • invariantDifferential W₁ := by
  subst h
  have hx : (variableChangeIsogeny C rfl).fieldPullback (genericX (C • W₁)) =
      algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 2) * genericX W₁ +
        algebraMap F W₁.FunctionField (-C.r * ↑C.u⁻¹ ^ 2) := by
    simp only [genericX_def, fieldPullback_algebraMap, variableChangeIsogeny_pullback,
      variableChangePullback_apply, CoordinateRing.mk, AdjoinRoot.mk_C,
      variableChangeEquiv_symm_of_X]
    simp [VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
  have hy : (variableChangeIsogeny C rfl).fieldPullback (genericY (C • W₁)) =
      algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 3) * genericY W₁ +
        algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 2 * (-C.s * ↑C.u⁻¹)) * genericX W₁ +
        algebraMap F W₁.FunctionField ((C.r * C.s - C.t) * ↑C.u⁻¹ ^ 3) := by
    simp only [genericY_def, genericX_def, fieldPullback_algebraMap,
      variableChangeIsogeny_pullback, variableChangePullback_apply, CoordinateRing.mk,
      AdjoinRoot.mk_X, variableChangeEquiv_symm_root]
    simp [VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
  have hd : (variableChangeIsogeny C rfl).fieldPullback (invariantDifferentialDenom (C • W₁)) =
      algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 3) * invariantDifferentialDenom W₁ := by
    rw [invariantDifferentialDenom_def, invariantDifferentialDenom_def]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, hx, hy, variableChange_a₁,
      variableChange_a₃, map_neg, map_sub, map_pow]
    ring
  have hu : ((↑C.u⁻¹ ^ 3 : F))⁻¹ * ↑C.u⁻¹ ^ 2 = C.u := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val,
      ← Units.val_mul]
    congr 1
    group
  have hdx : (variableChangeIsogeny C rfl).pullbackDifferential
      (KaehlerDifferential.D F _ (genericX (C • W₁))) =
        algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 2) • KaehlerDifferential.D F _ (genericX W₁) := by
    simp only [pullbackDifferential_D, hx, map_add, Derivation.leibniz, Derivation.map_algebraMap,
      smul_zero, add_zero]
  rw [invariantDifferential_def, invariantDifferential_def, pullbackDifferential_smul, hdx,
    map_inv₀, hd, smul_smul, ← algebraMap_smul W₁.FunctionField (C.u : F), smul_smul]
  congr 1
  rw [mul_inv, mul_right_comm, ← map_inv₀, ← map_mul, hu]
section Converse
open WeierstrassCurve.Affine
private theorem pullback_eq_of_comp_eq_id {φ : Isogeny W₁ W₂} {ψ : Isogeny W₂ W₁}
    (hψφ : ψ.comp φ = id W₁) {w : W₁.CoordinateRing} {a : W₂.CoordinateRing}
    (ha : algebraMap W₂.CoordinateRing W₂.FunctionField a = ψ.pullback w) :
    φ.pullback a = algebraMap W₁.CoordinateRing W₁.FunctionField w := by
  rw [← fieldPullback_algebraMap, ha, ← AlgHom.comp_apply, ← comp_pullback, hψφ, id_pullback,
    CoordinatePullback.id_apply]
private theorem one_lt_comap_infinityPlace_X (φ : Isogeny W₁ W₂) :
    1 < (W₁.infinityPlace.comap φ.fieldPullback.toRingHom)
      (algebraMap F[X] W₂.FunctionField Polynomial.X) := by
  rw [IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing, comap_fieldPullback_apply_algebraMap]
  exact one_lt_infinityPlace_pullback_X φ
private theorem algebraMap_X (W : WeierstrassCurve.Affine F) :
    algebraMap F[X] W.FunctionField Polynomial.X =
      algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of W.polynomial Polynomial.X) := by
  rw [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing, AdjoinRoot.algebraMap_eq]
theorem exists_algebraMap_eq_pullback_of_degree_eq_one [IsIntegrallyClosed W₁.CoordinateRing]
    (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1)
    (z : W₂.CoordinateRing) :
    ∃ w : W₁.CoordinateRing, algebraMap W₁.CoordinateRing W₁.FunctionField w = φ.pullback z := by
  obtain ⟨ψ, hψφ, -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one φ hφ
  have hcomp : φ.fieldPullback.toRingHom.comp ψ.pullback.toRingHom =
      algebraMap W₁.CoordinateRing W₁.FunctionField := RingHom.ext fun w => by
    simpa using congrArg (fun χ : Isogeny W₁ W₁ => χ.pullback w) hψφ
  obtain ⟨p, hp, hpz⟩ := (CoordinatePullback.mapsInfinity_iff _).mp ψ.mapsInfinity z
  have hint : IsIntegral W₁.CoordinateRing (φ.pullback z) := by
    refine ⟨p, hp, ?_⟩
    rw [RingHom.algebraMap_toAlgebra] at hpz
    have h := congrArg φ.fieldPullback.toRingHom hpz
    rwa [Polynomial.hom_eval₂, map_zero, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      fieldPullback_algebraMap] at h
  exact IsIntegrallyClosed.isIntegral_iff.mp hint
variable [W₁.IsElliptic] [W₂.IsElliptic]
private theorem exists_pullback_X_eq_of_degree_eq_one (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1) :
    ∃ α β : F, α ≠ 0 ∧ φ.pullback (AdjoinRoot.of W₂.polynomial Polynomial.X) =
      algebraMap W₁.CoordinateRing W₁.FunctionField (algebraMap F W₁.CoordinateRing α *
        AdjoinRoot.of W₁.polynomial Polynomial.X + algebraMap F W₁.CoordinateRing β) := by
  set v₂ := W₁.infinityPlace.comap φ.fieldPullback.toRingHom
  have hv (w : W₂.CoordinateRing) :
      v₂ (algebraMap W₂.CoordinateRing W₂.FunctionField w) = W₁.infinityPlace (φ.pullback w) :=
    comap_fieldPullback_apply_algebraMap φ _ w
  have hx₁ := one_lt_infinityPlace_X W₁
  obtain ⟨f, hf⟩ := exists_algebraMap_eq_pullback_of_degree_eq_one φ hφ
    (AdjoinRoot.of W₂.polynomial Polynomial.X)
  obtain ⟨ψ, hψφ, -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one φ hφ
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_pullback_of_degree_eq_one ψ
    (degree_eq_one_of_comp_eq_id hψφ).1 (AdjoinRoot.of W₁.polynomial Polynomial.X)
  have ha' := pullback_eq_of_comp_eq_id hψφ ha
  have hf₁ : 1 < W₁.infinityPlace (algebraMap _ _ f) := by
    rw [hf, ← hv, ← algebraMap_X]
    exact one_lt_comap_infinityPlace_X φ
  have hfx : W₁.infinityPlace (algebraMap _ _ f) ≤
      W₁.infinityPlace (algebraMap W₁.CoordinateRing W₁.FunctionField
        (AdjoinRoot.of W₁.polynomial Polynomial.X)) := by
    have h := val_X_le_of_one_lt v₂ (one_lt_comap_infinityPlace_X φ) (z := a)
      (by rw [hv, ha', ← algebraMap_X]; exact hx₁)
    rwa [algebraMap_X, hv, hv, ha', ← hf] at h
  obtain ⟨α, β, hfαβ⟩ := exists_eq_of_val_lt_val_mk_Y _ hx₁ (z := f)
    (hfx.trans_lt (by rw [← algebraMap_X]; exact val_X_lt_val_mk_Y _ hx₁))
  refine ⟨α, β, fun hα => ?_, by rw [← hf, hfαβ]⟩
  rw [hfαβ, hα, map_zero, zero_mul, zero_add, ← IsScalarTower.algebraMap_apply] at hf₁
  exact hf₁.not_ge (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ β)
private theorem exists_pullback_root_eq_of_degree_eq_one (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1) :
    ∃ γ δ ε : F, φ.pullback (AdjoinRoot.root W₂.polynomial) =
      algebraMap W₁.CoordinateRing W₁.FunctionField (algebraMap F W₁.CoordinateRing γ *
        AdjoinRoot.root W₁.polynomial + algebraMap F W₁.CoordinateRing δ *
          AdjoinRoot.of W₁.polynomial Polynomial.X + algebraMap F W₁.CoordinateRing ε) := by
  set v₂ := W₁.infinityPlace.comap φ.fieldPullback.toRingHom
  have hv (w : W₂.CoordinateRing) :
      v₂ (algebraMap W₂.CoordinateRing W₂.FunctionField w) = W₁.infinityPlace (φ.pullback w) :=
    comap_fieldPullback_apply_algebraMap φ _ w
  obtain ⟨g, hg⟩ := exists_algebraMap_eq_pullback_of_degree_eq_one φ hφ
    (AdjoinRoot.root W₂.polynomial)
  obtain ⟨ψ, hψφ, -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one φ hφ
  obtain ⟨b, hb⟩ := exists_algebraMap_eq_pullback_of_degree_eq_one ψ
    (degree_eq_one_of_comp_eq_id hψφ).1 (AdjoinRoot.root W₁.polynomial)
  have hb' := pullback_eq_of_comp_eq_id hψφ hb
  have hgy : W₁.infinityPlace (algebraMap _ _ g) ≤ W₁.infinityPlace
      (algebraMap W₁.CoordinateRing W₁.FunctionField (AdjoinRoot.root W₁.polynomial)) := by
    by_contra hlt
    rw [not_le, hg, ← hv, ← hb', ← hv, ← AdjoinRoot.mk_X] at hlt
    obtain ⟨α', β', rfl⟩ :=
      exists_eq_of_val_lt_val_mk_Y v₂ (one_lt_comap_infinityPlace_X φ) (z := b) hlt
    obtain ⟨α, β, -, hX⟩ := exists_pullback_X_eq_of_degree_eq_one φ hφ
    have hyb : AdjoinRoot.root W₁.polynomial = algebraMap F W₁.CoordinateRing (α' * α) *
        AdjoinRoot.of W₁.polynomial Polynomial.X +
          algebraMap F W₁.CoordinateRing (α' * β + β') := by
      apply IsFractionRing.injective W₁.CoordinateRing W₁.FunctionField
      rw [← hb', map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hX]
      simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply]
      ring
    have hli := Fintype.linearIndependent_iff.mp
      (CoordinateRing.linearIndependent_X_root_one (W := W₁)) ![α' * α, -1, α' * β + β'] (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val, Algebra.smul_def, mul_one, map_neg, map_one]
        rw [hyb]
        ring)
    exact absurd (hli 1) (by simp)
  obtain ⟨δ, ε, γ, hgγ⟩ := exists_eq_of_val_le_val_mk_Y _ (one_lt_infinityPlace_X W₁) (z := g)
    (by rwa [AdjoinRoot.mk_X])
  exact ⟨γ, δ, ε, by rw [← hg, hgγ]⟩
theorem exists_variableChangeIsogeny_eq_of_degree_eq_one (φ : Isogeny W₁ W₂)
    (hφ : φ.degree = 1) :
    ∃ (C : VariableChange F) (h : C • W₁ = W₂), variableChangeIsogeny C h = φ := by
  obtain ⟨α, β, hα, hX⟩ := exists_pullback_X_eq_of_degree_eq_one φ hφ
  obtain ⟨γ, δ, ε, hY⟩ := exists_pullback_root_eq_of_degree_eq_one φ hφ
  have heq : (W₂⁄W₁.CoordinateRing).toAffine.Equation
      (algebraMap F W₁.CoordinateRing α * AdjoinRoot.of W₁.polynomial Polynomial.X
        + algebraMap F W₁.CoordinateRing β)
      (algebraMap F W₁.CoordinateRing γ * AdjoinRoot.root W₁.polynomial
        + algebraMap F W₁.CoordinateRing δ * AdjoinRoot.of W₁.polynomial Polynomial.X
        + algebraMap F W₁.CoordinateRing ε) := by
    have h := CoordinateRing.equation_of_algHom φ.pullback
    rw [hX, hY] at h
    refine (map_equation (W := (W₂⁄W₁.CoordinateRing).toAffine)
      (IsFractionRing.injective W₁.CoordinateRing W₁.FunctionField) _ _).mp ?_
    convert h using 2
    exact WeierstrassCurve.map_baseChange (W := W₂)
      (IsScalarTower.toAlgHom F W₁.CoordinateRing W₁.FunctionField)
  obtain ⟨D, hD, hu2, hu3, hr, hs, ht⟩ :=
    exists_variableChange_of_equation (isUnit_iff_ne_zero.mpr hα) heq
  have h : D⁻¹ • W₁ = W₂ := by rw [← hD, inv_smul_smul]
  have he : (variableChangeEquiv D⁻¹ h).symm = variableChangeEquiv D hD := by
    rw [variableChangeEquiv_symm D⁻¹ h (by rwa [inv_inv]), variableChangeEquiv_inj]
    exact inv_inv D
  refine ⟨D⁻¹, h, Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_)⟩
  · rw [variableChangeIsogeny_pullback, variableChangePullback_apply, he,
      variableChangeEquiv_of_X, hX, ← hu2, ← hr, map_pow]
  · rw [variableChangeIsogeny_pullback, variableChangePullback_apply, he,
      variableChangeEquiv_root, hY, ← hu3, ← hs, ← ht, map_mul, map_pow, map_pow]
theorem existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq [DecidableEq F] [W₃.IsElliptic]
    {φ : Isogeny W₁ W₂} {ψ : Isogeny W₁ W₃} (hφ : Nat.card φ.ker = φ.degree)
    (hψ : Nat.card ψ.ker = ψ.degree) (h : φ.ker = ψ.ker) :
    ∃! C : VariableChange F, ∃ hC : C • W₂ = W₃, (variableChangeIsogeny C hC).comp φ = ψ := by
  obtain ⟨χ, hχ, -⟩ := (existsUnique_comp_eq_iff_ker_le hφ ψ).2 h.le
  have hdeg : χ.degree * φ.degree = φ.degree := by
    rw [← degree_comp, hχ, ← hψ, ← h, hφ]
  obtain ⟨C, hC, rfl⟩ :=
    exists_variableChangeIsogeny_eq_of_degree_eq_one χ ((mul_eq_right₀ φ.degree_ne_zero).1 hdeg)
  refine ⟨C, ⟨hC, hχ⟩, fun C' ⟨hC', hC'φ⟩ ↦ ?_⟩
  exact (variableChangeIsogeny_inj C' C hC' hC).1 (φ.comp_right_injective (hC'φ.trans hχ.symm))
end Converse
namespace Hom
variable (W : WeierstrassCurve.Affine F)
noncomputable def autGroupToUnits : W.autGroup →* (Hom W W)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun C => ofIsogeny (variableChangeIsogeny C (MulAction.mem_stabilizer_iff.mp C.2))
      map_one' := by
        simp only [OneMemClass.coe_one, variableChangeIsogeny_one, one_def, id_def]
      map_mul' := fun C C' => by
        simp only [Subgroup.coe_mul, mul_def, ofIsogeny_comp_ofIsogeny,
          variableChangeIsogeny_comp] }
@[simp]
theorem coe_autGroupToUnits (C : W.autGroup) :
    (autGroupToUnits W C : Hom W W) =
      ofIsogeny (variableChangeIsogeny C (MulAction.mem_stabilizer_iff.mp C.2)) :=
  (rfl)
theorem autGroupToUnits_injective : Function.Injective (autGroupToUnits W) := fun C C' hC => by
  have h := congr(($hC : Hom W W))
  rw [coe_autGroupToUnits, coe_autGroupToUnits, ofIsogeny_injective.eq_iff,
    variableChangeIsogeny_inj] at h
  exact Subtype.ext h
theorem autGroupToUnits_surjective [W.IsElliptic] : Function.Surjective (autGroupToUnits W) :=
  fun U => by
  obtain ⟨φ, hφ⟩ := (U : Hom W W).eq_zero_or_exists_ofIsogeny.resolve_left U.ne_zero
  have hdeg : φ.degree = 1 := by rw [← degree_ofIsogeny, ← hφ]; exact degree_coe_units U
  obtain ⟨C, h, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one φ hdeg
  exact ⟨⟨C, MulAction.mem_stabilizer_iff.mpr h⟩, Units.ext (by rw [coe_autGroupToUnits, hφ])⟩
noncomputable def autGroupEquivUnits [W.IsElliptic] : W.autGroup ≃* (Hom W W)ˣ :=
  MulEquiv.ofBijective (autGroupToUnits W)
    ⟨autGroupToUnits_injective W, autGroupToUnits_surjective W⟩
@[simp]
theorem autGroupEquivUnits_apply [W.IsElliptic] (C : W.autGroup) :
    autGroupEquivUnits W C = autGroupToUnits W C :=
  (rfl)
end Hom
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular
section
section
namespace WeierstrassCurve.Affine
open Polynomial
variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x₁ y₁ x₂ y₂ : R}
def IsSingular (W : WeierstrassCurve.Affine R) (x y : R) : Prop :=
  W.Equation x y ∧ W.polynomialX.evalEval x y = 0 ∧ W.polynomialY.evalEval x y = 0
theorem isSingular_iff' (W : WeierstrassCurve.Affine R) (x y : R) : W.IsSingular x y ↔
    W.Equation x y ∧ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  rw [IsSingular, evalEval_polynomialX, evalEval_polynomialY]
private theorem isSingular_of_twoTorsionPolynomial_eq_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0) (x : F)
    (hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0)
    (hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0) :
    W.IsSingular x (-(W.a₁ * x + W.a₃) / 2) := by
  rw [isSingular_iff', equation_iff']
  simp only [b₂, b₄, b₆] at hD hD'
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h2]
    linear_combination -hD
  · have h4 : (4 : F) ≠ 0 := by
      have h4' : (4 : F) = 2 * 2 := by norm_num
      rw [h4']
      exact mul_ne_zero h2 h2
    apply (mul_eq_zero.mp ?_).resolve_left h4
    calc
      4 * (W.a₁ * (-(W.a₁ * x + W.a₃) / 2) -
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) =
          -(12 * x ^ 2 + 2 * (W.a₁ ^ 2 + 4 * W.a₂) * x +
            2 * (2 * W.a₄ + W.a₁ * W.a₃)) := by
        field_simp [h2]
        ring
      _ = 0 := by rw [hD']; simp
  · field_simp [h2]
    ring
theorem isSingular_iff (W : WeierstrassCurve.Affine R) (x y : R) : W.IsSingular x y ↔
    W.Equation x y ∧ W.a₁ * y = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∧ y = -y - W.a₁ * x - W.a₃ := by
  rw [isSingular_iff', sub_eq_zero, ← sub_eq_zero (a := y)]
  congr! 3
  ring1
@[simp]
theorem isSingular_zero (W : WeierstrassCurve.Affine R) :
    W.IsSingular 0 0 ↔ W.a₆ = 0 ∧ W.a₄ = 0 ∧ W.a₃ = 0 := by
  rw [IsSingular, equation_zero, evalEval_polynomialX_zero, evalEval_polynomialY_zero, neg_eq_zero]
theorem equation_iff_of_isSingular (h : W.IsSingular x₁ y₁) (x y : R) :
    W.Equation x y ↔ (y - y₁) ^ 2 + W.a₁ * (x - x₁) * (y - y₁) =
      (x - x₁) ^ 3 + (3 * x₁ + W.a₂) * (x - x₁) ^ 2 := by
  obtain ⟨hE, hX, hY⟩ := (isSingular_iff' _ _ _).mp h
  rw [equation_iff] at hE ⊢
  constructor <;> intro h'
  · linear_combination h' - hE - (y - y₁) * hY - (x - x₁) * hX
  · linear_combination h' + hE + (y - y₁) * hY + (x - x₁) * hX
theorem equation_iff_of_isSingular_zero (h : W.IsSingular 0 0) (x y : R) :
    W.Equation x y ↔ y ^ 2 + W.a₁ * x * y = x ^ 3 + W.a₂ * x ^ 2 := by
  simpa using equation_iff_of_isSingular h x y
theorem equation_iff_mul_eq_cube_of_isSingular (h : W.IsSingular x₁ y₁) {α : R}
    (hα : α ^ 2 + W.a₁ * α - (3 * x₁ + W.a₂) = 0) (x y : R) :
    W.Equation x y ↔ (y - y₁ - α * (x - x₁)) *
      (y - y₁ + (W.a₁ + α) * (x - x₁)) = (x - x₁) ^ 3 := by
  rw [equation_iff_of_isSingular h]
  constructor <;> intro hE
  · linear_combination hE - (x - x₁) ^ 2 * hα
  · linear_combination hE + (x - x₁) ^ 2 * hα
theorem equation_iff_sq_eq_cube_of_isSingular (h : W.IsSingular x₁ y₁) {α : R}
    (hα : α ^ 2 + W.a₁ * α - (3 * x₁ + W.a₂) = 0) (hc : 2 * α + W.a₁ = 0) (x y : R) :
    W.Equation x y ↔ (y - y₁ - α * (x - x₁)) ^ 2 = (x - x₁) ^ 3 := by
  have hβ : W.a₁ + α = -α := by linear_combination hc
  rw [equation_iff_mul_eq_cube_of_isSingular h hα, hβ]
  constructor <;> intro hE <;> linear_combination hE
theorem c₄_eq_b₂_sq_of_isSingular_zero (h : W.IsSingular 0 0) : W.c₄ = W.b₂ ^ 2 := by
  obtain ⟨-, h₄, h₃⟩ := (isSingular_zero _).1 h
  simp [c₄, b₄, h₄, h₃]
theorem isSingular_iff_equation_and_not_nonsingular {W : WeierstrassCurve.Affine R} {x y : R} :
    W.IsSingular x y ↔ W.Equation x y ∧ ¬ W.Nonsingular x y := by
  rw [IsSingular, Nonsingular, not_and_or, not_or, not_ne_iff, not_ne_iff]
  exact and_congr_right fun h ↦ ⟨Or.inr, fun hd ↦ hd.resolve_left (not_not_intro h)⟩
theorem isSingular_iff_variableChange (W : WeierstrassCurve.Affine R) (x y : R) :
    W.IsSingular x y ↔ (VariableChange.mk 1 x 0 y • W).toAffine.IsSingular 0 0 := by
  rw [isSingular_iff_equation_and_not_nonsingular, isSingular_iff_equation_and_not_nonsingular,
    ← equation_iff_variableChange, ← nonsingular_iff_variableChange]
theorem c₄_eq_of_isSingular {x y α : R} (h : W.IsSingular x y)
    (hα : α ^ 2 + W.a₁ * α - (3 * x + W.a₂) = 0) : W.c₄ = (2 * α + W.a₁) ^ 4 := by
  rw [← variableChange_translate_c₄ W x y,
    c₄_eq_b₂_sq_of_isSingular_zero ((isSingular_iff_variableChange _ _ _).1 h)]
  simp only [b₂, variableChange_a₁, variableChange_a₂, inv_one, Units.val_one]
  linear_combination (-8 * (W.a₁ ^ 2 + 4 * (3 * x + W.a₂)) -
    16 * (α ^ 2 + W.a₁ * α - (3 * x + W.a₂))) * hα
theorem IsSingular.map {S : Type*} [CommRing S] (f : R →+* S) {x y : R} (h : W.IsSingular x y) :
    (W.map f).IsSingular (f x) (f y) := by
  obtain ⟨hE, hX, hY⟩ := h
  refine ⟨hE.map f, ?_, ?_⟩
  · rw [map_polynomialX, map_mapRingHom_evalEval, hX, map_zero]
  · rw [map_polynomialY, map_mapRingHom_evalEval, hY, map_zero]
theorem map_isSingular {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Injective f)
    (W : WeierstrassCurve.Affine R) (x y : R) :
    (W.map f).IsSingular (f x) (f y) ↔ W.IsSingular x y := by
  simp only [IsSingular, W.map_equation hf, map_polynomialX, map_polynomialY,
    map_mapRingHom_evalEval, map_eq_zero_iff f hf]
theorem IsSingular.baseChange {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) {x y : A} (h : (W⁄A).IsSingular x y) : (W⁄B).IsSingular (f x) (f y) := by
  convert! IsSingular.map f.toRingHom h using 2
  rw [AlgHom.toRingHom_eq_coe, map_baseChange]
theorem baseChange_isSingular {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    {f : A →ₐ[R] B} (hf : Function.Injective f)
    (W : WeierstrassCurve.Affine R) (x y : A) :
    (W⁄B).IsSingular (f x) (f y) ↔ (W⁄A).IsSingular x y := by
  rw [← map_isSingular hf, AlgHom.toRingHom_eq_coe, map_baseChange, RingHom.coe_coe]
theorem IsSingular.Δ_eq_zero {x y : R} (h : W.IsSingular x y) : W.Δ = 0 := by
  obtain ⟨hE, hn⟩ := isSingular_iff_equation_and_not_nonsingular.mp h
  by_contra hΔ
  exact hn ((W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hE)
open IsLocalRing in
theorem IsSingular.evalEval_polynomialX_mem_maximalIdeal [IsLocalRing R] {W : WeierstrassCurve R}
    {x y : R} (h : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.toAffine.polynomialX.evalEval x y ∈ maximalIdeal R := by
  obtain ⟨-, hX, -⟩ := (isSingular_iff' _ _ _).mp h
  rw [← residue_eq_zero_iff, evalEval_polynomialX]
  simpa [map_ofNat] using hX
open IsLocalRing in
theorem IsSingular.evalEval_polynomialY_mem_maximalIdeal [IsLocalRing R] {W : WeierstrassCurve R}
    {x y : R} (h : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.toAffine.polynomialY.evalEval x y ∈ maximalIdeal R := by
  obtain ⟨-, -, hY⟩ := (isSingular_iff' _ _ _).mp h
  rw [← residue_eq_zero_iff, evalEval_polynomialY]
  simpa [map_ofNat] using hY
end WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {R : Type*} [CommRing R]
theorem Δ_mem_sq_of_a₆_eq_zero (W : WeierstrassCurve R) {I : Ideal R} (h₆ : W.a₆ = 0)
    (h₃ : W.a₃ ∈ I) (h₄ : W.a₄ ∈ I) : W.Δ ∈ I ^ 2 := by
  have hΔ : W.Δ = (-W.b₂ ^ 2 * W.a₂ - 8 * (2 * W.a₄ + W.a₁ * W.a₃) * W.a₁ ^ 2 - 27 * W.a₃ ^ 2 +
      9 * W.b₂ * (2 * W.a₄ + W.a₁ * W.a₃)) * (W.a₃ * W.a₃) +
      (W.b₂ ^ 2 * W.a₁ - 32 * (2 * W.a₄ + W.a₁ * W.a₃) * W.a₁) * (W.a₃ * W.a₄) +
      (W.b₂ ^ 2 - 32 * (2 * W.a₄ + W.a₁ * W.a₃)) * (W.a₄ * W.a₄) := by
    simp only [Δ, b₄, b₆, b₈, h₆]
    ring
  rw [hΔ, pow_two]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₃ h₃))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₃ h₄)))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₄ h₄))
theorem Affine.Δ_mem_sq_of_equation (W : Affine R) {I : Ideal R} {x y : R}
    (h : W.Equation x y) (hX : W.polynomialX.evalEval x y ∈ I)
    (hY : W.polynomialY.evalEval x y ∈ I) : W.Δ ∈ I ^ 2 := by
  have := (VariableChange.mk 1 x 0 y • W).Δ_mem_sq_of_a₆_eq_zero
    (variableChange_translate_a₆_of_equation W h) (variableChange_translate_a₃ W x y ▸ hY)
    (variableChange_translate_a₄ W x y ▸ I.neg_mem hX)
  rwa [variableChange_translate_Δ] at this
end WeierstrassCurve
namespace WeierstrassCurve.Affine
open Polynomial
variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x₁ y₁ x₂ y₂ : R}
private theorem exists_isSingular_of_Δ_eq_zero_of_two_eq_zero {F : Type*} [Field F]
    [PerfectField F] (W : WeierstrassCurve.Affine F) (h2 : (2 : F) = 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  classical
  let _ : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2
  by_cases ha₁ : W.a₁ = 0
  · have ha₃pow : W.a₃ ^ 4 = 0 := by
      rw [W.Δ_of_char_two, ha₁] at hΔ
      simpa using hΔ
    have ha₃ : W.a₃ = 0 := (pow_eq_zero_iff (by omega)).mp ha₃pow
    let x : F := (frobeniusEquiv F 2).symm W.a₄
    have hx : x ^ 2 = W.a₄ := frobeniusEquiv_symm_pow_p F 2 W.a₄
    let y : F := (frobeniusEquiv F 2).symm
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have hy : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      frobeniusEquiv_symm_pow_p F 2
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    refine ⟨x, y, (isSingular_iff' W x y).2 ⟨?_, ?_, ?_⟩⟩
    · rw [equation_iff', ha₁, ha₃, hy]
      ring
    · rw [ha₁, zero_mul, hx]
      linear_combination -(2 * W.a₄ + W.a₂ * x) * h2
    · rw [ha₁, ha₃]
      linear_combination y * h2
  · let x : F := W.a₃ / W.a₁
    let y : F := (x ^ 2 + W.a₄) / W.a₁
    refine ⟨x, y, (isSingular_iff' W x y).2 ⟨?_, ?_, ?_⟩⟩
    · rw [equation_iff']
      apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 6 ha₁)
      calc
        W.a₁ ^ 6 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
            (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = W.Δ := by
          dsimp [x, y]
          rw [W.Δ_of_char_two, W.b₈_of_char_two]
          field_simp [ha₁]
          simp only [CharTwo.sub_eq_add]
          linear_combination
            (W.a₃ * W.a₁ ^ 5 * W.a₄ + W.a₃ ^ 2 * W.a₁ ^ 2 * W.a₄ +
              W.a₃ ^ 3 * W.a₁ ^ 3) * h2
        _ = 0 := hΔ
    · dsimp [x, y]
      field_simp [ha₁]
      simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, CharTwo.sub_eq_add, Nat.cast_zero,
        Nat.cast_one]
      linear_combination (W.a₃ ^ 2 + W.a₁ ^ 2 * W.a₄) * h2
    · dsimp [x, y]
      field_simp [ha₁]
      linear_combination
        (W.a₃ * W.a₁ ^ 3 + W.a₃ ^ 2 + W.a₁ ^ 2 * W.a₄) * h2
private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_eq_zero
    {F : Type*} [Field F] [PerfectField F] (W : WeierstrassCurve.Affine F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) = 0) (hc₄ : W.c₄ = 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  let _ : CharP F 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).2 h3
  have h24 : (24 : F) = 0 := by linear_combination (8 : F) * h3
  have hb₂sq : W.b₂ ^ 2 = 0 := by
    rw [c₄] at hc₄
    linear_combination hc₄ + W.b₄ * h24
  have hb₂ : W.b₂ = 0 := (pow_eq_zero_iff two_ne_zero).mp hb₂sq
  have hb₄cube : W.b₄ ^ 3 = 0 := by
    rw [Δ, hb₂] at hΔ
    linear_combination hΔ + (3 * W.b₄ ^ 3 + 9 * W.b₆ ^ 2) * h3
  have hb₄ : W.b₄ = 0 := (pow_eq_zero_iff three_ne_zero).mp hb₄cube
  let x : F := (frobeniusEquiv F 3).symm (-W.b₆)
  have hx : x ^ 3 = -W.b₆ := frobeniusEquiv_symm_pow_p F 3 (-W.b₆)
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    rw [hx, hb₂, hb₄]
    linear_combination -W.b₆ * h3
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    rw [hb₂, hb₄]
    linear_combination (4 * x ^ 2) * h3
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩
private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_ne_zero
    {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (hc₄ : W.c₄ = 0) (hc₆ : W.c₆ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  let x : F := -W.b₂ / 12
  have h12 : (12 : F) ≠ 0 := by
    have h12' : (12 : F) = 2 * 2 * 3 := by norm_num
    rw [h12']
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h216 : (216 : F) ≠ 0 := by
    have h216' : (216 : F) = 2 ^ 3 * 3 ^ 3 := by norm_num
    rw [h216']
    exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 3 h3)
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    calc
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = -W.c₆ / 216 := by
        dsimp [x]
        simp only [c₆]
        field_simp [h12, h216]
        ring
      _ = 0 := by simp [hc₆]
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    calc
      12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = -W.c₄ / 12 := by
        dsimp [x]
        simp only [c₄]
        field_simp [h12]
        ring
      _ = 0 := by simp [hc₄]
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩
private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0)
    (hdisc : W.twoTorsionPolynomial.discr = 0) (hc₄ : W.c₄ ≠ 0) :
    ∃ x y : F, W.IsSingular x y := by
  let n : F := 18 * W.b₆ - W.b₂ * W.b₄
  let x : F := n / W.c₄
  have h4 : (4 : F) ≠ 0 := by
    have h4' : (4 : F) = 2 * 2 := by norm_num
    rw [h4']
    exact mul_ne_zero h2 h2
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    have hmul : W.c₄ ^ 3 *
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) = 0 := by
      calc
        W.c₄ ^ 3 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) =
            -((12 * n + W.b₂ * W.c₄) / 4) * W.twoTorsionPolynomial.discr := by
          dsimp [x, n]
          field_simp [h4, hc₄]
          simp only [c₄, twoTorsionPolynomial, Cubic.discr]
          ring
        _ = 0 := by rw [hdisc, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hc₄)
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    have hmul : W.c₄ ^ 2 * (12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄) = 0 := by
      calc
        W.c₄ ^ 2 * (12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄) =
            -9 * W.twoTorsionPolynomial.discr := by
          dsimp [x, n]
          field_simp [hc₄]
          simp only [c₄, twoTorsionPolynomial, Cubic.discr]
          ring
        _ = 0 := by rw [hdisc, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hc₄)
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩
theorem exists_isSingular_of_Δ_eq_zero {F : Type*} [Field F] [PerfectField F]
    (W : WeierstrassCurve.Affine F) (hΔ : W.Δ = 0) : ∃ x y : F, W.IsSingular x y := by
  classical
  by_cases h2 : (2 : F) = 0
  · exact exists_isSingular_of_Δ_eq_zero_of_two_eq_zero W h2 hΔ
  · have hdisc : W.twoTorsionPolynomial.discr = 0 := by
      rw [W.twoTorsionPolynomial_discr, hΔ, mul_zero]
    by_cases hc₄ : W.c₄ = 0
    · have hc₆ : W.c₆ = 0 := by
        have h := W.c_relation
        rw [hΔ, hc₄] at h
        apply (pow_eq_zero_iff two_ne_zero).mp
        simpa using (congrArg Neg.neg h).symm
      by_cases h3 : (3 : F) = 0
      · exact exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_eq_zero W h2 h3 hc₄ hΔ
      · exact exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_ne_zero W h2 h3 hc₄ hc₆
    · exact exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero W h2 hdisc hc₄
theorem Δ_eq_zero_iff_exists_isSingular {F : Type*} [Field F] [PerfectField F]
    (W : WeierstrassCurve.Affine F) : W.Δ = 0 ↔ ∃ x y : F, W.IsSingular x y :=
  ⟨exists_isSingular_of_Δ_eq_zero W, fun ⟨_, _, h⟩ ↦ h.Δ_eq_zero⟩
theorem pow_sub_eq_zero_of_isSingular_of_isSingular (h₁ : W.IsSingular x₁ y₁)
    (h₂ : W.IsSingular x₂ y₂) : (x₂ - x₁) ^ 3 = 0 ∧ (y₂ - y₁) ^ 4 = 0 := by
  obtain ⟨hE₁, hX₁, hY₁⟩ := h₁
  obtain ⟨hE₂, hX₂, hY₂⟩ := h₂
  rw [evalEval_polynomialX] at hX₁ hX₂
  rw [evalEval_polynomialY] at hY₁ hY₂
  rw [equation_iff'] at hE₁ hE₂
  have hu3 : (x₂ - x₁) ^ 3 = 0 := by
    linear_combination (x₁ - x₂) * hX₂ + (y₁ - y₂) * hY₂ + 2 * hE₂ + (x₁ - x₂) * hX₁ +
      (y₁ - y₂) * hY₁ - 2 * hE₁
  refine ⟨hu3, ?_⟩
  have hv2 : (y₂ - y₁) ^ 2 =
      (W.a₂ + 3 * x₁) * (x₂ - x₁) ^ 2 - W.a₁ * (x₂ - x₁) * (y₂ - y₁) := by
    linear_combination hE₂ + hu3 + (x₁ - x₂) * hX₁ - hE₁ + (y₁ - y₂) * hY₁
  have hu4 : (x₂ - x₁) ^ 4 = 0 := pow_eq_zero_of_le (by omega) hu3
  have hu3v : (x₂ - x₁) ^ 3 * (y₂ - y₁) = 0 := by simp [hu3]
  have hu2v2 : (x₂ - x₁) ^ 2 * (y₂ - y₁) ^ 2 = 0 := by
    rw [hv2]; linear_combination (W.a₂ + 3 * x₁) * hu4 - W.a₁ * hu3v
  rw [show (y₂ - y₁) ^ 4 = ((y₂ - y₁) ^ 2) ^ 2 by ring, hv2]
  linear_combination (W.a₂ + 3 * x₁) ^ 2 * hu4 -
    2 * W.a₁ * (W.a₂ + 3 * x₁) * hu3v + W.a₁ ^ 2 * hu2v2
theorem isNilpotent_sub_of_isSingular_of_isSingular (h₁ : W.IsSingular x₁ y₁)
    (h₂ : W.IsSingular x₂ y₂) : IsNilpotent (x₂ - x₁) ∧ IsNilpotent (y₂ - y₁) := by
  obtain ⟨hx, hy⟩ := pow_sub_eq_zero_of_isSingular_of_isSingular h₁ h₂
  exact ⟨⟨3, hx⟩, 4, hy⟩
theorem eq_of_isSingular_of_isSingular [IsReduced R] (h₁ : W.IsSingular x₁ y₁)
    (h₂ : W.IsSingular x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨hx, hy⟩ := isNilpotent_sub_of_isSingular_of_isSingular h₁ h₂
  exact ⟨(sub_eq_zero.1 hx.eq_zero).symm, (sub_eq_zero.1 hy.eq_zero).symm⟩
theorem subsingleton_singular [IsReduced R] (W : WeierstrassCurve.Affine R) (p q : R × R)
    (hp : W.Equation p.1 p.2) (hp' : ¬ W.Nonsingular p.1 p.2) (hq : W.Equation q.1 q.2)
    (hq' : ¬ W.Nonsingular q.1 q.2) : p = q := by
  obtain ⟨hx, hy⟩ :=
    eq_of_isSingular_of_isSingular (isSingular_iff_equation_and_not_nonsingular.2 ⟨hp, hp'⟩)
      (isSingular_iff_equation_and_not_nonsingular.2 ⟨hq, hq'⟩)
  exact Prod.ext hx hy
theorem nonsingular_of_isSingular_zero [IsReduced R] (h0 : W.IsSingular 0 0) {x y : R}
    (h : W.Equation x y) (hx : x ≠ 0) : W.Nonsingular x y := by
  by_contra hn
  exact hx (eq_of_isSingular_of_isSingular
    (isSingular_iff_equation_and_not_nonsingular.2 ⟨h, hn⟩) h0).1
theorem ne_zero_of_isSingular_zero [IsReduced R] (h0 : W.IsSingular 0 0) {x y : R}
    (h : W.Nonsingular x y) : x ≠ 0 := by
  rintro rfl
  have hy : y ^ 2 = 0 := by simpa using (equation_iff_of_isSingular_zero h0 0 y).1 h.1
  obtain rfl : y = 0 := IsNilpotent.eq_zero ⟨2, hy⟩
  exact (isSingular_iff_equation_and_not_nonsingular.1 h0).2 h
end WeierstrassCurve.Affine
end
end

-- TauCeti.RingTheory.Valuation.Discrete.Frobenius
section
section
open scoped WithZero
namespace Valuation
universe u
section CommRing
variable {R : Type u} [CommRing R]
variable (v : Valuation R ℤᵐ⁰) (p : ℕ) [ExpChar R p]
@[simp]
theorem ord_iterateFrobenius (n : ℕ) (z : R) :
    Valuation.ord v (iterateFrobenius R p n z) =
      (p ^ n : ℤ) * Valuation.ord v z := by
  simp [iterateFrobenius_def]
theorem natCast_dvd_ord_pow_sub_pow (z b : R) :
    (p : ℤ) ∣ Valuation.ord v (z ^ p - b ^ p) := by
  rw [← sub_pow_expChar, Valuation.ord_pow]
  exact dvd_mul_right _ _
end CommRing
section Field
variable {F : Type u} [Field F]
variable (v : Valuation F ℤᵐ⁰) (p : ℕ) [ExpChar F p]
theorem natCast_pow_dvd_ord_of_mem_fieldRange_iterateFrobenius (n : ℕ) {z : F}
    (hz : z ∈ RingHom.fieldRange (iterateFrobenius F p n)) :
    (p ^ n : ℤ) ∣ Valuation.ord v z := by
  obtain ⟨y, rfl⟩ := hz
  rw [ord_iterateFrobenius]
  exact dvd_mul_right _ _
theorem not_mem_fieldRange_iterateFrobenius_of_not_natCast_pow_dvd_ord (n : ℕ) {z : F}
    (hz : ¬(p ^ n : ℤ) ∣ Valuation.ord v z) :
    z ∉ RingHom.fieldRange (iterateFrobenius F p n) := fun h =>
  hz (natCast_pow_dvd_ord_of_mem_fieldRange_iterateFrobenius v p n h)
end Field
end Valuation
end
end
