import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Tactic.ComputeDegree
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T01

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Authors include Chris Birkbeck, The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing
section
section
open Polynomial Polynomial.Bivariate
namespace WeierstrassCurve.Affine
open CoordinateRing
namespace CoordinateRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
lemma eval₂_negPolynomial_polynomial :
    W.polynomial.eval₂ (C : R[X] →+* R[X][Y]) W.negPolynomial = W.polynomial := by
  rw [polynomial, negPolynomial]
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
  ring1
lemma mk_C_eq_algebraMap (r : R[X]) :
    mk W (C r) = algebraMap R[X] W.CoordinateRing r := by
  simp [AdjoinRoot.algebraMap_eq]
private lemma smul_mk_eq_mk
    (p q : R[X]) (f : R[X][Y]) :
    p • (1 : W.CoordinateRing) + q • mk W f = mk W (C p + C q * f) := by
  simp only [smul, mul_one, ← map_mul, ← map_add]
private noncomputable def conjHom : W.CoordinateRing →ₐ[R[X]] W.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.polynomial (Algebra.ofId R[X] W.CoordinateRing)
    (mk W W.negPolynomial) <| by
      have h := Polynomial.hom_eval₂ W.polynomial (C : R[X] →+* R[X][Y]) (mk W) W.negPolynomial
      rw [eval₂_negPolynomial_polynomial, AdjoinRoot.mk_self] at h
      exact h.symm
@[simp]
private lemma conjHom_mk_Y :
    conjHom W (AdjoinRoot.root W.polynomial) = mk W W.negPolynomial :=
  AdjoinRoot.liftAlgHom_root ..
@[simp]
private lemma conjHom_mk_C (r : R[X]) :
    conjHom W (AdjoinRoot.of W.polynomial r) = mk W (C r) := by
  simpa only [AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_C] using (conjHom W).commutes r
private lemma conjHom_conjHom (x : W.CoordinateRing) : conjHom W (conjHom W x) = x := by
  have h : (conjHom W).comp (conjHom W) = AlgHom.id R[X] W.CoordinateRing := by
    refine AdjoinRoot.algHom_ext ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, conjHom_mk_Y, negPolynomial, map_sub,
      map_neg, AdjoinRoot.mk_X, AdjoinRoot.mk_C, conjHom_mk_C]
    ring
  exact DFunLike.congr_fun h x
noncomputable def conj : W.CoordinateRing ≃ₐ[R[X]] W.CoordinateRing :=
  AlgEquiv.ofAlgHom (conjHom W) (conjHom W)
    (AlgHom.ext fun x => conjHom_conjHom W x) (AlgHom.ext fun x => conjHom_conjHom W x)
private lemma conj_apply (x : W.CoordinateRing) : conj W x = conjHom W x := by
  simp only [conj, AlgEquiv.ofAlgHom_apply]
@[simp]
lemma conj_mk_Y : conj W (AdjoinRoot.root W.polynomial) = mk W W.negPolynomial := by
  rw [conj_apply, conjHom_mk_Y]
@[simp]
lemma conj_mk_C (r : R[X]) : conj W (AdjoinRoot.of W.polynomial r) = mk W (C r) := by
  rw [conj_apply, conjHom_mk_C]
@[simp]
lemma conj_conj (x : W.CoordinateRing) : conj W (conj W x) = x := by
  simpa only [conj_apply] using conjHom_conjHom W x
lemma conj_smul_basis (p q : R[X]) :
    conj W (p • (1 : W.CoordinateRing) + q • mk W Y) =
      mk W (C p + C q * W.negPolynomial) := by
  rw [smul_mk_eq_mk]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, conj_mk_C, conj_mk_Y]
lemma trace_smul_basis (p q : R[X]) :
    Algebra.trace R[X] W.CoordinateRing (p • (1 : W.CoordinateRing) + q • mk W Y) =
      2 * p - q * (C W.a₁ * X + C W.a₃) := by
  simp_rw [Algebra.trace_eq_matrix_trace (CoordinateRing.basis W), Matrix.trace_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, basis_zero, mul_one, basis_one, smul_basis_mul_Y, map_add,
    Finsupp.add_apply, map_smul, Finsupp.smul_apply, ← basis_zero, ← basis_one,
    Module.Basis.repr_self_apply, ite_eq_left, one_ne_zero, zero_ne_one, ite_false, smul_eq_mul]
  ring1
@[simp]
lemma add_conj (x : W.CoordinateRing) :
    x + conj W x = algebraMap R[X] W.CoordinateRing (Algebra.trace R[X] W.CoordinateRing x) := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq x
  rw [trace_smul_basis, conj_smul_basis, smul_mk_eq_mk, ← map_add, ← mk_C_eq_algebraMap]
  congr 1
  simp only [negPolynomial, map_sub, map_mul, map_ofNat]
  ring1
@[simp]
lemma mul_conj (x : W.CoordinateRing) :
    x * conj W x = algebraMap R[X] W.CoordinateRing (Algebra.norm R[X] x) := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq x
  rw [conj_smul_basis, ← mk_C_eq_algebraMap, AdjoinRoot.mk_C, coe_norm_smul_basis,
    smul_mk_eq_mk, ← map_mul, negPolynomial]
end CoordinateRing
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
private theorem dvd_a₁_mul_add_of_dvd_two_mul_sub_of_sq_dvd
    {π g : R[X]}
    (hs : π ∣ 2 * g - (C W.a₁ * X + C W.a₃))
    (hsq : π ^ 2 ∣ g ^ 2 - g * (C W.a₁ * X + C W.a₃) -
      (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) :
    π ∣ C W.a₁ * g + (3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄) := by
  have hd : derivative (g ^ 2 - g * (C W.a₁ * X + C W.a₃) -
      (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) =
      derivative g * (2 * g - (C W.a₁ * X + C W.a₃)) -
        (C W.a₁ * g + (3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄)) := by
    simp only [derivative_sub, derivative_mul, derivative_pow, derivative_add, derivative_C,
      derivative_X, map_ofNat, Nat.cast_ofNat]
    ring1
  have hd' : π ∣ derivative g * (2 * g - (C W.a₁ * X + C W.a₃)) -
      (C W.a₁ * g + (3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄)) := by
    rw [← hd]
    simpa using Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hsq
  simpa using dvd_sub (hs.mul_left (derivative g)) hd'
private theorem not_sq_dvd_of_dvd_two_mul_sub
    [W.IsElliptic] {π g : R[X]} (hπ : ¬IsUnit π)
    (hs : π ∣ 2 * g - (C W.a₁ * X + C W.a₃)) :
    ¬π ^ 2 ∣ g ^ 2 - g * (C W.a₁ * X + C W.a₃) -
      (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  intro hsq
  have : Nontrivial (AdjoinRoot π) :=
    ⟨⟨1, 0, fun h => hπ (isUnit_of_dvd_one (AdjoinRoot.mk_eq_zero.mp (by rwa [map_one])))⟩⟩
  have hev : ∀ r : R[X], π ∣ r → aeval (AdjoinRoot.root π) r = 0 := fun r hr => by
    rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_eq_zero.mpr hr
  have h₁ := hev _ ((dvd_pow_self π two_ne_zero).trans hsq)
  have h₂ := hev _ hs
  have h₃ := hev _ (dvd_a₁_mul_add_of_dvd_two_mul_sub_of_sq_dvd W hs hsq)
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_C, aeval_X] at h₁ h₂ h₃
  have key : (W.map (algebraMap R (AdjoinRoot π))).Nonsingular (AdjoinRoot.root π)
      (-aeval (AdjoinRoot.root π) g) := equation_iff_nonsingular.mp <| by
    rw [equation_iff']
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆]
    linear_combination h₁
  rw [nonsingular_iff'] at key
  refine key.2.elim (fun h => h ?_) fun h => h ?_
  · simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₄]
    linear_combination -h₃
  · simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
    linear_combination -h₂
end CommRing
section Field
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
private theorem exists_dvd_two_mul_sub_and_sq_dvd_of_not_dvd
    {π p q : F[X]} (hπ : Prime π)
    (hq : ¬π ∣ q) (ht : π ∣ 2 * p - q * (C W.a₁ * X + C W.a₃))
    (hn : π ^ 2 ∣ p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) :
    ∃ g : F[X], π ∣ 2 * g - (C W.a₁ * X + C W.a₃) ∧
      π ^ 2 ∣ g ^ 2 - g * (C W.a₁ * X + C W.a₃) -
        (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  have : Fact (Irreducible π) := ⟨hπ.irreducible⟩
  have hqk : AdjoinRoot.mk π q ≠ 0 := fun h => hq (AdjoinRoot.mk_eq_zero.mp h)
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (AdjoinRoot.mk π p / AdjoinRoot.mk π q)
  obtain ⟨p₁, hp₁⟩ : π ∣ p - g * q := AdjoinRoot.mk_eq_zero.mp <| by
    rw [map_sub, map_mul, hg, div_mul_cancel₀ _ hqk, sub_self]
  obtain ⟨f, hf⟩ : π ∣ 2 * g - (C W.a₁ * X + C W.a₃) := by
    have hprod : π ∣ q * (2 * g - (C W.a₁ * X + C W.a₃)) := by
      obtain ⟨t₁, ht₁⟩ := ht
      exact ⟨t₁ - 2 * p₁, by linear_combination ht₁ - 2 * hp₁⟩
    exact (hπ.dvd_or_dvd hprod).resolve_left hq
  refine ⟨g, ⟨f, hf⟩, ?_⟩
  refine hπ.pow_dvd_of_dvd_mul_left (a := q ^ 2) 2 (fun h => hq (hπ.dvd_of_dvd_pow h)) ?_
  obtain ⟨n₁, hn₁⟩ := hn
  exact ⟨n₁ - p₁ * q * f - p₁ ^ 2, by
    linear_combination hn₁ -
      (p + g * q + π * p₁ - q * (C W.a₁ * X + C W.a₃)) * hp₁ - π * p₁ * q * hf⟩
private theorem dvd_and_dvd_of_prime
    [W.IsElliptic] {π p q : F[X]} (hπ : Prime π)
    (ht : π ∣ 2 * p - q * (C W.a₁ * X + C W.a₃))
    (hn : π ^ 2 ∣ p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) :
    π ∣ p ∧ π ∣ q := by
  have hq : π ∣ q := by
    by_contra hq
    obtain ⟨g, hs, hsq⟩ := exists_dvd_two_mul_sub_and_sq_dvd_of_not_dvd W
        hπ hq ht hn
    exact not_sq_dvd_of_dvd_two_mul_sub W hπ.not_isUnit hs hsq
  refine ⟨?_, hq⟩
  obtain ⟨q₁, rfl⟩ := hq
  refine hπ.dvd_of_dvd_pow (n := 2) ?_
  obtain ⟨n₁, hn₁⟩ := dvd_trans (dvd_pow_self π two_ne_zero) hn
  exact ⟨n₁ + p * q₁ * (C W.a₁ * X + C W.a₃) +
    π * q₁ ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆), by linear_combination hn₁⟩
private theorem dvd_and_dvd
    [W.IsElliptic] (d : F[X]) : ∀ p q : F[X], d ≠ 0 →
    d ∣ 2 * p - q * (C W.a₁ * X + C W.a₃) →
    d ^ 2 ∣ p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) →
    d ∣ p ∧ d ∣ q := by
  refine UniqueFactorizationMonoid.induction_on_prime d (fun p q hd => absurd rfl hd)
    (fun u hu p q _ _ _ => ⟨hu.dvd, hu.dvd⟩) fun a π ha hπ ih p q _ ht hn => ?_
  obtain ⟨hp, hq⟩ := dvd_and_dvd_of_prime W hπ ((dvd_mul_right π a).trans
      ht)
    (dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_right π a) 2) hn)
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  have ht' : a ∣ 2 * p' - q' * (C W.a₁ * X + C W.a₃) := by
    refine (mul_dvd_mul_iff_left hπ.ne_zero).mp ?_
    have htrace : π * (2 * p' - q' * (C W.a₁ * X + C W.a₃)) =
        2 * (π * p') - π * q' * (C W.a₁ * X + C W.a₃) := by ring
    rw [htrace]
    exact ht
  have hn' : a ^ 2 ∣ p' ^ 2 - p' * q' * (C W.a₁ * X + C W.a₃) -
      q' ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
    refine (mul_dvd_mul_iff_left (pow_ne_zero 2 hπ.ne_zero)).mp ?_
    have hnorm : π ^ 2 * (p' ^ 2 - p' * q' * (C W.a₁ * X + C W.a₃) -
        q' ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) =
        (π * p') ^ 2 - π * p' * (π * q') * (C W.a₁ * X + C W.a₃) -
          (π * q') ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by ring
    rw [hnorm, ← mul_pow]
    exact hn
  obtain ⟨hp', hq'⟩ := ih p' q' ha ht' hn'
  exact ⟨mul_dvd_mul_left π hp', mul_dvd_mul_left π hq'⟩
end Field
section FunctionField
open TauCeti (dvd_of_isIntegral_div)
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
private noncomputable def conjFunctionField :
    W.FunctionField ≃ₐ[R[X]] W.FunctionField :=
  IsFractionRing.algEquivOfAlgEquiv (CoordinateRing.conj W)
variable [IsDomain R]
private theorem conjFunctionField_apply_div
    (b : W.CoordinateRing) (d : R[X]) :
    conjFunctionField W (algebraMap W.CoordinateRing W.FunctionField b /
        algebraMap R[X] W.FunctionField d) =
      algebraMap W.CoordinateRing W.FunctionField
          (CoordinateRing.conj W b) /
        algebraMap R[X] W.FunctionField d := by
  rw [map_div₀, conjFunctionField,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap, AlgEquiv.commutes]
variable [IsIntegrallyClosed R]
private theorem dvd_trace_of_isIntegral_div
    {b : W.CoordinateRing} {d p q : R[X]}
    (hd0 : d ≠ 0) (hpq : p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y = b)
    (hz : IsIntegral R[X] (algebraMap W.CoordinateRing W.FunctionField b /
      algebraMap R[X] W.FunctionField d)) :
    d ∣ 2 * p - q * (C W.a₁ * X + C W.a₃) := by
  refine dvd_of_isIntegral_div (L := W.FunctionField) hd0 ?_
  have hsum : algebraMap R[X] W.FunctionField (2 * p - q * (C W.a₁ * X + C W.a₃)) /
      algebraMap R[X] W.FunctionField d =
      algebraMap W.CoordinateRing W.FunctionField b / algebraMap R[X] W.FunctionField d +
        conjFunctionField W (algebraMap W.CoordinateRing W.FunctionField b /
          algebraMap R[X] W.FunctionField d) := by
    rw [conjFunctionField_apply_div, ← add_div, ← map_add,
      IsScalarTower.algebraMap_apply R[X] W.CoordinateRing W.FunctionField, ← hpq,
      CoordinateRing.add_conj, CoordinateRing.trace_smul_basis]
  rw [hsum]
  exact hz.add (hz.map (conjFunctionField W : W.FunctionField →ₐ[R[X]]
      W.FunctionField))
private theorem sq_dvd_norm_of_isIntegral_div
    {b : W.CoordinateRing} {d p q : R[X]}
    (hd0 : d ≠ 0) (hpq : p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y = b)
    (hz : IsIntegral R[X] (algebraMap W.CoordinateRing W.FunctionField b /
      algebraMap R[X] W.FunctionField d)) :
    d ^ 2 ∣ p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  refine dvd_of_isIntegral_div (L := W.FunctionField) (pow_ne_zero 2 hd0) ?_
  have hnorm : Algebra.norm R[X] b = p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
    rw [← hpq, norm_smul_basis]
  have hprod : algebraMap R[X] W.FunctionField (p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) /
      algebraMap R[X] W.FunctionField (d ^ 2) =
      (algebraMap W.CoordinateRing W.FunctionField b / algebraMap R[X] W.FunctionField d) *
        conjFunctionField W (algebraMap W.CoordinateRing W.FunctionField b /
          algebraMap R[X] W.FunctionField d) := by
    rw [conjFunctionField_apply_div, div_mul_div_comm, ← map_mul, ← hnorm,
      CoordinateRing.mul_conj,
      ← IsScalarTower.algebraMap_apply R[X] W.CoordinateRing W.FunctionField, map_pow, pow_two]
  rw [hprod]
  exact hz.mul (hz.map (conjFunctionField W : W.FunctionField →ₐ[R[X]]
      W.FunctionField))
end FunctionField
section IntegrallyClosed
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
private theorem exists_algebraMap_eq
    [W.IsElliptic] {z : W.FunctionField}
    (hz : IsIntegral F[X] z) :
    ∃ b : W.CoordinateRing, algebraMap W.CoordinateRing W.FunctionField b = z := by
  obtain ⟨⟨b, m, hm⟩, hbm⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid W.CoordinateRing (nonZeroDivisors F[X])) z
  obtain ⟨d, hd, rfl⟩ := hm
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hdK : algebraMap F[X] W.FunctionField d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] W.FunctionField)).mpr hd0
  obtain rfl : algebraMap W.CoordinateRing W.FunctionField b /
      algebraMap F[X] W.FunctionField d = z := by
    rw [eq_comm, eq_div_iff hdK,
      IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField, hbm]
  obtain ⟨p, q, hpq⟩ := exists_smul_basis_eq b
  have htr := dvd_trace_of_isIntegral_div W hd0 hpq hz
  have hnm := sq_dvd_norm_of_isIntegral_div W hd0 hpq hz
  obtain ⟨hdp, hdq⟩ := dvd_and_dvd W d p q hd0 htr hnm
  obtain ⟨p', rfl⟩ := hdp
  obtain ⟨q', rfl⟩ := hdq
  refine ⟨p' • 1 + q' • CoordinateRing.mk W Y, ?_⟩
  rw [eq_div_iff hdK, IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    ← map_mul, ← hpq]
  congr 1
  simp only [smul, ← CoordinateRing.mk_C_eq_algebraMap, map_mul]
  ring1
variable {W} in
instance isIntegralClosure_coordinateRing [W.IsElliptic] :
    IsIntegralClosure W.CoordinateRing F[X] W.FunctionField where
  algebraMap_injective := FaithfulSMul.algebraMap_injective _ _
  isIntegral_iff :=
    ⟨exists_algebraMap_eq W, by
      rintro ⟨b, rfl⟩
      exact (Algebra.IsIntegral.isIntegral b).algebraMap⟩
variable {W} in
instance isIntegrallyClosed_coordinateRing [W.IsElliptic] : IsIntegrallyClosed W.CoordinateRing :=
  have := IsIntegrallyClosedIn.of_isIntegralClosure F[X] (A := W.CoordinateRing)
    (B := W.FunctionField)
  IsIntegrallyClosed.of_isIntegrallyClosedIn W.CoordinateRing W.FunctionField
theorem isDedekindDomain_coordinateRing_of_isIntegrallyClosed
    [IsIntegrallyClosed W.CoordinateRing] : IsDedekindDomain W.CoordinateRing := by
  have : Algebra.IsIntegral F[X] W.CoordinateRing := Algebra.IsIntegral.of_finite _ _
  exact { __ := Ring.DimensionLEOne.of_isIntegral F[X] W.CoordinateRing }
variable {W} in
instance isDedekindDomain_coordinateRing [W.IsElliptic] : IsDedekindDomain W.CoordinateRing :=
  isDedekindDomain_coordinateRing_of_isIntegrallyClosed W
end IntegrallyClosed
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
section
section
namespace WeierstrassCurve.Affine.Point
variable {F : Type*} [CommRing F] {E : WeierstrassCurve F}
theorem exists_eq_some_of_ne_zero {P : Affine.Point E.toAffine} (hP : P ≠ 0) :
    ∃ x y, ∃ hns : E.toAffine.Nonsingular x y, P = .some _ _ hns := by
  rcases P with _ | ⟨_, _, hns⟩
  · exact absurd rfl hP
  · exact ⟨_, _, hns, rfl⟩
open WeierstrassCurve
variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R}
def xCoord : W.Point → R
  | 0 => 0
  | .some x _ _ => x
def yCoord : W.Point → R
  | 0 => 0
  | .some _ y _ => y
@[simp]
theorem xCoord_zero : xCoord (0 : W.Point) = 0 := (rfl)
@[simp]
theorem yCoord_zero : yCoord (0 : W.Point) = 0 := (rfl)
@[simp]
theorem xCoord_some {x y : R} (h : W.Nonsingular x y) : xCoord (.some x y h) = x := (rfl)
@[simp]
theorem yCoord_some {x y : R} (h : W.Nonsingular x y) : yCoord (.some x y h) = y := (rfl)
theorem nonsingular_coords {P : W.Point} (hP : P ≠ 0) : W.Nonsingular (xCoord P) (yCoord P) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact h
theorem some_coords {P : W.Point} (hP : P ≠ 0) :
    WeierstrassCurve.Affine.Point.some (xCoord P) (yCoord P)
      (nonsingular_coords hP) = P := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => (rfl)
theorem eq_of_coords {P Q : W.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : xCoord P = xCoord Q) (hy : yCoord P = yCoord Q) : P = Q := by
  rw [← some_coords hP, ← some_coords hQ]
  simp only [hx, hy]
@[simp]
theorem xCoord_neg (P : W.Point) : xCoord (-P) = xCoord P := by
  cases P <;> (rfl)
@[simp]
theorem yCoord_neg {P : W.Point} (hP : P ≠ 0) :
    yCoord (-P) = W.negY (xCoord P) (yCoord P) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => rfl
theorem eq_or_eq_neg_of_xCoord_eq {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    {P Q : W.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : xCoord P = xCoord Q) : P = Q ∨ P = -Q := by
  rw [← some_coords hP, ← some_coords hQ]
  exact X_eq_iff.mp h
variable {S F K : Type*} [CommRing S] [Field F] [Field K] [Algebra R S] [Algebra R F]
  [Algebra S F] [IsScalarTower R S F] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  [DecidableEq F] [DecidableEq K]
@[simp]
theorem xCoord_map (f : F →ₐ[S] K) (P : (W⁄F).toAffine.Point) :
    xCoord (Point.map f P) = f (xCoord P) := by
  cases P with
  | zero => exact f.toRingHom.map_zero.symm
  | some x y h => (rfl)
@[simp]
theorem yCoord_map (f : F →ₐ[S] K) (P : (W⁄F).toAffine.Point) :
    yCoord (Point.map f P) = f (yCoord P) := by
  cases P with
  | zero => exact f.toRingHom.map_zero.symm
  | some x y h => (rfl)
theorem map_eq_self_iff (f : F →ₐ[S] F) (P : (W⁄F).toAffine.Point) :
    Point.map f P = P ↔ f (xCoord P) = xCoord P ∧ f (yCoord P) = yCoord P := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h => simp [Point.map_some]
@[simp]
theorem exists_map_eq_iff (P : (W⁄K).toAffine.Point) (f : F →ₐ[S] K) :
    (∃ Q : (W⁄F).toAffine.Point, Point.map f Q = P) ↔
      xCoord P ∈ Set.range f ∧ yCoord P ∈ Set.range f := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨⟨xCoord Q, (xCoord_map f Q).symm⟩, ⟨yCoord Q, (yCoord_map f Q).symm⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    by_cases hP : P = 0
    · exact ⟨0, (Point.map_zero f).trans hP.symm⟩
    have hns : (W⁄F).toAffine.Nonsingular x y :=
      (W.baseChange_nonsingular f.injective x y).mp
        (by simpa only [hx, hy] using nonsingular_coords hP)
    refine ⟨some x y hns, ?_⟩
    rw [Point.map_some]
    exact eq_of_coords (by simp) hP hx hy
section Cast
variable {R : Type*} [CommRing R]
lemma cast_zero {V V' : WeierstrassCurve R} (h : V = V') :
    cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point) h) 0 = 0 := by
  subst h; rfl
lemma cast_some {V V' : WeierstrassCurve R} (h : V = V') {x y : R}
    (hns : V.toAffine.Nonsingular x y) :
    cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point) h) (some x y hns)
      = some x y (h ▸ hns) := by
  subst h; rfl
end Cast
end WeierstrassCurve.Affine.Point
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
section
section
open Polynomial
open WeierstrassCurve
section
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] (W : Affine R)
@[simp]
lemma baseChange_self : (W⁄R).toAffine = W := by
  change W.map (algebraMap R R) = W
  rw [show algebraMap R R = RingHom.id R from Algebra.algebraMap_self]
  exact W.map_id
variable {A : Type*} [CommRing A] [Algebra R A]
lemma equation_baseChange_iff (x y : A) :
    (W⁄A).Equation x y ↔
      y ^ 2 + algebraMap R A W.a₁ * x * y + algebraMap R A W.a₃ * y =
        x ^ 3 + algebraMap R A W.a₂ * x ^ 2 + algebraMap R A W.a₄ * x + algebraMap R A W.a₆ := by
  rw [equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
end WeierstrassCurve.Affine
namespace WeierstrassCurve.Affine.Point
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F)
noncomputable def equivBaseChangeSelf : W.Point ≃+ (W⁄F).toAffine.Point :=
  AddEquiv.cast (M := fun W' : Affine F ↦ W'.Point) W.baseChange_self.symm
@[simp]
theorem equivBaseChangeSelf_some {x y : F} (h : W.Nonsingular x y) :
    equivBaseChangeSelf W (.some x y h) = .some x y (W.baseChange_self.symm ▸ h) := by
  rw [equivBaseChangeSelf, AddEquiv.cast_apply]
  exact Point.cast_some W.baseChange_self.symm h
@[simp]
theorem xCoord_equivBaseChangeSelf (P : W.Point) :
    xCoord (equivBaseChangeSelf W P) = xCoord P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← zero_def]
  · rw [equivBaseChangeSelf_some, xCoord_some, xCoord_some]
@[simp]
theorem yCoord_equivBaseChangeSelf (P : W.Point) :
    yCoord (equivBaseChangeSelf W P) = yCoord P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← zero_def]
  · rw [equivBaseChangeSelf_some, yCoord_some, yCoord_some]
@[simp]
theorem xCoord_equivBaseChangeSelf_symm (P : (W⁄F).toAffine.Point) :
    xCoord ((equivBaseChangeSelf W).symm P) = xCoord P := by
  rw [← xCoord_equivBaseChangeSelf, AddEquiv.apply_symm_apply]
@[simp]
theorem yCoord_equivBaseChangeSelf_symm (P : (W⁄F).toAffine.Point) :
    yCoord ((equivBaseChangeSelf W).symm P) = yCoord P := by
  rw [← yCoord_equivBaseChangeSelf, AddEquiv.apply_symm_apply]
end WeierstrassCurve.Affine.Point
namespace WeierstrassCurve.Affine
variable {K : Type*} [Field K] (W : Affine K) (L : Type*) [Field L] [Algebra K L]
open scoped Classical in
noncomputable def pointMap : W.Point →+ (W⁄L).toAffine.Point :=
  (Point.map (W' := W) (Algebra.ofId K L)).comp
    (AddEquiv.cast (M := fun W' : Affine K => W'.Point) W.baseChange_self.symm).toAddMonoidHom
open scoped Classical in
@[simp]
lemma pointMap_some {x y : K} (h : W.Nonsingular x y) : W.pointMap L (Point.some x y h) =
      Point.some (W' := (W⁄L).toAffine) (algebraMap K L x) (algebraMap K L y)
        (show (W⁄L).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y) from
          (W.map_nonsingular (algebraMap K L).injective x y).mpr h) := by
  rw [pointMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.cast_apply,
    Point.cast_some W.baseChange_self.symm, Point.map_some]
  rfl
end WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {R A : Type*} [CommRing R] [CommRing A] [NoZeroDivisors A] [Algebra R A]
  (W : WeierstrassCurve R) {x y : A}
theorem mem_range_y_of_equation_of_mem_range_x_of_exists_point
    (heq : (W.baseChange A).toAffine.Equation x y) {x₀ : R} (hx : algebraMap R A x₀ = x)
    (hex : ∃ y₀ : R, W.toAffine.Equation x₀ y₀) :
    y ∈ Set.range (algebraMap R A) := by
  subst hx
  obtain ⟨y₀, hy₀⟩ := hex
  rw [Affine.equation_iff] at heq hy₀
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
  have hy₀' := congrArg (algebraMap R A) hy₀
  simp only [map_add, map_mul, map_pow] at hy₀'
  have hroots : (y - algebraMap R A y₀) *
      (y + algebraMap R A y₀ + (algebraMap R A W.a₁ * algebraMap R A x₀ + algebraMap R A W.a₃))
        = 0 := by linear_combination heq - hy₀'
  rcases mul_eq_zero.mp hroots with hk | hk
  · exact ⟨y₀, by linear_combination -hk⟩
  · refine ⟨-y₀ - W.a₁ * x₀ - W.a₃, ?_⟩
    simp only [map_sub, map_neg, map_mul]
    linear_combination -hk
end WeierstrassCurve
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {W : WeierstrassCurve.Affine R} [W.IsElliptic]
instance WeierstrassCurve.Affine.instIsEllipticBaseChange : (W⁄A).toAffine.IsElliptic :=
  inferInstanceAs (W.map (algebraMap R A)).IsElliptic
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
section
section
open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R) {x y : R}
theorem evalEval_eq_of_mk_eq (h : W.Equation x y) {p q : R[X][Y]}
    (hpq : Affine.CoordinateRing.mk W p = Affine.CoordinateRing.mk W q) :
    p.evalEval x y = q.evalEval x y := by
  have hev := AdjoinRoot.evalEval_mk (p := W.polynomial) h
  exact hev p ▸ hev q ▸ congrArg _ hpq
namespace Affine.CoordinateRing
section HomExt
variable {A : Type*} [Semiring A] [Algebra R A] {W : WeierstrassCurve.Affine R}
theorem algHom_ext {f g : W.CoordinateRing →ₐ[R] A}
    (hX : f (AdjoinRoot.of W.polynomial X) = g (AdjoinRoot.of W.polynomial X))
    (hY : f (AdjoinRoot.root W.polynomial) = g (AdjoinRoot.root W.polynomial)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    exact hX
  · exact hY
end HomExt
theorem linearIndependent_X_root_one :
    LinearIndependent R ![AdjoinRoot.of W.polynomial X, AdjoinRoot.root W.polynomial, 1] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  obtain ⟨hp, hq⟩ := smul_basis_eq_zero (W' := W) (p := C (g 0) * X + C (g 2)) (q := C (g 1)) <| by
    rw [← hg, Fin.sum_univ_three, add_right_comm]
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq', algebraMap_eq,
      RingHom.comp_apply, map_add, map_mul, mul_one, AdjoinRoot.mk_X, Matrix.cons_val]
  have h0 : g 0 = 0 := by simpa using congrArg (fun p : R[X] ↦ p.coeff 1) hp
  have h2 : g 2 = 0 := by simpa using congrArg (fun p : R[X] ↦ p.coeff 0) hp
  exact fun i ↦ by fin_cases i <;> [exact h0; exact C_eq_zero.mp hq; exact h2]
section EvaluationTarget
variable {A : Type*} [CommSemiring A] [Algebra R A]
  {W : WeierstrassCurve.Affine R}
theorem algHom_mk_eq_evalEval (f : W.CoordinateRing →ₐ[R] A) (p : R[X][Y]) :
    f (CoordinateRing.mk W p) =
      (p.map (mapRingHom (algebraMap R A))).evalEval
        (f (AdjoinRoot.of W.polynomial X))
        (f (AdjoinRoot.root W.polynomial)) := by
  rw [← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X]
  let g : R[X][Y] →ₐ[R] A :=
    f.comp ((AdjoinRoot.mkₐ W.polynomial).restrictScalars R)
  change g p = _
  have hg : g = aevalAeval (g (C X)) (g Y) :=
    ((aevalAevalEquiv R A).apply_symm_apply g).symm
  rw [hg]
  let _ := Polynomial.algebra R A
  rw [aevalAevalEquiv_apply_apply, Polynomial.aeval_def, eval₂_eq_eval_map]
  have halg : algebraMap R[X] A[X] = mapRingHom (algebraMap R A) := rfl
  rw [halg]
  simp only [g, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AdjoinRoot.coe_mkₐ]
end EvaluationTarget
variable {A : Type*} [CommRing A] [Algebra R A] {W : WeierstrassCurve.Affine R} {x y : A}
theorem equation_of_algHom (f : W.CoordinateRing →ₐ[R] A) :
    (W⁄A).toAffine.Equation
      (f (AdjoinRoot.of W.polynomial X))
      (f (AdjoinRoot.root W.polynomial)) := by
  change (W.map (algebraMap R A)).Equation _ _
  rw [Affine.Equation, Affine.map_polynomial,
    ← algHom_mk_eq_evalEval f W.polynomial, AdjoinRoot.mk_self, map_zero]
variable (W) in
theorem equation_X_root :
    (W⁄W.CoordinateRing).toAffine.Equation (AdjoinRoot.of W.polynomial X)
      (AdjoinRoot.root W.polynomial) := by
  simpa only [AlgHom.id_apply] using equation_of_algHom (AlgHom.id R W.CoordinateRing)
noncomputable def evalAlgHom (h : (W⁄A).toAffine.Equation x y) : W.CoordinateRing →ₐ[R] A :=
  AdjoinRoot.liftAlgHom W.polynomial (Polynomial.aeval x) y <| by
    have hcoe : ((Polynomial.aeval x : R[X] →ₐ[R] A) : R[X] →+* A) =
        eval₂RingHom (algebraMap R A) x := RingHom.ext fun _ ↦ rfl
    dsimp only [Affine.Equation, Affine.baseChange, WeierstrassCurve.baseChange] at h
    rw [Affine.map_polynomial, ← eval₂_eval₂RingHom_apply] at h
    rw [hcoe]
    exact h
@[simp]
theorem evalAlgHom_mk (h : (W⁄A).toAffine.Equation x y) (p : R[X][Y]) :
    evalAlgHom h (CoordinateRing.mk W p) =
      (p.map (mapRingHom (algebraMap R A))).evalEval x y := by
  rw [evalAlgHom, AdjoinRoot.liftAlgHom_mk]
  exact eval₂_eval₂RingHom_apply (algebraMap R A) x y p
@[simp]
theorem evalAlgHom_of_X (h : (W⁄A).toAffine.Equation x y) :
    evalAlgHom h (AdjoinRoot.of W.polynomial X) = x := by
  rw [← AdjoinRoot.mk_C]
  rw [evalAlgHom_mk]
  simp [evalEval_C]
@[simp]
theorem evalAlgHom_root (h : (W⁄A).toAffine.Equation x y) :
    evalAlgHom h (AdjoinRoot.root W.polynomial) = y := by
  rw [← AdjoinRoot.mk_X]
  rw [evalAlgHom_mk]
  simp
@[simp]
theorem evalAlgHom_equation_ofAlgHom (f : W.CoordinateRing →ₐ[R] A) :
    evalAlgHom (equation_of_algHom f) = f :=
  algHom_ext (evalAlgHom_of_X _) (evalAlgHom_root _)
section Field
variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
  {A : Type*} [Ring A] [Algebra F A]
theorem algHom_injective (f : W.CoordinateRing →ₐ[F] A)
    (hx : Transcendental F (f (CoordinateRing.mk W (C X)))) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).2
  intro z hz
  by_contra hz₀
  obtain ⟨p, q, hpq⟩ := CoordinateRing.exists_smul_basis_eq z
  set N : F[X] := Algebra.norm F[X] z with hN_def
  have hN₀ : N ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis
      (CoordinateRing.basis W)).2 hz₀
  have hnorm : algebraMap F[X] W.CoordinateRing N =
      z * CoordinateRing.mk W
        (C p + C q * (-(Y : F[X][Y]) - C (C W.a₁ * X + C W.a₃))) := by
    rw [hN_def, ← hpq]
    simpa [CoordinateRing.smul] using
      CoordinateRing.coe_norm_smul_basis (W' := W) p q
  refine hx ⟨N, hN₀, ?_⟩
  have hhom : Polynomial.aeval
      (f (CoordinateRing.mk W (C X))) =
      f.comp (IsScalarTower.toAlgHom F F[X] W.CoordinateRing) := by
    apply Polynomial.algHom_ext
    simp
  rw [AlgHom.congr_fun hhom N, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, hnorm, map_mul,
    hz, zero_mul]
end Field
end Affine.CoordinateRing
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
section
section
namespace WeierstrassCurve
section Invariants
variable {R : Type*} [CommRing R]
theorem Δ_eq_of_c₄_eq_of_c₆_eq (h1728 : IsRegular (1728 : R)) {W W' : WeierstrassCurve R}
    (h₄ : W.c₄ = W'.c₄) (h₆ : W.c₆ = W'.c₆) : W.Δ = W'.Δ := by
  have h : (1728 : R) * W.Δ = 1728 * W'.Δ := by rw [c_relation, c_relation, h₄, h₆]
  exact h1728.left h
theorem Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero {W : WeierstrassCurve R} (h₃ : W.a₃ = 0)
    (h₄ : W.a₄ = 0) : W.Δ = -W.a₆ * (W.b₂ ^ 3 + 432 * W.a₆) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₃, h₄]
  ring
variable (E : WeierstrassCurve R)
theorem a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero (hΔ : E.Δ ≠ 0) (h2 : (2 : R) = 0) :
    E.a₁ ≠ 0 ∨ E.a₃ ≠ 0 := by
  by_contra! h
  exact hΔ (by rw [Δ, b₈, b₆, b₄, b₂, h.1, h.2]; grobner)
section
variable [E.IsElliptic]
theorem j_eq_1728_iff' : E.j = 1728 ↔ E.c₆ ^ 2 = 0 := by
  have h : E.c₆ ^ 2 = E.c₄ ^ 3 - 1728 * E.Δ := by linear_combination E.c_relation
  rw [h, sub_eq_zero, j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', mul_comm E.Δ 1728]
theorem j_eq_1728_iff [IsReduced R] : E.j = 1728 ↔ E.c₆ = 0 := by
  rw [j_eq_1728_iff', pow_eq_zero_iff two_ne_zero]
end
section BaseChange
variable {A : Type*} [CommRing A] [Algebra R A]
instance isElliptic_baseChange [E.IsElliptic] : (E.baseChange A).IsElliptic :=
  inferInstanceAs (E.map _).IsElliptic
theorem baseChange_c₄_ne_zero (hRA : Function.Injective (algebraMap R A)) (hc₄ : E.c₄ ≠ 0) :
    (E.baseChange A).c₄ ≠ 0 := by
  simp only [baseChange, map_c₄]
  exact (map_ne_zero_iff _ hRA).mpr hc₄
theorem baseChange_c₆_ne_zero (hRA : Function.Injective (algebraMap R A)) (hc₆ : E.c₆ ≠ 0) :
    (E.baseChange A).c₆ ≠ 0 := by
  simp only [baseChange, map_c₆]
  exact (map_ne_zero_iff _ hRA).mpr hc₆
theorem algebraMap_Δ_of_baseChange_eq {W₀ : WeierstrassCurve R} {W : WeierstrassCurve A}
    (h : W₀.baseChange A = W) : algebraMap R A W₀.Δ = W.Δ := by
  rw [← h, baseChange, map_Δ]
theorem algebraMap_c₄_of_baseChange_eq {W₀ : WeierstrassCurve R} {W : WeierstrassCurve A}
    (h : W₀.baseChange A = W) : algebraMap R A W₀.c₄ = W.c₄ := by
  rw [← h, baseChange, map_c₄]
theorem algebraMap_c₆_of_baseChange_eq {W₀ : WeierstrassCurve R} {W : WeierstrassCurve A}
    (h : W₀.baseChange A = W) : algebraMap R A W₀.c₆ = W.c₆ := by
  rw [← h, baseChange, map_c₆]
end BaseChange
end Invariants
variable (R : Type*)
section Zero
variable [Zero R]
def cusp : Affine R := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 0 }
@[simp] theorem cusp_a₁ : (cusp R).a₁ = 0 := by rfl
@[simp] theorem cusp_a₂ : (cusp R).a₂ = 0 := by rfl
@[simp] theorem cusp_a₃ : (cusp R).a₃ = 0 := by rfl
@[simp] theorem cusp_a₄ : (cusp R).a₄ = 0 := by rfl
@[simp] theorem cusp_a₆ : (cusp R).a₆ = 0 := by rfl
end Zero
theorem equation_cusp_one_one [CommRing R] : (cusp R).Equation 1 1 := by
  simp [Affine.Equation, Affine.polynomial, cusp, Polynomial.evalEval]
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Derivative
section
section
open Polynomial
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] {W : Affine R}
@[simp] theorem derivative_polynomial : derivative W.polynomial = W.polynomialY := by
  simp only [polynomial, polynomialY, derivative_sub, derivative_add, derivative_mul,
    derivative_C, derivative_X_pow, derivative_X, C_ofNat, Nat.cast_ofNat, zero_mul, zero_add,
    sub_zero, mul_one, pow_one, Nat.add_one_sub_one]
@[simp] theorem equivPolynomial_mapCoeffs_polynomial :
    PolynomialModule.equivPolynomial (derivative'.mapCoeffs W.polynomial) = W.polynomialX := by
  rw [← PolynomialModule.equivPolynomialSelf_apply_eq]
  have h : PolynomialModule.equivPolynomialSelf (PolynomialModule.single R[X] 0 1) = 1 := by simp
  simp [polynomial, polynomialX, map_sub, map_add, Derivation.leibniz,
    -PolynomialModule.equivPolynomialSelf_apply_eq, map_smul, smul_eq_mul, C_ofNat, h]
  ring
@[simp] theorem derivative_eval_polynomial (p : R[X]) :
    derivative (W.polynomial.eval p) =
      W.polynomialX.eval p + W.polynomialY.eval p * derivative p := by
  have hbridge : ∀ m : PolynomialModule R[X] R[X],
      PolynomialModule.eval p m = eval p (PolynomialModule.equivPolynomial m) := by
    intro m
    induction m using PolynomialModule.induction_linear <;> simp_all [mul_comm]
  have h := Derivation.apply_eval_eq (derivative' (R := R)) p W.polynomial
  rw [hbridge, equivPolynomial_mapCoeffs_polynomial, derivative_polynomial] at h
  simpa using h
@[simp]
theorem polynomialY_eq_zero_iff : W.polynomialY = 0 ↔ (2 : R) = 0 ∧ W.a₁ = 0 ∧ W.a₃ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h2, ha₁, ha₃⟩ ↦ by simp [polynomialY, h2, ha₁, ha₃]⟩
  have h0 : C W.a₁ * X + C W.a₃ = 0 := by simpa [polynomialY] using congrArg (·.coeff 0) h
  exact ⟨by simpa [polynomialY] using congrArg (·.coeff 1) h,
    by simpa using congrArg (·.coeff 1) h0, by simpa using congrArg (·.coeff 0) h0⟩
theorem polynomialY_ne_zero (hΔ : W.Δ ≠ 0) : W.polynomialY ≠ 0 := fun h ↦
  have ⟨h2, ha₁, ha₃⟩ := polynomialY_eq_zero_iff.mp h
  (a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero W hΔ h2).elim (· ha₁) (· ha₃)
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
section
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
noncomputable def genericX : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))
noncomputable def genericY : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)
theorem genericX_def :
    genericX W = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) := (rfl)
theorem genericY_def :
    genericY W = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) := (rfl)
theorem genericX_eq_algebraMap : genericX W = algebraMap R[X] W.FunctionField X := by
  rw [genericX_def, WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
    IsScalarTower.algebraMap_apply R[X] W.CoordinateRing W.FunctionField]
variable {W} in
theorem FunctionField.ringHom_ext {S : Type*} [Semiring S] {f g : W.FunctionField →+* S}
    (hc : ∀ a : R, f (algebraMap R W.FunctionField a) = g (algebraMap R W.FunctionField a))
    (hx : f W.genericX = g W.genericX) (hy : f W.genericY = g W.genericY) : f = g := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors W.CoordinateRing) <|
    CoordinateRing.ringHom_ext W (fun a ↦ ?_) ?_ ?_
  · simpa only [IsScalarTower.algebraMap_apply R W.CoordinateRing W.FunctionField,
      RingHom.comp_apply] using hc a
  · simpa [genericX_def, CoordinateRing.mk_C_eq_algebraMap] using hx
  · simpa [genericY_def] using hy
theorem evalEval_genericX_genericY (p : R[X][Y]) :
    (p.map (mapRingHom (algebraMap R W.FunctionField))).evalEval W.genericX W.genericY =
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p) :=
  (CoordinateRing.algHom_mk_eq_evalEval
    (IsScalarTower.toAlgHom R W.CoordinateRing W.FunctionField) p).symm
theorem equation_genericX_genericY :
    (W⁄W.FunctionField).toAffine.Equation W.genericX W.genericY :=
  CoordinateRing.equation_of_algHom
    (IsScalarTower.toAlgHom R W.CoordinateRing W.FunctionField)
@[simp]
theorem aeval_genericY_polynomial : aeval (genericY W) W.polynomial = 0 := by
  rw [genericY_def, AdjoinRoot.mk_X]
  exact AdjoinRoot.aeval_algHom_eq_zero W.polynomial
    (IsScalarTower.toAlgHom R[X] W.CoordinateRing W.FunctionField)
theorem isIntegral_genericY (L : Type*) [CommRing L] [Algebra R[X] L]
    [Algebra L W.FunctionField] [IsScalarTower R[X] L W.FunctionField] :
    IsIntegral L (genericY W) :=
  ⟨_, W.monic_polynomial.map _, by
    rw [← aeval_def, Polynomial.aeval_map_algebraMap]
    exact aeval_genericY_polynomial W⟩
theorem algebraMap_eq_aeval_genericX (p : R[X]) :
    algebraMap R[X] W.FunctionField p = aeval W.genericX p := by
  have h : IsScalarTower.toAlgHom R R[X] W.FunctionField = aeval W.genericX := by
    apply Polynomial.algHom_ext
    rw [aeval_X, IsScalarTower.coe_toAlgHom', ← genericX_eq_algebraMap]
  exact congr($h p)
theorem algebraMap_smul_eq_mul (r : R[X]) (z : W.CoordinateRing) :
    algebraMap W.CoordinateRing W.FunctionField (r • z) =
      algebraMap R[X] W.FunctionField r * algebraMap W.CoordinateRing W.FunctionField z := by
  simpa [Algebra.smul_def] using LinearMap.map_algebraMap_mul
    (IsScalarTower.toAlgHom R[X] W.CoordinateRing W.FunctionField).toLinearMap z r
theorem algebraMap_mem_adjoin_genericX_genericY (z : W.CoordinateRing) :
    algebraMap W.CoordinateRing W.FunctionField z ∈
      Algebra.adjoin R ({W.genericX, W.genericY} : Set W.FunctionField) := by
  have hgen (r : R[X]) : algebraMap R[X] W.FunctionField r ∈
      Algebra.adjoin R ({W.genericX, W.genericY} : Set W.FunctionField) := by
    have hr : aeval W.genericX r ∈ Algebra.adjoin R ({W.genericX} : Set W.FunctionField) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨r, rfl⟩
    rw [algebraMap_eq_aeval_genericX]
    exact Algebra.adjoin_mono (by simp) hr
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  rw [map_add, algebraMap_smul_eq_mul, algebraMap_smul_eq_mul, map_one, mul_one]
  refine add_mem (hgen p) (mul_mem (hgen q) ?_)
  rw [← genericY_def]
  exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
section IsElliptic
variable [Nontrivial R] [W.IsElliptic]
theorem nonsingular_genericX_genericY :
    (W⁄W.FunctionField).toAffine.Nonsingular W.genericX W.genericY := by
  exact equation_iff_nonsingular.mp (equation_genericX_genericY W)
noncomputable def genericPoint : (W⁄W.FunctionField).toAffine.Point :=
  .some _ _ (nonsingular_genericX_genericY W)
theorem genericPoint_eq_some : genericPoint W =
    .some (genericX W) (genericY W) (nonsingular_genericX_genericY W) := (rfl)
@[simp]
theorem xCoord_genericPoint : Point.xCoord (genericPoint W) = genericX W :=
  Point.xCoord_some _
@[simp]
theorem yCoord_genericPoint : Point.yCoord (genericPoint W) = genericY W :=
  Point.yCoord_some _
end IsElliptic
section Field
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
theorem transcendental_genericX : Transcendental F (genericX W) := by
  rw [genericX_eq_algebraMap]
  exact (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective F[X] W.FunctionField)).2 (Polynomial.transcendental_X F)
theorem algebraMap_mk_C_C (c : F) :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C c))) =
      algebraMap F W.FunctionField c := by
  rw [CoordinateRing.mk_C_eq_algebraMap, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F F[X] W.CoordinateRing,
    ← IsScalarTower.algebraMap_apply F W.CoordinateRing W.FunctionField]
@[simp]
theorem algebraMap_XClass (x : F) :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x) =
      genericX W - algebraMap F W.FunctionField x := by
  rw [CoordinateRing.XClass, C_sub, map_sub, map_sub, ← genericX_def, algebraMap_mk_C_C]
@[simp]
theorem algebraMap_YClass (y : F) :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (C y)) =
      genericY W - algebraMap F W.FunctionField y := by
  rw [CoordinateRing.YClass, map_sub, map_sub, ← genericY_def, algebraMap_mk_C_C]
theorem genericX_ne_algebraMap (x₁ : F) : genericX W ≠ algebraMap F W.FunctionField x₁ :=
  fun hc ↦ transcendental_genericX W (hc ▸ isAlgebraic_algebraMap _)
private lemma mk_polynomialY_ne_zero [W.IsElliptic] :
    WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomialY ≠ 0 :=
  AdjoinRoot.mk_ne_zero_of_natDegree_lt monic_polynomial
    (polynomialY_ne_zero W.isUnit_Δ.ne_zero) <| by
    rw [natDegree_polynomial, WeierstrassCurve.Affine.polynomialY]
    have : (Polynomial.C (Polynomial.C (2 : F)) * (Y : F[X][Y])).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans
        (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])
    exact Nat.lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (by rw [Polynomial.natDegree_C]; omega)
@[simp]
theorem evalEval_polynomialY_genericX_genericY_ne_zero [W.IsElliptic] :
    (W⁄W.FunctionField).toAffine.polynomialY.evalEval (genericX W) (genericY W) ≠ 0 := by
  have h := evalEval_genericX_genericY W W.polynomialY
  rw [← WeierstrassCurve.Affine.map_polynomialY] at h
  have h' :
      (W⁄W.FunctionField).toAffine.polynomialY.evalEval (genericX W) (genericY W) =
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W W.polynomialY) := by
    simpa only [WeierstrassCurve.baseChange] using h
  rw [h']
  exact fun hz => mk_polynomialY_ne_zero W
    ((IsFractionRing.injective W.CoordinateRing W.FunctionField).eq_iff.mp
      (hz.trans (map_zero _).symm))
theorem map_genericPoint_injective [W.IsElliptic] {Ω : Type*} [Field Ω] [Algebra F Ω]
    [DecidableEq Ω] :
    Function.Injective fun σ : W.FunctionField →ₐ[F] Ω ↦ Point.map σ (genericPoint W) := by
  intro σ τ h
  have hx : σ (genericX W) = τ (genericX W) := by
    simpa only [Point.xCoord_map, xCoord_genericPoint] using congrArg Point.xCoord h
  have hy : σ (genericY W) = τ (genericY W) := by
    simpa only [Point.yCoord_map, yCoord_genericPoint] using congrArg Point.yCoord h
  apply AlgHom.toRingHom_injective
  exact FunctionField.ringHom_ext (fun a ↦ by simp) hx hy
theorem eq_of_baseChange_eq_sub_map_genericPoint [W.IsElliptic] [DecidableEq F] {Ω : Type*}
    [Field Ω] [Algebra F Ω] [DecidableEq Ω] {ι : Type*} (e : ι → (W.FunctionField →ₐ[F] Ω))
    (σ₀ : W.FunctionField →ₐ[F] Ω) {f : ι → (W⁄F).toAffine.Point}
    (hf : ∀ i, Point.baseChange (W' := W) F Ω (f i) =
      Point.map (e i) (genericPoint W) - Point.map σ₀ (genericPoint W))
    {i j : ι} (h : f i = f j) : e i = e j := by
  have h2 : Point.map (e i) (genericPoint W) - Point.map σ₀ (genericPoint W) =
      Point.map (e j) (genericPoint W) - Point.map σ₀ (genericPoint W) := by
    rw [← hf i, ← hf j, h]
  exact map_genericPoint_injective W (sub_left_inj.1 h2)
end Field
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.Basis
section
section
open Polynomial
namespace WeierstrassCurve.Affine.CoordinateRing
variable {R : Type*} [CommRing R] (W : Affine R)
protected noncomputable def basisMonomials : Module.Basis (ℕ × Fin 2) R W.CoordinateRing :=
  (Polynomial.basisMonomials R).smulTower (CoordinateRing.basis W)
@[simp]
theorem basisMonomials_apply (i : ℕ) (j : Fin 2) :
    CoordinateRing.basisMonomials W (i, j) =
      AdjoinRoot.of W.polynomial X ^ i * AdjoinRoot.root W.polynomial ^ (j : ℕ) := by
  simp only [CoordinateRing.basisMonomials, Module.Basis.smulTower_apply, coe_basisMonomials,
    ← X_pow_eq_monomial, basis_apply, AdjoinRoot.powerBasis'_gen, smul, map_pow, AdjoinRoot.mk_C]
end WeierstrassCurve.Affine.CoordinateRing
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ScalarExtension
section
section
open Polynomial
open scoped TensorProduct
section
namespace TauCeti
end TauCeti
open TauCeti
open WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing
variable {R S : Type*} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve.Affine R) (f : R →+* S)
noncomputable def WeierstrassCurve.Affine.CoordinateRing.mapLinear :
    let _ : Module R[X] (W.map f).CoordinateRing :=
      Module.compHom (W.map f).CoordinateRing (Polynomial.mapRingHom f)
    W.CoordinateRing →ₗ[R[X]] (W.map f).CoordinateRing := by
  letI : Module R[X] (W.map f).CoordinateRing :=
    Module.compHom (W.map f).CoordinateRing (Polynomial.mapRingHom f)
  exact
    { toFun := map W f
      map_add' := map_add _
      map_smul' := fun p z ↦ CoordinateRing.map_smul f p z }
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.mapLinear_apply
    (z : W.CoordinateRing) : mapLinear W f z = map W f z := by
  unfold mapLinear
  rfl
private theorem TauCeti.mapScalarTower :
    @IsScalarTower R[X] S[X] (W.map f).CoordinateRing
      (Polynomial.mapRingHom f).toAlgebra.toSMul inferInstance
      ((Module.compHom (W.map f).CoordinateRing (Polynomial.mapRingHom f)).toDistribMulAction
        |>.toMulAction.toSemigroupAction.toSMul) := by
  algebraize [Polynomial.mapRingHom f]
  exact IsScalarTower.of_compHom R[X] S[X] (W.map f).CoordinateRing
theorem WeierstrassCurve.Affine.CoordinateRing.isBaseChange_mapLinear :
    @IsBaseChange R[X] W.CoordinateRing (W.map f).CoordinateRing S[X]
      inferInstance inferInstance inferInstance inferInstance
      (Polynomial.mapRingHom f).toAlgebra inferInstance
      (Module.compHom (W.map f).CoordinateRing (Polynomial.mapRingHom f)) inferInstance
      (by exact mapScalarTower W f)
      (mapLinear W f) := by
  algebraize [Polynomial.mapRingHom f]
  let bₜ :=
    (TensorProduct.isBaseChange R[X] W.CoordinateRing S[X]).basis (CoordinateRing.basis W)
  let e : S[X] ⊗[R[X]] W.CoordinateRing ≃ₗ[S[X]] (W.map f).CoordinateRing :=
    bₜ.equiv (CoordinateRing.basis (W.map f)) (Equiv.refl (Fin 2))
  refine @IsBaseChange.of_equiv R[X] W.CoordinateRing (W.map f).CoordinateRing S[X]
    inferInstance inferInstance inferInstance inferInstance (Polynomial.mapRingHom f).toAlgebra
    inferInstance (Module.compHom (W.map f).CoordinateRing (Polynomial.mapRingHom f))
    inferInstance (mapScalarTower W f) (mapLinear W f) e ?_
  intro z
  let : Module R[X] (W.map f).CoordinateRing :=
    Module.compHom (W.map f).CoordinateRing (Polynomial.mapRingHom f)
  let g : W.CoordinateRing →ₗ[R[X]] (W.map f).CoordinateRing :=
    { toFun := fun x ↦ e (1 ⊗ₜ x)
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun p x ↦ by
        rw [TensorProduct.tmul_smul, ← smul_one_smul S[X] p, map_smul, RingHom.id_apply,
          (mapScalarTower W f).smul_assoc, one_smul] }
  have hg : ∀ x, g x = e (1 ⊗ₜ x) := fun _ ↦ rfl
  rw [← hg]
  refine LinearMap.congr_fun ((CoordinateRing.basis W).ext fun i ↦ ?_) z
  have hb : e (bₜ i) = CoordinateRing.basis (W.map f) i := by simp [e]
  rw [hg, ← TensorProduct.mk_apply,
    ← IsBaseChange.basis_apply (CoordinateRing.basis W)
      (TensorProduct.isBaseChange R[X] W.CoordinateRing S[X]) i, hb]
  fin_cases i <;> simp [basis_one, map_mk, -AdjoinRoot.mk_X]
@[simp]
theorem WeierstrassCurve.Affine.CoordinateRing.map_basisMonomials (i : ℕ × Fin 2) :
    map W f (CoordinateRing.basisMonomials W i) = CoordinateRing.basisMonomials (W.map f) i := by
  obtain ⟨i, j⟩ := i
  simp [map_of_X, map_root]
theorem WeierstrassCurve.Affine.CoordinateRing.linearIndependent_map {ι : Type*}
    (hf : f.Flat) {v : ι → W.CoordinateRing} (hv : LinearIndependent R v) :
    LinearIndependent S (map W f ∘ v) := by
  algebraize [f]
  let e : S ⊗[R] W.CoordinateRing ≃ₗ[S] (W.map f).CoordinateRing :=
    (Algebra.TensorProduct.basis S (CoordinateRing.basisMonomials W)).equiv
      (CoordinateRing.basisMonomials (W.map f)) (Equiv.refl _)
  have he (z : W.CoordinateRing) : e (1 ⊗ₜ z) = map W f z := by
    obtain ⟨c, rfl⟩ := (CoordinateRing.basisMonomials W).repr.symm.surjective z
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, TensorProduct.tmul_add, hc, hd]
    | single j a =>
      rw [Module.Basis.repr_symm_single, TensorProduct.tmul_smul, ← algebraMap_smul S a,
        map_smul, ← Algebra.TensorProduct.basis_apply, Module.Basis.equiv_apply,
        Equiv.refl_apply, Algebra.smul_def, Algebra.smul_def a, map_mul, map_algebraMap,
        map_basisMonomials, RingHom.algebraMap_toAlgebra]
  have h := (Module.Flat.linearIndependent_one_tmul (S := S) hv).map' e.toLinearMap e.ker
  have hc : (map W f ∘ v) = e ∘ fun x ↦ 1 ⊗ₜ[R] v x := by
    ext i
    simp [he]
  rw [hc]
  exact h
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
section
section
open Polynomial
open scoped Polynomial.Bivariate
open scoped RatFunc nonZeroDivisors
namespace WeierstrassCurve.Affine
variable {F K L : Type*} [Field F] [Field K] [Field L]
namespace FunctionField
variable (W : WeierstrassCurve.Affine F) (f : F →+* K)
private theorem injectiveComposition {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (g : A →+* B) (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (f.comp g) :=
  fun _ _ h => hg (hf h)
private theorem algebraMap_comp_map_injective : Function.Injective
    ((algebraMap (W.map f).CoordinateRing (W.map f).FunctionField).comp
      (CoordinateRing.map W f)) :=
  injectiveComposition _ _ (IsFractionRing.injective (W.map f).CoordinateRing (W.map f).FunctionField)
    (CoordinateRing.map_injective f.injective)
noncomputable def map : W.FunctionField →+* (W.map f).FunctionField :=
  IsFractionRing.lift (algebraMap_comp_map_injective W f)
@[simp]
theorem map_algebraMap_coordinateRing (z : W.CoordinateRing) :
    map W f (algebraMap W.CoordinateRing W.FunctionField z) =
      algebraMap (W.map f).CoordinateRing (W.map f).FunctionField (CoordinateRing.map W f z) :=
  IsFractionRing.lift_algebraMap (algebraMap_comp_map_injective W f) z
@[simp]
theorem map_algebraMap (a : F) :
    map W f (algebraMap F W.FunctionField a) =
      algebraMap K (W.map f).FunctionField (f a) := by
  rw [IsScalarTower.algebraMap_apply F W.CoordinateRing W.FunctionField,
    map_algebraMap_coordinateRing, CoordinateRing.map_algebraMap,
    ← IsScalarTower.algebraMap_apply]
theorem map_comp_algebraMap :
    (map W f).comp (algebraMap F W.FunctionField) =
      (algebraMap K (W.map f).FunctionField).comp f :=
  RingHom.ext <| map_algebraMap W f
@[simp]
theorem map_genericX : map W f W.genericX = (W.map f).genericX := by
  rw [genericX_def, genericX_def, map_algebraMap_coordinateRing]
  exact congr_arg _ (CoordinateRing.map_of_X W f)
@[simp]
theorem map_genericY : map W f W.genericY = (W.map f).genericY := by
  rw [genericY_def, genericY_def, map_algebraMap_coordinateRing]
  exact congr_arg _ (CoordinateRing.map_root W f)
@[simp]
theorem map_algebraMap_X :
    map W f (algebraMap F[X] W.FunctionField X) = algebraMap K[X] (W.map f).FunctionField X := by
  rw [← genericX_eq_algebraMap, map_genericX, genericX_eq_algebraMap]
@[simp]
theorem map_algebraMap_ratFunc (z : RatFunc F) :
    map W f (algebraMap (RatFunc F) W.FunctionField z) =
      algebraMap (RatFunc K) (W.map f).FunctionField
        (RatFunc.mapRingHom (Polynomial.mapRingHom f)
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ f.injective)) z) := by
  have hpoly (p : F[X]) : map W f (algebraMap F[X] W.FunctionField p) =
      algebraMap K[X] (W.map f).FunctionField (p.map f) := by
    have hcoord := CoordinateRing.map_smul f p (1 : W.CoordinateRing)
    simp only [Algebra.smul_def, mul_one, map_one] at hcoord
    rw [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
      map_algebraMap_coordinateRing,
      IsScalarTower.algebraMap_apply K[X] (W.map f).CoordinateRing (W.map f).FunctionField]
    exact congrArg (algebraMap (W.map f).CoordinateRing (W.map f).FunctionField) hcoord
  induction z using RatFunc.induction_on with
  | f p q _ =>
    rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply, hpoly, Polynomial.coe_mapRingHom]
@[simp]
theorem map_id : map W (RingHom.id F) = RingHom.id W.FunctionField :=
  IsFractionRing.ringHom_ext (A := W.CoordinateRing) fun z ↦ by
    rw [map_algebraMap_coordinateRing, CoordinateRing.map_id]
    rfl
theorem map_comp_map (g : K →+* L) :
    (map (W.map f) g).comp (map W f) = map W (g.comp f) :=
  IsFractionRing.ringHom_ext (A := W.CoordinateRing) fun z ↦ by
    rw [RingHom.comp_apply, map_algebraMap_coordinateRing, map_algebraMap_coordinateRing]
    rw [← RingHom.comp_apply (CoordinateRing.map (W.map f) g), CoordinateRing.map_comp_map]
    exact (map_algebraMap_coordinateRing W (g.comp f) z).symm
@[simp]
theorem map_map (g : K →+* L) (z : W.FunctionField) :
    map (W.map f) g (map W f z) = map W (g.comp f) z :=
  RingHom.congr_fun (map_comp_map W f g) z
theorem linearIndependent_map {ι : Type*} {v : ι → W.FunctionField}
    (hv : LinearIndependent F v) : LinearIndependent K (map W f ∘ v) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples W.CoordinateRing⁰ s v
  choose a ha using hd
  have hd0 : algebraMap W.CoordinateRing W.FunctionField d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have hav : LinearIndependent F fun j : s ↦ a j j.2 := by
    refine LinearIndependent.of_comp
      (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).toLinearMap ?_
    have : (fun j : s ↦ algebraMap W.CoordinateRing W.FunctionField (a j j.2)) =
        fun j : s ↦ algebraMap W.CoordinateRing W.FunctionField d * v j := by
      ext j
      rw [ha j j.2, Algebra.smul_def]
    simp only [Function.comp_def, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', this]
    exact (hv.comp _ Subtype.val_injective).map' (LinearMap.mulLeft F _)
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hd0))
  have hrel : ∑ j : s, g j • CoordinateRing.map W f (a j j.2) = 0 := by
    apply FaithfulSMul.algebraMap_injective (W.map f).CoordinateRing (W.map f).FunctionField
    have := congrArg (map W f (algebraMap W.CoordinateRing W.FunctionField d) * ·) hg
    simp only [mul_zero, Finset.mul_sum] at this
    rw [map_zero, map_sum, ← this, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, ← map_algebraMap_coordinateRing, ha j j.2, Algebra.smul_def,
      map_mul, Function.comp_apply, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    ring
  have hf : f.Flat := by
    algebraize [f]
    exact inferInstanceAs (Module.Flat F K)
  exact Fintype.linearIndependent_iff.1 (CoordinateRing.linearIndependent_map W f hf hav) _ hrel
    ⟨i, hi⟩
variable (W₂ : WeierstrassCurve.Affine F)
theorem map_map_algebraMap :
    (W₂.map (algebraMap F W.FunctionField)).map (map W f) =
      (W₂.map f).map (algebraMap K (W.map f).FunctionField) :=
  congrArg (fun g : F →+* (W.map f).FunctionField ↦ W₂.map g) (map_comp_algebraMap W f)
end FunctionField
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
section
section
open Polynomial
open scoped Polynomial.Bivariate
namespace TauCeti
open WeierstrassCurve.Affine
variable {F : Type*} [Field F]
abbrev CoordinatePullback (W₁ W₂ : WeierstrassCurve.Affine F) : Type _ :=
  W₂.CoordinateRing →ₐ[F] W₁.FunctionField
namespace CoordinatePullback
def MapsInfinity {W₁ W₂ : WeierstrassCurve.Affine F}
    (pullback : CoordinatePullback W₁ W₂) : Prop :=
  letI := pullback.toRingHom.toAlgebra
  ∀ x : W₁.CoordinateRing,
    algebraMap W₁.CoordinateRing W₁.FunctionField x ∈
      integralClosure W₂.CoordinateRing W₁.FunctionField
@[simp]
theorem mapsInfinity_iff {W₁ W₂ : WeierstrassCurve.Affine F}
    (pullback : CoordinatePullback W₁ W₂) :
    pullback.MapsInfinity ↔ ∀ x : W₁.CoordinateRing,
      @IsIntegral W₂.CoordinateRing W₁.FunctionField _ _ pullback.toRingHom.toAlgebra
        (algebraMap W₁.CoordinateRing W₁.FunctionField x) :=
  Iff.rfl
theorem mapsInfinity_of_pow {W₁ W₂ : WeierstrassCurve.Affine F}
    (pullback : CoordinatePullback W₁ W₂) {n : ℕ} (hn : 0 < n)
    (h : ∀ z : W₁.CoordinateRing, ∃ w : W₂.CoordinateRing,
      pullback w = algebraMap W₁.CoordinateRing W₁.FunctionField z ^ n) :
    pullback.MapsInfinity := by
  rw [mapsInfinity_iff]
  let _ := pullback.toRingHom.toAlgebra
  intro z
  obtain ⟨w, hw⟩ := h z
  refine IsIntegral.of_pow hn ?_
  rw [← hw]
  rw [← AlgHom.coe_toRingHom, ← RingHom.algebraMap_toAlgebra pullback.toRingHom]
  exact isIntegral_algebraMap
noncomputable def id (W : WeierstrassCurve.Affine F) : CoordinatePullback W W :=
  IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField
@[simp]
theorem id_apply (W : WeierstrassCurve.Affine F) (x : W.CoordinateRing) :
    id W x = algebraMap W.CoordinateRing W.FunctionField x := by
  unfold id
  exact IsScalarTower.toAlgHom_apply F W.CoordinateRing W.FunctionField x
@[simp]
theorem mapsInfinity_id (W : WeierstrassCurve.Affine F) :
    ∀ x : W.CoordinateRing,
      @IsIntegral W.CoordinateRing W.FunctionField _ _ (id W).toRingHom.toAlgebra
        (algebraMap W.CoordinateRing W.FunctionField x) := by
  have h : (id W).toRingHom.toAlgebra =
      (inferInstance : Algebra W.CoordinateRing W.FunctionField) := by
    apply Algebra.algebra_ext
    intro x
    rw [RingHom.algebraMap_toAlgebra]
    exact id_apply W x
  rw [h]
  exact fun _ ↦ isIntegral_algebraMap
end CoordinatePullback
structure Isogeny (W₁ W₂ : WeierstrassCurve.Affine F) where
  pullback : CoordinatePullback W₁ W₂
  mapsInfinity : pullback.MapsInfinity
namespace Isogeny
theorem ext {U V : WeierstrassCurve.Affine F} {a b : Isogeny U V}
    (h : a.pullback = b.pullback) : a = b := by
  cases a with
  | mk x hx =>
    cases b with
    | mk y hy =>
      change x = y at h
      subst y
      rfl
theorem eq_of_pullback_coords
    {U V V' : WeierstrassCurve.Affine F} (e : V = V')
    (φ : Isogeny U V) (ψ : Isogeny U V')
    (hx : φ.pullback (AdjoinRoot.of V.polynomial X) =
      ψ.pullback (AdjoinRoot.of V'.polynomial X))
    (hy : φ.pullback (AdjoinRoot.root V.polynomial) =
      ψ.pullback (AdjoinRoot.root V'.polynomial)) :
    (e ▸ φ) = ψ := by
  subst V'
  exact Isogeny.ext (CoordinateRing.algHom_ext hx hy)
noncomputable def id (W : WeierstrassCurve.Affine F) : Isogeny W W where
  pullback := CoordinatePullback.id W
  mapsInfinity := (CoordinatePullback.mapsInfinity_iff _).2
    (CoordinatePullback.mapsInfinity_id W)
@[simp]
theorem id_pullback (W : WeierstrassCurve.Affine F) : (id W).pullback = CoordinatePullback.id W :=
  (rfl)
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Denominator
section
section
open IsFractionRing
namespace WeierstrassCurve
section Descent
variable {R : Type*} [CommRing R] [NoZeroDivisors R]
private lemma not_isRelPrime_of_cleared_equation
    {q u γ e α c A B : R} (hq : Prime q)
    (hu : ¬q ∣ u) (hα : ¬q ∣ α) (h : γ ^ 2 * (q * u) ^ 3 + A * (q * u) ^ 2 * e
      + B * (q * u) ^ 3 * e = e ^ 2 * (α ^ 3 + q * c)) : ¬IsRelPrime γ e := by
  have hS : ¬q ∣ α ^ 3 + q * c := fun hd ↦
    hα <| hq.dvd_of_dvd_pow <| (dvd_add_left (dvd_mul_right q c)).mp hd
  have hdvd : q ∣ e ^ 2 * (α ^ 3 + q * c) := h ▸
    ⟨γ ^ 2 * (q ^ 2 * u ^ 3) + A * (q * u ^ 2) * e + B * (q ^ 2 * u ^ 3) * e, by ring⟩
  obtain ⟨e₁, he₁⟩ : q ∣ e := hq.dvd_of_dvd_pow ((hq.dvd_or_dvd hdvd).resolve_right hS)
  have h₂ : q * (γ ^ 2 * u ^ 3 + A * u ^ 2 * e₁ + B * q * u ^ 3 * e₁) =
      e₁ ^ 2 * (α ^ 3 + q * c) := by
    rw [he₁] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) (by linear_combination h)
  obtain ⟨e₂, he₂⟩ : q ∣ e₁ :=
    hq.dvd_of_dvd_pow <| (hq.dvd_or_dvd ⟨_, h₂.symm⟩).resolve_right hS
  have h₃ : γ ^ 2 * u ^ 3 + q * (A * u ^ 2 * e₂ + B * q * u ^ 3 * e₂) =
      q * (e₂ ^ 2 * (α ^ 3 + q * c)) := by
    rw [he₂] at h₂
    exact mul_left_cancel₀ hq.ne_zero (by linear_combination h₂)
  have hγ : q ∣ γ := hq.dvd_of_dvd_pow <| (hq.dvd_or_dvd (a := γ ^ 2) (b := u ^ 3)
    ⟨e₂ ^ 2 * (α ^ 3 + q * c) - (A * u ^ 2 * e₂ + B * q * u ^ 3 * e₂),
      by linear_combination h₃⟩).resolve_right fun hd ↦ hu (hq.dvd_of_dvd_pow hd)
  exact fun hrel ↦ hq.not_isUnit (hrel hγ ⟨q * e₂, by rw [he₁, he₂]⟩)
end Descent
section
variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve R) {x y : K} {q : R}
private lemma num_den_equation
    (h : (W.baseChange K).toAffine.Equation x y) :
    num R y ^ 2 * (den R x : R) ^ 3 + W.a₁ * num R x * num R y * (den R x : R) ^ 2 * (den R y : R)
        + W.a₃ * num R y * (den R x : R) ^ 3 * (den R y : R) =
      (den R y : R) ^ 2 * (num R x ^ 3 + W.a₂ * num R x ^ 2 * (den R x : R)
        + W.a₄ * num R x * (den R x : R) ^ 2 + W.a₆ * (den R x : R) ^ 3) := by
  have hd := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) (den R x).2
  have he := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) (den R y).2
  apply IsFractionRing.injective R K
  rw [Affine.equation_iff, ← mk'_num_den' R x, ← mk'_num_den' R y] at h
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h
  push_cast
  field_simp at h ⊢
  linear_combination h
theorem sq_dvd_den_of_prime_of_dvd
    (h : (W.baseChange K).toAffine.Equation x y) (hq : Prime q)
    (hqd : q ∣ (den R x : R)) : q ^ 2 ∣ (den R x : R) := by
  by_contra hq2
  obtain ⟨u, hu⟩ := hqd
  have key := W.num_den_equation h
  rw [hu] at key
  set α := num R x
  set γ := num R y
  set e := (den R y : R)
  have hu' : ¬q ∣ u := fun ⟨v, hv⟩ ↦ hq2 ⟨v, by rw [hu, hv]; ring⟩
  have hα : ¬q ∣ α := fun hd ↦ hq.not_isUnit (num_den_reduced R x hd ⟨u, hu⟩)
  have hcl : γ ^ 2 * (q * u) ^ 3 + W.a₁ * α * γ * (q * u) ^ 2 * e
      + W.a₃ * γ * (q * u) ^ 3 * e = e ^ 2 * (α ^ 3 +
        q * (W.a₂ * α ^ 2 * u + W.a₄ * α * u ^ 2 * q + W.a₆ * u ^ 3 * q ^ 2)) := by
    linear_combination key
  exact not_isRelPrime_of_cleared_equation hq hu' hα hcl (num_den_reduced R y)
theorem isUnit_den_of_dvd_squarefree
    (h : (W.baseChange K).toAffine.Equation x y) {m : R}
    (hsf : Squarefree m) (hdvd : (den R x : R) ∣ m) : IsUnit (den R x : R) := by
  by_contra hnu
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (nonZeroDivisors.coe_ne_zero _)
  exact hq.not_isUnit <| hsf q <| (sq q ▸ W.sq_dvd_den_of_prime_of_dvd h hq.prime hqd).trans hdvd
theorem not_prime_den (h : (W.baseChange K).toAffine.Equation x y) :
    ¬Prime (den R x : R) := fun hp ↦
  hp.not_isUnit <| hp.irreducible.squarefree _ <| by
    simpa [sq] using W.sq_dvd_den_of_prime_of_dvd h hp dvd_rfl
end
theorem den_eq_one_of_dvd_squarefree
    {W : WeierstrassCurve ℤ} {x y : ℚ}
    (h : (W.baseChange ℚ).toAffine.Equation x y) {m : ℕ} (hsf : Squarefree m)
    (hdvd : x.den ∣ m) : x.den = 1 := by
  rw [← Rat.isFractionRingDen x]
  refine Int.isUnit_iff_natAbs_eq.mp <|
    W.isUnit_den_of_dvd_squarefree h (Int.squarefree_natCast.mpr hsf) ?_
  rwa [← Int.natAbs_dvd, Rat.isFractionRingDen x, Int.natCast_dvd_natCast]
end WeierstrassCurve
end
end

-- TauCeti.RingTheory.Polynomial.IsIntegral
section
section
open Polynomial
theorem IsIntegral.of_sq_add_mul_add_eq_zero {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {b c y : A} (hb : IsIntegral R b) (hc : IsIntegral R c)
    (h : y ^ 2 + b * y + c = 0) : IsIntegral R y := by
  nontriviality A
  have hdeg : (X ^ 2 + (C b * X + C c) : A[X]).natDegree = 2 := by compute_degree!
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := X ^ 2 + (C b * X + C c))
    (monic_X_pow_add (by compute_degree!)) (by omega) ?_ ?_
  · have : Polynomial.eval y (X ^ 2 + (C b * X + C c) : A[X]) = 0 := by
      simpa only [eval_add, eval_pow, eval_X, eval_mul, eval_C, add_assoc] using h
    rw [this]
    exact isIntegral_zero
  · intro i
    match i with
    | 0 => simpa using hc
    | 1 => simpa using hb
    | 2 => simpa using (isIntegral_one : IsIntegral R (1 : A))
    | (n + 3) => simpa using (isIntegral_zero : IsIntegral R (0 : A))
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Integrality
section
section
open Polynomial IsFractionRing
section
namespace TauCeti
end TauCeti
open TauCeti
section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
theorem WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x
    {A : Type*} [CommRing A] [Algebra R A] {x y : A}
    (h : (W.baseChange A).toAffine.Equation x y) (hx : IsIntegral R x) : IsIntegral R y := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
  refine IsIntegral.of_sq_add_mul_add_eq_zero
    (b := algebraMap R A W.a₁ * x + algebraMap R A W.a₃)
    (c := -(x ^ 3 + algebraMap R A W.a₂ * x ^ 2 + algebraMap R A W.a₄ * x + algebraMap R A W.a₆))
    ((isIntegral_algebraMap.mul hx).add isIntegral_algebraMap)
    ((((hx.pow 3).add (isIntegral_algebraMap.mul (hx.pow 2))).add
      (isIntegral_algebraMap.mul hx)).add isIntegral_algebraMap).neg ?_
  linear_combination h
section FractionField
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {x y : K}
section UniqueFactorization
variable [IsDomain R] [UniqueFactorizationMonoid R]
theorem WeierstrassCurve.isInteger_x_of_equation_of_is_root_of_squarefree_leadingCoeff
    (h : (W.baseChange K).toAffine.Equation x y) {f : R[X]} (hroot : aeval x f = 0)
    (hsf : Squarefree f.leadingCoeff) : IsLocalization.IsInteger R x :=
  isInteger_of_isUnit_den <|
    WeierstrassCurve.isUnit_den_of_dvd_squarefree W h hsf (den_dvd_of_is_root hroot)
end UniqueFactorization
end FractionField
section IntegrallyClosedIn
variable {K : Type*} [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K] {x y : K}
theorem WeierstrassCurve.isInteger_y_of_equation_of_isInteger_x
    (h : (W.baseChange K).toAffine.Equation x y)
    (hx : IsLocalization.IsInteger R x) : IsLocalization.IsInteger R y := by
  obtain ⟨x₀, hx₀⟩ := hx
  exact RingHom.mem_rangeS.mpr (IsIntegrallyClosedIn.isIntegral_iff.mp
    (WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x W h (hx₀ ▸ isIntegral_algebraMap)))
end IntegrallyClosedIn
end
end
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K]
variable (W : WeierstrassCurve R) {x y : K}
theorem isInteger_eight_mul_y_of_evalEval_polynomialY_eq_zero
    (hy : (W.baseChange K).toAffine.polynomialY.evalEval x y = 0)
    (hx : IsLocalization.IsInteger R (4 * x)) : IsLocalization.IsInteger R (8 * y) := by
  rw [WeierstrassCurve.Affine.evalEval_polynomialY] at hy
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₃] at hy
  obtain ⟨c, hc⟩ := hx
  refine ⟨-(W.a₁ * c + 4 * W.a₃), ?_⟩
  simp only [map_neg, map_add, map_mul, map_ofNat, hc]
  linear_combination (-4) * hy
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MapsInfinity
section
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
namespace CoordinatePullback
theorem mapsInfinity_iff_isIntegralElem_genericX (p : CoordinatePullback W₁ W₂) :
    p.MapsInfinity ↔ RingHom.IsIntegralElem p.toRingHom W₁.genericX := by
  refine ⟨fun h => ?_, fun hx => ?_⟩
  · have hgen := (mapsInfinity_iff p).1 h (CoordinateRing.mk W₁ (C X))
    rwa [← W₁.genericX_def] at hgen
  rw [mapsInfinity_iff]
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := p.toRingHom.toAlgebra
  have halg : ∀ x : F, algebraMap F W₁.FunctionField x =
      algebraMap W₂.CoordinateRing W₁.FunctionField (algebraMap F W₂.CoordinateRing x) :=
    fun x ↦ (p.commutes x).symm
  have hmap : (algebraMap W₂.CoordinateRing W₁.FunctionField).comp
      (algebraMap F W₂.CoordinateRing) = algebraMap F W₁.FunctionField := by
    ext x; exact (halg x).symm
  have hgx : IsIntegral W₂.CoordinateRing W₁.genericX := hx
  have hgy : IsIntegral W₂.CoordinateRing W₁.genericY :=
    WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x
      (W₁.map (algebraMap F W₂.CoordinateRing))
      (by
        simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hmap]
          using W₁.equation_genericX_genericY) hgx
  have hG : ∀ x ∈ Set.range (algebraMap F W₁.FunctionField) ∪
      ({W₁.genericX, W₁.genericY} : Set W₁.FunctionField),
      IsIntegral W₂.CoordinateRing x := by
    rintro x (⟨r, rfl⟩ | (rfl | rfl))
    · rw [halg r]; exact isIntegral_algebraMap
    · exact hgx
    · exact hgy
  intro z
  have hmem := W₁.algebraMap_mem_adjoin_genericX_genericY z
  rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure] at hmem
  exact IsIntegral.of_mem_closure'' _ hG _ hmem
end CoordinatePullback
end TauCeti
end
end
