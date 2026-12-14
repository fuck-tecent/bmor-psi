import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Nat.EvenOddRec
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.DvdSequence
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.RingTheory.Derivation.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T26

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Authors include Chris Birkbeck, The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
section
section
open scoped Pointwise
namespace TauCeti
namespace Place
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [Algebra.IsIntegral F F']
def IsSplitCompletely (P : Place k F) : Prop :=
  FiniteDimensional F F' ∧
    {P' : Place k' F' | P'.restrict k F = P}.ncard = Module.finrank F F'
theorem isSplitCompletely_iff (P : Place k F) :
    P.IsSplitCompletely (k' := k') (F' := F') ↔
      FiniteDimensional F F' ∧
        {P' : Place k' F' | P'.restrict k F = P}.ncard = Module.finrank F F' :=
  Iff.rfl
variable [FiniteDimensional F F']
theorem isSplitCompletely_def (P : Place k F) :
    P.IsSplitCompletely (k' := k') (F' := F') ↔
      {P' : Place k' F' | P'.restrict k F = P}.ncard = Module.finrank F F' := by
  rw [IsSplitCompletely, and_iff_right]
  infer_instance
theorem not_isSplitCompletely_iff_ncard_lt (P : Place k F) :
    ¬P.IsSplitCompletely (k' := k') (F' := F') ↔
      {P' : Place k' F' | P'.restrict k F = P}.ncard < Module.finrank F F' := by
  rw [isSplitCompletely_def]
  have hle := ncard_setOf_restrict_eq_le_finrank (k' := k') (F' := F') k F P
  omega
private theorem IsSplitCompletely.ramificationIdx_eq_one_and_relativeDegree_eq_one
    {P : Place k F} (hP : P.IsSplitCompletely (k' := k') (F' := F'))
    {P' : Place k' F'} (hP' : P'.restrict k F = P) :
    ramificationIdx F P' = 1 ∧ relativeDegree k F P' = 1 := by
  classical
  let s := (finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset
  have hs : ∀ Q : Place k' F', Q ∈ s ↔ Q.restrict k F = P :=
    fun Q ↦ Set.Finite.mem_toFinset _
  have hcard : s.card = Module.finrank F F' := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_setOf_restrict_eq k F P)]
    exact (isSplitCompletely_def P).mp hP
  have hone : ∀ Q ∈ s, 1 ≤ ramificationIdx F Q * relativeDegree k F Q := fun Q _ ↦
    Nat.one_le_iff_ne_zero.mpr <| Nat.mul_ne_zero (ramificationIdx_pos F Q).ne'
      (Nat.one_le_iff_ne_zero.mp (one_le_relativeDegree k F Q))
  have hle := sum_ramificationIdx_mul_relativeDegree_le_finrank k F P s
    fun Q hQ ↦ (hs Q).mp hQ
  have hEqSum : ∑ _Q ∈ s, (1 : ℕ) =
      ∑ Q ∈ s, ramificationIdx F Q * relativeDegree k F Q := by
    apply Nat.le_antisymm
    · simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        Finset.card_nsmul_le_sum s
          (fun Q ↦ ramificationIdx F Q * relativeDegree k F Q) 1 hone
    · simpa only [Finset.sum_const, smul_eq_mul, mul_one, hcard] using hle
  have hterm := (Finset.sum_eq_sum_iff_of_le hone).mp hEqSum P' ((hs P').mpr hP')
  exact ⟨Nat.eq_one_of_mul_eq_one_right hterm.symm,
    Nat.eq_one_of_mul_eq_one_left hterm.symm⟩
theorem IsSplitCompletely.ramificationIdx_eq_one {P : Place k F}
    (hP : P.IsSplitCompletely (k' := k') (F' := F')) {P' : Place k' F'}
    (hP' : P'.restrict k F = P) :
    ramificationIdx F P' = 1 :=
  (hP.ramificationIdx_eq_one_and_relativeDegree_eq_one hP').1
theorem IsSplitCompletely.relativeDegree_eq_one {P : Place k F}
    (hP : P.IsSplitCompletely (k' := k') (F' := F')) {P' : Place k' F'}
    (hP' : P'.restrict k F = P) :
    relativeDegree k F P' = 1 :=
  (hP.ramificationIdx_eq_one_and_relativeDegree_eq_one hP').2
theorem IsSplitCompletely.bijective_algebraMap_residueField (P' : Place k' F')
    (hP : (P'.restrict k F).IsSplitCompletely (k' := k') (F' := F')) :
    Function.Bijective
      (algebraMap (P'.restrict k F).ResidueField P'.ResidueField) := by
  have hfinrank : Module.finrank (P'.restrict k F).ResidueField P'.ResidueField = 1 := by
    rw [← relativeDegree_def k F P']
    exact hP.relativeDegree_eq_one rfl
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfinrank
section FundamentalIdentity
variable [Algebra.IsIntegral k k'] [Algebra.IsSeparable F F']
theorem isSplitCompletely_iff_forall_ramificationIdx_eq_one_and_relativeDegree_eq_one
    (P : Place k F) :
    P.IsSplitCompletely (k' := k') (F' := F') ↔
      ∀ P' : Place k' F', P'.restrict k F = P →
      ramificationIdx F P' = 1 ∧ relativeDegree k F P' = 1 := by
  classical
  let s := (finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset
  have hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = P :=
    fun P' ↦ Set.Finite.mem_toFinset _
  have hsum := sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k F P hs
  constructor
  · intro hsplit P' hP'
    exact hsplit.ramificationIdx_eq_one_and_relativeDegree_eq_one hP'
  · intro htrivial
    rw [isSplitCompletely_def, Set.ncard_eq_toFinset_card _
      (finite_setOf_restrict_eq k F P)]
    calc
      s.card = ∑ _P' ∈ s, (1 : ℕ) := by simp
      _ = ∑ P' ∈ s, ramificationIdx F P' * relativeDegree k F P' :=
        Finset.sum_congr rfl fun P' hP' ↦ by
          obtain ⟨he, hf⟩ := htrivial P' ((hs P').mp hP')
          rw [he, hf]
      _ = Module.finrank F F' := hsum
end FundamentalIdentity
section Galois
variable [IsGalois F F']
theorem isSplitCompletely_iff_ramificationIdx_eq_one_and_relativeDegree_eq_one
    (P' : Place k F') :
    (P'.restrict k F).IsSplitCompletely (k' := k) (F' := F') ↔
      ramificationIdx F P' = 1 ∧ relativeDegree k F P' = 1 := by
  rw [isSplitCompletely_iff_forall_ramificationIdx_eq_one_and_relativeDegree_eq_one]
  refine ⟨fun h ↦ h P' rfl, fun h Q hQ ↦ ?_⟩
  rw [ramificationIdx_eq_of_restrict_eq hQ, relativeDegree_eq_of_restrict_eq hQ]
  exact h
theorem isSplitCompletely_iff_stabilizer_eq_bot (P' : Place k F') :
    (P'.restrict k F).IsSplitCompletely (k' := k) (F' := F') ↔
      MulAction.stabilizer (F' ≃ₐ[F] F') P' = ⊥ := by
  have hkey := ncard_mul_card_stabilizer_eq_finrank (F := F) P'
  have hpos : 0 < Module.finrank F F' := Module.finrank_pos
  constructor
  · intro hsplit
    rw [isSplitCompletely_def] at hsplit
    rw [hsplit] at hkey
    have hcard : Nat.card (MulAction.stabilizer (F' ≃ₐ[F] F') P') = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [mul_one]; exact hkey)
    exact Subgroup.card_eq_one.mp hcard
  · intro hstabilizer
    rw [hstabilizer] at hkey
    rw [isSplitCompletely_def]
    simpa using hkey
theorem isSplitCompletely_iff_decompositionSubgroup_eq_bot (P' : Place k F') :
    (P'.restrict k F).IsSplitCompletely (k' := k) (F' := F') ↔
      P'.integers.decompositionSubgroup F = ⊥ := by
  rw [isSplitCompletely_iff_stabilizer_eq_bot, stabilizer_eq_decompositionSubgroup]
end Galois
variable {L : Type*} [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [Algebra.IsIntegral F L]
theorem IsSplitCompletely.degree_eq_one {P : Place k F}
    (hsplit : P.IsSplitCompletely (k' := k) (F' := L)) (hP : P.degree = 1)
    {Q : Place k L} (hQ : Q.restrict k F = P) : Q.degree = 1 := by
  let instFiniteDimensional : FiniteDimensional F L := hsplit.1
  rw [degree_eq_degree_restrict_mul_relativeDegree k F Q, hQ, hP,
    hsplit.relativeDegree_eq_one hQ, mul_one]
end Place
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Unramified
section
section
namespace TauCeti
namespace Isogeny
open AlgebraicGeometry WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂) [Algebra W₂.FunctionField W₁.FunctionField]
  (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z)
  [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
theorem different_eq_zero :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    haveI := φ.isSeparable_functionField h
    Divisor.different F W₁.FunctionField W₂.isFunctionField = 0 := by
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  have := φ.isSeparable_functionField h
  have hzero : Divisor.degree (Divisor.different F W₁.FunctionField W₂.isFunctionField) = 0 := by
    have hg := hurwitz_genus_formula_geometricDegree (k := F) (k' := F)
      W₂.isFunctionField W₁.isFunctionField (isIntegrallyClosedIn_functionField W₂)
      (isIntegrallyClosedIn_functionField W₁)
    rw [genus_functionField, genus_functionField] at hg
    norm_num at hg
    omega
  exact (Divisor.eq_of_le_of_degree_eq W₁.isFunctionField
    (Divisor.zero_le_different F W₁.FunctionField W₂.isFunctionField)
    (by rw [map_zero, hzero])).symm
include φ h in
theorem ramificationIdx_eq_one (P' : Place F W₁.FunctionField) :
    Place.ramificationIdx W₂.FunctionField P' = 1 := by
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  have := φ.isSeparable_functionField h
  have hd := (Divisor.different_eq_zero_iff F W₁.FunctionField W₂.isFunctionField).mp
    (different_eq_zero φ h) P'
  have hle := Place.ramificationIdx_le_differentExponent_add_one F W₂.FunctionField P'
  have hpos := Place.ramificationIdx_pos W₂.FunctionField P'
  omega
theorem sum_relativeDegree_eq_degree (P : Place F W₂.FunctionField) :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := F) (F' := W₁.FunctionField) F
      W₂.FunctionField P).toFinset, Place.relativeDegree F W₂.FunctionField P' = φ.degree := by
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  have := φ.isSeparable_functionField h
  rw [φ.degree_eq_finrank h,
    ← Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable F W₂.FunctionField P
      fun P' ↦ (Place.finite_setOf_restrict_eq (k' := F) (F' := W₁.FunctionField) F
        W₂.FunctionField P).mem_toFinset]
  exact Finset.sum_congr rfl fun P' _ ↦ by rw [ramificationIdx_eq_one φ h P', one_mul]
include φ h in
theorem isSplitCompletely [IsSepClosed F] (P : Place F W₂.FunctionField) :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    P.IsSplitCompletely (k' := F) (F' := W₁.FunctionField) := by
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  have := φ.isSeparable_functionField h
  rw [Place.isSplitCompletely_iff_forall_ramificationIdx_eq_one_and_relativeDegree_eq_one]
  intro P' _
  have hd := (Divisor.different_eq_zero_iff F W₁.FunctionField W₂.isFunctionField).mp
    (different_eq_zero φ h) P'
  have := (P'.restrict F W₂.FunctionField).finiteDimensional_residueField W₂.isFunctionField
  let _ : IsSepClosed (P'.restrict F W₂.FunctionField).ResidueField :=
    Algebra.IsAlgebraic.isSepClosed (F := F)
      (E := (P'.restrict F W₂.FunctionField).ResidueField)
  exact ⟨ramificationIdx_eq_one φ h P',
    P'.relativeDegree_eq_one_of_isSepClosed_of_differentExponent_eq_zero F
      W₂.FunctionField hd⟩
theorem ncard_setOf_restrict_eq_degree [IsSepClosed F] (P : Place F W₂.FunctionField) :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    {P' : Place F W₁.FunctionField | P'.restrict F W₂.FunctionField = P}.ncard = φ.degree := by
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  rw [φ.degree_eq_finrank h, ← Place.isSplitCompletely_def]
  exact isSplitCompletely φ h P
end Isogeny
end TauCeti
end
end

-- TauCeti.NumberTheory.DedekindDomain.RelNorm
section
section
namespace Ideal
variable {A B : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  [Module.IsTorsionFree A B]
theorem eq_of_le_of_relNorm_eq {I J : Ideal B} (hIJ : I ≤ J)
    (hnorm : relNorm A I = relNorm A J) : I = J := by
  rcases eq_or_ne J 0 with rfl | hJne
  ·
    simpa [zero_eq_bot, le_bot_iff] using hIJ
  obtain ⟨C, hC⟩ := dvd_iff_le.mpr hIJ
  have hJnorm_ne : relNorm A J ≠ 0 := by
    rw [Ne, zero_eq_bot, relNorm_eq_bot_iff, ← zero_eq_bot]; exact hJne
  have hC1 : relNorm A C = 1 := by
    apply mul_left_cancel₀ hJnorm_ne
    rw [mul_one, ← map_mul (relNorm A), ← hC, hnorm]
  have hCtop : C = ⊤ := by
    have hle : (⊤ : Ideal A) ≤ comap (algebraMap A B) C := by
      rw [← one_eq_top, ← hC1]; exact relNorm_le_comap A C
    rw [eq_top_iff_one]
    have := hle (Submodule.mem_top (x := (1 : A)))
    rwa [mem_comap, map_one] at this
  rw [hC, hCtop, mul_top]
theorem dvd_relNorm_iff_exists_liesOver_dvd {p : Ideal A} [p.IsPrime] (hp : p ≠ ⊥)
    {I : Ideal B} :
    p ∣ relNorm A I ↔ ∃ P : p.primesOver B, (P : Ideal B) ∣ I := by
  by_cases hI : I = ⊥
  · subst I
    obtain ⟨P⟩ := (inferInstance : Nonempty (p.primesOver B))
    exact ⟨fun _ ↦ ⟨P, dvd_zero _⟩, fun _ ↦ by rw [relNorm_bot]; exact dvd_zero _⟩
  have hp_prime : Prime p := prime_of_isPrime hp inferInstance
  constructor
  · intro hpdvd
    rw [← Ideal.prod_normalizedFactors_eq_self hI, map_multiset_prod] at hpdvd
    obtain ⟨N, hNmem, hpN⟩ := hp_prime.exists_mem_multiset_dvd hpdvd
    obtain ⟨P, hPmem, rfl⟩ := Multiset.mem_map.mp hNmem
    have hPdata := (Ideal.mem_normalizedFactors_iff (A := B) hI).mp hPmem
    have hPprime : P.IsPrime := hPdata.1
    have hPdvd : P ∣ I := dvd_iff_le.mpr hPdata.2
    let _ : P.IsPrime := hPprime
    have hP0 : P ≠ ⊥ := ne_bot_of_le_ne_bot hI hPdata.2
    have hunder0 : P.under A ≠ ⊥ := by
      intro h
      have : P.LiesOver (⊥ : Ideal A) := h ▸ inferInstance
      exact hP0 (eq_bot_of_liesOver_bot A P)
    have hunder_prime : Prime (P.under A) := prime_of_isPrime hunder0 inferInstance
    obtain ⟨n, hn⟩ := exists_relNorm_eq_pow_of_isPrime P (P.under A)
    rw [hn] at hpN
    have hpunder : p ∣ P.under A := hp_prime.dvd_of_dvd_pow hpN
    have hpeq : p = P.under A := by
      rw [Prime.dvd_prime_iff_associated hp_prime hunder_prime, associated_iff_eq] at hpunder
      exact hpunder
    exact ⟨⟨P, hPprime, hpeq ▸ inferInstance⟩, hPdvd⟩
  · rintro ⟨P, hPdvd⟩
    obtain ⟨n, hn⟩ := exists_relNorm_eq_pow_of_isPrime (P : Ideal B) p
    have hn0 : n ≠ 0 := by
      intro hnzero
      have hnorm_top : relNorm A (P : Ideal B) = ⊤ := by simpa [hnzero] using hn
      have htop_le : (⊤ : Ideal A) ≤ p := by
        have hover : p = (P : Ideal B).under A := Ideal.LiesOver.over
        rw [hover]
        exact hnorm_top ▸ relNorm_le_comap A (P : Ideal B)
      exact (inferInstance : p.IsPrime).ne_top (top_unique htop_le)
    exact (hn ▸ dvd_pow_self p hn0).trans (map_dvd (relNorm A) hPdvd)
theorem relNorm_eq_of_forall_inertiaDeg_eq_one {p : Ideal A} [p.IsMaximal] (hp : p ≠ ⊥)
    (hf : ∀ Q ∈ p.primesOver B, Q.inertiaDeg A = 1) (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    relNorm A P = p := by
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hpt : p ≠ ⊤ := IsMaximal.ne_top inferInstance
  have hpow : ∀ Q ∈ p.primesOver B, ∃ s, 0 < s ∧ relNorm A Q = p ^ s := by
    intro Q hQ
    have := hQ.1
    have := hQ.2
    obtain ⟨s, hs⟩ := exists_relNorm_eq_pow_of_isPrime Q p
    refine ⟨s, Nat.pos_of_ne_zero fun h0 ↦ hpt ?_, hs⟩
    have hle : relNorm A Q ≤ p := (relNorm_le_comap A Q).trans_eq (over_def Q p).symm
    rw [hs, h0, pow_zero, one_eq_top] at hle
    exact top_le_iff.mp hle
  choose! s hs_pos hs using hpow
  have hsum₁ : ∑ Q ∈ (p.primesOver B).toFinset, s Q * Q.ramificationIdx A =
      Module.finrank A B := by
    have h := relNorm_algebraMap B p
    rw [map_algebraMap_eq_finsetProd_pow hp, map_prod,
      Finset.prod_congr rfl fun Q hQ ↦ by
        rw [map_pow, hs Q (Set.mem_toFinset.mp hQ), ← pow_mul],
      Finset.prod_pow_eq_pow_sum] at h
    exact (pow_right_strictAnti p hp hpt).injective h
  have hsum₂ : ∑ Q ∈ (p.primesOver B).toFinset, 1 * Q.ramificationIdx A =
      Module.finrank A B := by
    rw [← sum_ramification_inertia_eq_finrank p B,
      Finset.sum_set_coe (f := fun Q : Ideal B ↦ Q.ramificationIdx A * Q.inertiaDeg A)]
    exact Finset.sum_congr rfl fun Q hQ ↦ by rw [hf Q (Set.mem_toFinset.mp hQ), one_mul, mul_one]
  have hP : P ∈ p.primesOver B := ⟨inferInstance, inferInstance⟩
  have key := (Finset.sum_eq_sum_iff_of_le fun Q hQ ↦
    Nat.mul_le_mul_right _ (hs_pos Q (Set.mem_toFinset.mp hQ))).mp (hsum₂.trans hsum₁.symm) P
    (Set.mem_toFinset.mpr hP)
  rw [hs P hP, ← Nat.eq_of_mul_eq_mul_right (P.ramificationIdx_pos A) key, pow_one]
end Ideal
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Affine
section
section
open Polynomial WeierstrassCurve.Affine IsDedekindDomain
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
theorem toPointHom_some_eq_some_of_isEquiv_comap_pointPlace_of_forall_inertiaDeg_eq_one
    [inst : Algebra W₂.CoordinateRing φ.intermediateRing]
    (halg : inst = φ.pullbackToIntermediateRing.toAlgebra)
    {x y : F} (h : W₁.Nonsingular x y) {x' y' : F} (h' : W₂.Nonsingular x' y')
    (hP : (((CoordinateRing.pointPlace h.1).valuation W₁.FunctionField).comap
      (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
        ((CoordinateRing.pointPlace h'.1).valuation W₂.FunctionField))
    (hf : ∀ Q ∈ (CoordinateRing.pointPlace h'.1).asIdeal.primesOver φ.intermediateRing,
      Q.inertiaDeg W₂.CoordinateRing = 1) :
    φ.toPointHom (.some x y h) = .some x' y' h' := by
  subst halg
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  let _ : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
    .of_algebraMap_eq fun x ↦ (φ.fieldPullback_algebraMap x).symm
  let _ : Algebra W₁.CoordinateRing φ.intermediateRing := φ.toIntermediateRing.toAlgebra
  let _ : Algebra W₂.CoordinateRing φ.intermediateRing := φ.pullbackToIntermediateRing.toAlgebra
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl fun _ ↦ rfl
  have := φ.isDedekindDomain_intermediateRing fun _ ↦ rfl
  have : Module.Finite W₂.CoordinateRing φ.intermediateRing :=
    φ.moduleFinite_intermediateRing fun _ ↦ rfl
  have : Module.IsTorsionFree W₁.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.toIntermediateRing_injective
  have : Module.IsTorsionFree W₂.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr φ.pullbackToIntermediateRing_injective
  have : FaithfulSMul W₂.CoordinateRing φ.intermediateRing :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr φ.pullbackToIntermediateRing_injective
  have hxle : (CoordinateRing.pointPlace h.1).valuation W₁.FunctionField
      (φ.pullback (algebraMap F[X] W₂.CoordinateRing X)) ≤ 1 := by
    have hQ := (CoordinateRing.pointPlace h'.1).valuation_le_one (K := W₂.FunctionField)
      (algebraMap F[X] W₂.CoordinateRing X)
    rw [← Valuation.isEquiv_iff_val_le_one.mp hP, Valuation.comap_apply, RingHom.coe_coe,
      fieldPullback_algebraMap] at hQ
    exact hQ
  obtain ⟨𝔓, h𝔓, -⟩ := Valuation.existsUnique_heightOneSpectrum_valuation_eq φ.intermediateRing
    ((CoordinateRing.pointPlace h.1).valuation_surjective W₁.FunctionField)
    (φ.valuation_le_one_of_valuation_pullback_X_le_one h.1 hxle)
  have hmap : (CoordinateRing.XYIdeal W₁ x (C y)).map φ.toIntermediateRing = 𝔓.asIdeal :=
    φ.map_XYIdeal_eq_asIdeal_of_valuation_eq h.1 𝔓 h𝔓
  have hlies : 𝔓.asIdeal.LiesOver (CoordinateRing.pointPlace h'.1).asIdeal := ⟨Ideal.ext fun r ↦ by
    have hval : (CoordinateRing.pointPlace h.1).valuation W₁.FunctionField
        (algebraMap φ.intermediateRing W₁.FunctionField
          (algebraMap W₂.CoordinateRing φ.intermediateRing r)) =
        (((CoordinateRing.pointPlace h.1).valuation W₁.FunctionField).comap
          (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField))
          (algebraMap W₂.CoordinateRing W₂.FunctionField r) := by
      rw [Valuation.comap_apply, RingHom.coe_coe, fieldPullback_algebraMap,
        RingHom.algebraMap_toAlgebra, Algebra.algebraMap_ofSubsemiring_apply,
        coe_pullbackToIntermediateRing]
    rw [Ideal.mem_under,
      ← (CoordinateRing.pointPlace h'.1).valuation_lt_one_iff_mem (K := W₂.FunctionField),
      ← 𝔓.valuation_lt_one_iff_mem (K := W₁.FunctionField), h𝔓, hval]
    exact (Valuation.isEquiv_iff_val_lt_one.mp hP).symm⟩
  have hnorm : Ideal.relNorm W₂.CoordinateRing 𝔓.asIdeal =
      (CoordinateRing.pointPlace h'.1).asIdeal :=
    Ideal.relNorm_eq_of_forall_inertiaDeg_eq_one (CoordinateRing.pointPlace h'.1).ne_bot hf
      𝔓.asIdeal
  rw [toPointHom_eq_iff, Point.toClass_some_eq_ofMul_mk0 h, Point.toClass_some_eq_ofMul_mk0 h',
    pushClass_apply, toMul_ofMul, pushClassMonoidHom_mk0]
  refine congrArg Additive.ofMul (congrArg ClassGroup.mk0 (Subtype.ext ?_))
  rw [Ideal.coe_relNorm0]
  change Ideal.relNorm W₂.CoordinateRing ((CoordinateRing.XYIdeal W₁ x (C y)).map
    (algebraMap W₁.CoordinateRing φ.intermediateRing)) = _
  rw [RingHom.algebraMap_toAlgebra, hmap, hnorm, CoordinateRing.pointPlace_asIdeal]
theorem toPointHom_some_eq_some_of_isEquiv_comap_pointPlace [IsSepClosed F]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
    {x y : F} (h : W₁.Nonsingular x y) {x' y' : F} (h' : W₂.Nonsingular x' y')
    (hP : (((CoordinateRing.pointPlace h.1).valuation W₁.FunctionField).comap
      (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
        ((CoordinateRing.pointPlace h'.1).valuation W₂.FunctionField)) :
    φ.toPointHom (.some x y h) = .some x' y' h' := by
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  let _ : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
    .of_algebraMap_eq fun x ↦ (φ.fieldPullback_algebraMap x).symm
  let _ : Algebra W₂.CoordinateRing φ.intermediateRing := φ.pullbackToIntermediateRing.toAlgebra
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl fun _ ↦ rfl
  have := φ.isDedekindDomain_intermediateRing fun _ ↦ rfl
  have : FaithfulSMul W₂.CoordinateRing φ.intermediateRing :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr φ.pullbackToIntermediateRing_injective
  have hfp : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z := fun _ ↦ rfl
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback hfp
  have := φ.finiteDimensional_functionField hfp
  have := φ.isSeparable_functionField hfp
  let _ : Algebra F φ.intermediateRing :=
    ((algebraMap F W₁.FunctionField).codRestrict φ.intermediateRing fun c ↦ by
      rw [IsScalarTower.algebraMap_apply F W₁.CoordinateRing W₁.FunctionField]
      exact φ.algebraMap_mem_intermediateRing _).toAlgebra
  have : IsScalarTower F φ.intermediateRing W₁.FunctionField := .of_algebraMap_eq fun _ ↦ rfl
  refine φ.toPointHom_some_eq_some_of_isEquiv_comap_pointPlace_of_forall_inertiaDeg_eq_one rfl h h'
    hP fun Q hQ ↦ ?_
  have hQp : Q.IsPrime := hQ.1
  have hQl : Q.LiesOver (CoordinateRing.pointPlace h'.1).asIdeal := hQ.2
  let Q' : HeightOneSpectrum φ.intermediateRing :=
    ⟨Q, hQp, Ideal.ne_bot_of_mem_primesOver (CoordinateRing.pointPlace h'.1).ne_bot hQ⟩
  have hsplit := φ.isSplitCompletely hfp
    (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h'.1))
  rw [← Place.relativeDegree_ofPrime F W₂.FunctionField (k' := F) (F' := W₁.FunctionField) Q']
  exact hsplit.relativeDegree_eq_one (Place.restrict_ofPrime F W₂.FunctionField (k' := F)
    (F' := W₁.FunctionField) (CoordinateRing.pointPlace h'.1) Q')
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Place
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
private theorem toPointHom_eq_of_isEquiv_comap_valuation (P : W₁.Point) (Q : W₂.Point)
    (h : (((pointEquivDegreeOnePlace W₁ P).1.valuation).comap
      (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
        (pointEquivDegreeOnePlace W₂ Q).1.valuation) :
    φ.toPointHom P = Q := by
  cases P with
  | zero =>
    have hinf := φ.isEquiv_comap_infinityPlace
    cases Q with
    | zero => exact map_zero φ.toPointHom
    | some x y hQ =>
      simp only [coe_pointEquivDegreeOnePlace_zero, coe_pointEquivDegreeOnePlace_some,
        Place.valuation_infinity, Place.valuation_ofPrime] at h
      exact (Place.not_isEquiv_infinityPlace_valuation (CoordinateRing.pointPlace hQ.1)
        (hinf.symm.trans h)).elim
  | some x y hP =>
    cases Q with
    | zero =>
      simp only [coe_pointEquivDegreeOnePlace_some, coe_pointEquivDegreeOnePlace_zero,
        Place.valuation_ofPrime, Place.valuation_infinity] at h
      exact φ.toPointHom_some_eq_zero_of_isEquiv_comap_infinityPlace hP h
    | some x' y' hQ =>
      simp only [coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime] at h
      exact φ.toPointHom_some_eq_some_of_isEquiv_comap_pointPlace hP hQ h
section Restrict
variable [Algebra W₂.FunctionField W₁.FunctionField]
  (hφ : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z)
@[simp]
theorem coe_pointEquivDegreeOnePlace_toPointHom (P : W₁.Point) :
    haveI := φ.isScalarTower_of_algebraMap_eq_fieldPullback hφ
    haveI := φ.finiteDimensional_functionField hφ
    (pointEquivDegreeOnePlace W₂ (φ.toPointHom P)).1 =
      (pointEquivDegreeOnePlace W₁ P).1.restrict F W₂.FunctionField := by
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback hφ
  have := φ.finiteDimensional_functionField hφ
  let v := (pointEquivDegreeOnePlace W₁ P).1
  have hv : (v.restrict F W₂.FunctionField).degree = 1 := by
    have hle := Place.degree_restrict_le F W₂.FunctionField v
    have hpos := (v.restrict F W₂.FunctionField).one_le_degree_of_isFunctionField
      W₂.isFunctionField
    have hdeg : v.degree = 1 := (pointEquivDegreeOnePlace W₁ P).2
    omega
  let Q := (pointEquivDegreeOnePlace W₂).symm ⟨v.restrict F W₂.FunctionField, hv⟩
  have hQ : (pointEquivDegreeOnePlace W₂ Q).1 = v.restrict F W₂.FunctionField := by
    simp [Q]
  have hmap : φ.toPointHom P = Q := by
    apply φ.toPointHom_eq_of_isEquiv_comap_valuation
    have he := (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField v
      (pointEquivDegreeOnePlace W₂ Q).1).mp hQ.symm
    have hring : algebraMap W₂.FunctionField W₁.FunctionField =
        (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField) := RingHom.ext hφ
    rwa [hring] at he
  rw [hmap, hQ]
end Restrict
theorem valuation_fieldPullback_lt_one_of_toPointHom_eq_some {Q : W₁.Point} {x' y' : F}
    {h' : W₂.Nonsingular x' y'} (hQ : φ.toPointHom Q = .some x' y' h') {z : W₂.FunctionField}
    (hz : (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h'.1)).valuation z < 1) :
    (pointEquivDegreeOnePlace W₁ Q).1.valuation (φ.fieldPullback z) < 1 := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  have h := φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl) Q
  rw [hQ, coe_pointEquivDegreeOnePlace_some] at h
  have he := (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField _ _).mp h.symm
  have := (Valuation.isEquiv_iff_val_lt_one.mp he).mpr hz
  rwa [Valuation.comap_apply, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at this
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed
section
section
open Polynomial
namespace WeierstrassCurve
namespace Affine
variable {F : Type*} [Field F] [IsAlgClosed F] (W : Affine F)
theorem exists_point_on_curve (a : F) : ∃ b : F, W.Equation a b := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C (W.a₁ * a + W.a₃) * X + C (-(a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆)))
    (by rw [degree_quadratic one_ne_zero]; simp)
  rw [IsRoot.def] at hb
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hb
  exact ⟨b, (W.equation_iff a b).mpr (by linear_combination hb)⟩
end Affine
theorem mem_range_y_of_equation_of_mem_range_x {F : Type*} [Field F] [IsAlgClosed F]
    (W : WeierstrassCurve F) {Ω : Type*} [Field Ω] [Algebra F Ω] {x y : Ω}
    (heq : (W.baseChange Ω).toAffine.Equation x y) {x₀ : F} (hx : algebraMap F Ω x₀ = x) :
    y ∈ Set.range (algebraMap F Ω) :=
  (WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x W heq
      (hx ▸ isIntegral_algebraMap)).mem_range_algebraMap_of_minpoly_splits
    (by simpa using IsAlgClosed.splits (minpoly F y))
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Eval
section
section
open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate
section
namespace TauCeti
end TauCeti
open TauCeti
section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x y : R}
@[simp]
theorem WeierstrassCurve.evalEval_ψ_eq_evalEval_Ψ (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y = (W.Ψ n).evalEval x y :=
  evalEval_eq_of_mk_eq W.toAffine h (Affine.CoordinateRing.mk_ψ W n)
@[simp]
theorem WeierstrassCurve.evalEval_Ψ_sq_eq_eval_ΨSq (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.Ψ n).evalEval x y ^ 2 = (W.ΨSq n).eval x := by
  simpa [evalEval_pow, evalEval_C] using
    evalEval_eq_of_mk_eq W.toAffine h (Affine.CoordinateRing.mk_Ψ_sq W n)
@[simp]
theorem WeierstrassCurve.evalEval_φ_eq_eval_Φ (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.φ n).evalEval x y = (W.Φ n).eval x := by
  simpa [evalEval_C] using evalEval_eq_of_mk_eq W.toAffine h (Affine.CoordinateRing.mk_φ W n)
@[simp]
theorem WeierstrassCurve.evalEval_Ψ_odd (n : ℤ) (hodd : ¬Even n) :
    (W.Ψ n).evalEval x y = (W.preΨ n).eval x := by
  rw [WeierstrassCurve.Ψ, ite_eq_right hodd, mul_one, evalEval_C]
end
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Cusp
section
section
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace WeierstrassCurve
variable (R : Type*) [CommRing R]
@[simp]
lemma cusp_ψ₂ : (cusp R).ψ₂ = 2 * Y := by
  simp [ψ₂, Affine.polynomialY, C_ofNat]
@[simp]
lemma cusp_Ψ₂Sq : (cusp R).Ψ₂Sq = 4 * X ^ 3 := by
  simp [Ψ₂Sq, b₂, b₄, b₆, C_ofNat]
@[simp]
lemma cusp_Ψ₃ : (cusp R).Ψ₃ = 3 * X ^ 4 := by
  simp [Ψ₃, b₂, b₄, b₆, b₈]
@[simp]
lemma cusp_preΨ₄ : (cusp R).preΨ₄ = 2 * X ^ 6 := by
  simp [preΨ₄, b₂, b₄, b₆, b₈]
end WeierstrassCurve
end
end
end

-- TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic
section
section
namespace IsEllipticNet
variable {R S : Type*}
section Numerator
variable [Add R] [Monoid R] (W : ℤ → R)
def invarNum (s n : ℤ) : R :=
  (W (n + 2 * s) * W (n - s) ^ 2 + W (n + s) ^ 2 * W (n - 2 * s)) * W s ^ 2
    + W n ^ 3 * W (2 * s) ^ 2
@[simp]
theorem invarNum_def (s n : ℤ) : invarNum W s n =
    (W (n + 2 * s) * W (n - s) ^ 2 + W (n + s) ^ 2 * W (n - 2 * s)) * W s ^ 2
      + W n ^ 3 * W (2 * s) ^ 2 := (rfl)
theorem map_invarNum [Add S] [Monoid S] {F : Type*} [FunLike F R S]
    [AddHomClass F R S] [MulHomClass F R S] (f : F) (s n : ℤ) :
    f (invarNum W s n) = invarNum (f ∘ W) s n := by
  simp only [invarNum, sq, pow_three, map_add, map_mul, Function.comp_apply]
end Numerator
section Denominator
variable [Mul R] (W : ℤ → R)
def invarDenom (s n : ℤ) : R := W (n + s) * W n * W (n - s)
@[simp]
theorem invarDenom_def (s n : ℤ) : invarDenom W s n = W (n + s) * W n * W (n - s) := (rfl)
theorem map_invarDenom [Mul S] {F : Type*} [FunLike F R S] [MulHomClass F R S]
    (f : F) (s n : ℤ) :
    f (invarDenom W s n) = invarDenom (f ∘ W) s n := by
  simp only [invarDenom, map_mul, Function.comp_apply]
end Denominator
section CommRing
variable {R : Type*} [CommRing R] {W : ℤ → R}
private theorem invarNum_mul_invarDenom_of_rel {s m n : ℤ}
    (h₀ : rel W m n s 0 = 0) (h₁ : rel W m n s s = 0)
    (h₂ : rel W (m - s) (n - s) s s = 0) (h₃ : rel W (n + s) n (n - s) (m - n) = 0) :
    invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m := by
  simp_rw [invarNum, invarDenom]
  linear_combination (norm := (simp_rw [rel]; ring_nf))
    h₀ * W m * W n * W (2 * s) ^ 2
      - (h₁ * W (m - s) * W (n - s)
        + h₂ * W (m + s) * W (n + s)
        - h₃ * W (m - n) * W (2 * s)) * W s ^ 2
theorem invarNum_mul_invarDenom (h : IsEllipticNet W) (s m n : ℤ) :
    invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m :=
  invarNum_mul_invarDenom_of_rel (h ..) (h ..) (h ..) (h ..)
end CommRing
end IsEllipticNet
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Invariant
section
section
open Polynomial
open scoped Polynomial.Bivariate
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
noncomputable def invar : R[X] := 6 * X ^ 2 + C W.b₂ * X + C W.b₄
theorem invar_def : W.invar = 6 * X ^ 2 + C W.b₂ * X + C W.b₄ := (rfl)
theorem C_Ψ₃ :
    C W.Ψ₃ = (3 * C X + CC W.a₂) * C W.Ψ₂Sq - Affine.polynomialX W ^ 2
      + CC W.a₁ * W.ψ₂ * Affine.polynomialX W - CC W.a₁ ^ 2 * Affine.polynomial W := by
  simp_rw [Ψ₃, Ψ₂Sq, Affine.polynomial, Affine.polynomialX, ψ₂, Affine.polynomialY, b₂, b₄, b₆, b₈,
    CC]
  simp only [map_ofNat, C_add, C_sub, C_mul, C_pow]
  ring
theorem preΨ₄_add_Ψ₂Sq_sq : W.preΨ₄ + W.Ψ₂Sq ^ 2 = W.invar * W.Ψ₃ := by
  rw [preΨ₄, Ψ₂Sq, invar, Ψ₃]
  linear_combination (norm := (simp only [map_ofNat, C_sub, C_mul, C_pow]; ring_nf))
    congr(C $W.b_relation) * (@X R _) ^ 2
theorem preΨ₄_add_ψ₂_pow_four : C W.preΨ₄ + W.ψ₂ ^ 4 =
    C (W.invar * W.Ψ₃) + 8 * Affine.polynomial W * (2 * Affine.polynomial W + C W.Ψ₂Sq) := by
  simp_rw [show 4 = 2 * 2 by rfl, pow_mul, ψ₂_sq, add_sq, ← add_assoc, ← C_pow, ← C_add,
    preΨ₄_add_Ψ₂Sq_sq]
  simp only [C_mul]
  ring
lemma Affine.CoordinateRing.mk_preΨ₄_add_ψ₂_pow_four :
    Affine.CoordinateRing.mk W (C W.preΨ₄ + W.ψ₂ ^ 4) =
      Affine.CoordinateRing.mk W (C (W.invar * W.Ψ₃)) := by
  rw [preΨ₄_add_ψ₂_pow_four]
  simp
theorem φ_mul_ψ (n : ℤ) :
    W.φ n * W.ψ n = C X * W.ψ n ^ 3 - IsEllipticNet.invarDenom W.ψ 1 n := by
  rw [WeierstrassCurve.φ, IsEllipticNet.invarDenom_def]
  ring
section BaseChange
variable {S : Type*} [CommRing S] (f : R →+* S)
@[simp]
lemma map_invar : (W.map f).invar = W.invar.map f := by
  simp [invar]
variable [Algebra R S] {A : Type*} [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
  {B : Type*} [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] (g : A →ₐ[S] B)
lemma baseChange_invar : (W⁄B).invar = (W⁄A).invar.map g := by
  rw [← map_invar, map_baseChange]
end BaseChange
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NormEDS
section
section
open Polynomial
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
theorem ψ_eq_normEDS : W.ψ = normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) := rfl
theorem isEllipticNet_ψ : IsEllipticNet W.ψ := by
  rw [ψ_eq_normEDS]
  exact IsEllipticNet.normEDS _ _ _
end WeierstrassCurve
end
end

-- TauCeti.NumberTheory.EllipticDivisibilitySequence.ComplAux
section
section
variable {R S : Type*} [CommRing R] [CommRing S] (b c d : R) (m : ℤ)
def complEDS₂Aux : R :=
  preNormEDS (b ^ 4) c d (m - 2) * preNormEDS (b ^ 4) c d (m + 1) ^ 2 * if Even m then 1 else b
theorem complEDS₂Aux_def : complEDS₂Aux b c d m =
    preNormEDS (b ^ 4) c d (m - 2) * preNormEDS (b ^ 4) c d (m + 1) ^ 2 *
      if Even m then 1 else b := (rfl)
@[simp]
theorem complEDS₂Aux_zero : complEDS₂Aux b c d 0 = -1 := by simp [complEDS₂Aux_def]
@[simp]
theorem complEDS₂Aux_one : complEDS₂Aux b c d 1 = -b := by simp [complEDS₂Aux_def]
@[simp]
theorem complEDS₂Aux_two : complEDS₂Aux b c d 2 = 0 := by simp [complEDS₂Aux_def]
theorem complEDS₂_eq_sub_complEDS₂Aux :
    complEDS₂ b c d m =
      preNormEDS (b ^ 4) c d (m - 1) ^ 2 * preNormEDS (b ^ 4) c d (m + 2) *
        (if Even m then 1 else b) - complEDS₂Aux b c d m := by
  rw [complEDS₂, complEDS₂Aux_def, sub_mul]
theorem complEDS₂Aux_mul_b :
    complEDS₂Aux b c d m * b = normEDS b c d (m - 2) * normEDS b c d (m + 1) ^ 2 := by
  simp_rw [complEDS₂Aux_def, normEDS, Int.even_add, Int.even_sub, Int.not_even_one, even_two,
    iff_false, iff_true]
  split_ifs <;> ring1
variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
@[simp]
theorem map_complEDS₂Aux :
    f (complEDS₂Aux b c d m) = complEDS₂Aux (f b) (f c) (f d) m := by
  simp [complEDS₂Aux_def, apply_ite f]
end
end

-- TauCeti.NumberTheory.EllipticDivisibilitySequence.Complement
section
section
variable {R : Type*} [CommRing R] {b c d : R}
theorem normEDS_mul_complEDS_div (k n : ℤ) (hn : k ∣ n) :
    normEDS b c d k * complEDS b c d k (n / k) = normEDS b c d n := by
  rw [normEDS_mul_complEDS, Int.ediv_mul_cancel hn]
end
end

-- TauCeti.NumberTheory.EllipticDivisibilitySequence.Universal
section
section
open MvPolynomial
inductive NormEDSParam : Type | B : NormEDSParam | C : NormEDSParam | D : NormEDSParam
namespace NormEDSParam
open NormEDSParam
variable {R : Type*} [CommRing R] (b c d : R)
noncomputable def universalNormEDS : ℤ → MvPolynomial NormEDSParam ℤ := normEDS (X B) (X C) (X D)
@[simp]
theorem universalNormEDS_def :
    (universalNormEDS : ℤ → MvPolynomial NormEDSParam ℤ)
      = normEDS (X NormEDSParam.B) (X NormEDSParam.C) (X NormEDSParam.D) := (rfl)
theorem normEDS_eq_aeval :
    normEDS b c d = fun n ↦ aeval (NormEDSParam.rec b c d) (universalNormEDS n) := by
  simp_rw [universalNormEDS, map_normEDS, aeval_X]
theorem preNormEDS_eq_aeval :
    preNormEDS b c d =
      fun n ↦ aeval (NormEDSParam.rec b c d) (preNormEDS (X (R := ℤ) B) (X C) (X D) n) := by
  simp_rw [map_preNormEDS, aeval_X]
theorem complEDS₂_eq_aeval :
    complEDS₂ b c d =
      fun n ↦ aeval (NormEDSParam.rec b c d) (complEDS₂ (X (R := ℤ) B) (X C) (X D) n) := by
  simp_rw [map_complEDS₂, aeval_X]
theorem complEDS_eq_aeval :
    complEDS b c d =
      fun k n ↦ aeval (NormEDSParam.rec b c d) (complEDS (X (R := ℤ) B) (X C) (X D) k n) := by
  simp_rw [map_complEDS, aeval_X]
end NormEDSParam
open NormEDSParam
theorem universalNormEDS_ne_zero {n : ℤ} (hn : n ≠ 0) : universalNormEDS n ≠ 0 := fun h ↦ hn <| by
  apply_fun aeval (NormEDSParam.rec (2 : ℤ) 3 2) at h
  simpa using h
end
end

-- TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.NormEDS
section
section
open MvPolynomial NormEDSParam
open scoped nonZeroDivisors
namespace EDSFormula
open IsEllipticNet hiding normEDS
variable {R : Type*} [CommRing R] {b c d : R}
theorem invarNum_normEDS_one_two (b c d : R) :
    invarNum (normEDS b c d) 1 2 = (d + b ^ 4) * b := by
  simp only [invarNum_def, mul_one, Int.reduceAdd, normEDS_four, Int.reduceSub, normEDS_one,
    one_pow, normEDS_three, sub_self, normEDS_zero, mul_zero, add_zero, normEDS_two]
  ring
theorem invarDenom_normEDS_one_two (b c d : R) : invarDenom (normEDS b c d) 1 2 = c * b := by
  simp
private theorem invarNum_normEDS_one_mul_eq_invarDenom_mul_of_mem (hb : b ∈ R⁰) (m : ℤ) :
    invarNum (normEDS b c d) 1 m * c =
      invarDenom (normEDS b c d) 1 m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb]
  have h := invarNum_mul_invarDenom (IsEllipticNet.normEDS b c d) 1 m 2
  rw [invarNum_normEDS_one_two, invarDenom_normEDS_one_two] at h
  linear_combination h
theorem invarNum_normEDS_one_mul_eq_invarDenom_mul (b c d : R) (m : ℤ) :
    invarNum (normEDS b c d) 1 m * c =
      invarDenom (normEDS b c d) 1 m * (d + b ^ 4) := by
  have huniv := invarNum_normEDS_one_mul_eq_invarDenom_mul_of_mem
    (b := (X B : MvPolynomial NormEDSParam ℤ)) (c := X C) (d := X D)
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := ℤ) B)) m
  have key := congr(aeval (NormEDSParam.rec b c d) $huniv)
  rw [normEDS_eq_aeval (b := b) (c := c) (d := d), ← Function.comp_def, ← map_invarNum,
    ← map_invarDenom, universalNormEDS_def]
  simpa only [map_mul, map_add, map_pow, aeval_X] using key
end EDSFormula
end
end

-- TauCeti.NumberTheory.EllipticDivisibilitySequence.Six
section
section
namespace TauCeti
variable {R : Type*} [CommRing R] (b c d : R)
@[simp]
theorem normEDS_six : normEDS b c d 6 = (normEDS b c d 5 - d ^ 2) * b * c := by
  have h := normEDS_mul_complEDS₂ b c d 3
  simp [normEDS, Int.even_iff] at h ⊢
  linear_combination -h
end TauCeti
end
end

-- TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant
section
section
variable {R S : Type*} [CommRing R] [CommRing S] (b c d : R) (m : ℤ)
def reducedInvarNum : R :=
  complEDS₂ b c d m + normEDS b c d m ^ 3 * b + 2 * complEDS₂Aux b c d m
theorem reducedInvarNum_def : reducedInvarNum b c d m =
    complEDS₂ b c d m + normEDS b c d m ^ 3 * b + 2 * complEDS₂Aux b c d m := (rfl)
def reducedInvarDenom : R :=
  let C := complEDS b c d
  let W := normEDS b c d
  let r₆ := W 5 - d ^ 2
  if m % 6 = 0 then r₆ * C 6 (m / 6) * W (m + 1) * W (m - 1)
  else if m % 6 = 1 then r₆ * C 6 ((m - 1) / 6) * W (m + 1) * W m
  else if m % 6 = 5 then r₆ * C 6 ((m + 1) / 6) * W m * W (m - 1)
  else if m % 6 = 2 then C 3 ((m + 1) / 3) * C 2 (m / 2) * W (m - 1)
  else if m % 6 = 4 then C 3 ((m - 1) / 3) * C 2 (m / 2) * W (m + 1)
  else C 3 (m / 3) * C 2 ((m - 1) / 2) * W (m + 1)
theorem reducedInvarDenom_def : reducedInvarDenom b c d m =
    if m % 6 = 0 then
      (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 (m / 6) *
        normEDS b c d (m + 1) * normEDS b c d (m - 1)
    else if m % 6 = 1 then
      (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 ((m - 1) / 6) *
        normEDS b c d (m + 1) * normEDS b c d m
    else if m % 6 = 5 then
      (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 ((m + 1) / 6) *
        normEDS b c d m * normEDS b c d (m - 1)
    else if m % 6 = 2 then
      complEDS b c d 3 ((m + 1) / 3) * complEDS b c d 2 (m / 2) * normEDS b c d (m - 1)
    else if m % 6 = 4 then
      complEDS b c d 3 ((m - 1) / 3) * complEDS b c d 2 (m / 2) * normEDS b c d (m + 1)
    else
      complEDS b c d 3 (m / 3) * complEDS b c d 2 ((m - 1) / 2) * normEDS b c d (m + 1) := (rfl)
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_zero (h : m % 6 = 0) :
    reducedInvarDenom b c d m = (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 (m / 6) *
      normEDS b c d (m + 1) * normEDS b c d (m - 1) := by
  simp [reducedInvarDenom_def, h]
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_one (h : m % 6 = 1) :
    reducedInvarDenom b c d m = (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 ((m - 1) / 6) *
      normEDS b c d (m + 1) * normEDS b c d m := by
  simp [reducedInvarDenom_def, h]
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_five (h : m % 6 = 5) :
    reducedInvarDenom b c d m = (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 ((m + 1) / 6) *
      normEDS b c d m * normEDS b c d (m - 1) := by
  simp [reducedInvarDenom_def, h]
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_two (h : m % 6 = 2) :
    reducedInvarDenom b c d m =
      complEDS b c d 3 ((m + 1) / 3) * complEDS b c d 2 (m / 2) * normEDS b c d (m - 1) := by
  simp [reducedInvarDenom_def, h]
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_four (h : m % 6 = 4) :
    reducedInvarDenom b c d m =
      complEDS b c d 3 ((m - 1) / 3) * complEDS b c d 2 (m / 2) * normEDS b c d (m + 1) := by
  simp [reducedInvarDenom_def, h]
@[simp]
theorem reducedInvarDenom_of_emod_six_eq_three (h : m % 6 = 3) :
    reducedInvarDenom b c d m =
      complEDS b c d 3 (m / 3) * complEDS b c d 2 ((m - 1) / 2) * normEDS b c d (m + 1) := by
  simp [reducedInvarDenom_def, h]
theorem reducedInvarDenom_zero : reducedInvarDenom b c d 0 = 0 := by
  simp
@[simp]
theorem reducedInvarDenom_one : reducedInvarDenom b c d 1 = 0 := by
  simp
@[simp]
theorem reducedInvarDenom_two : reducedInvarDenom b c d 2 = 1 := by
  simp
theorem complEDS₂_eq_reducedInvarNum_sub :
    complEDS₂ b c d m =
      reducedInvarNum b c d m - normEDS b c d m ^ 3 * b - 2 * complEDS₂Aux b c d m := by
  rw [reducedInvarNum_def]; ring
namespace EDSFormula
open IsEllipticNet hiding normEDS
@[simp]
theorem invarDenom_normEDS_one_eq_reducedInvarDenom_mul :
    invarDenom (normEDS b c d) 1 m = reducedInvarDenom b c d m * (b * c) := by
  have h6 : ∀ k : ℤ, (6 : ℤ) ∣ k →
      normEDS b c d k =
        (normEDS b c d 5 - d ^ 2) * complEDS b c d 6 (k / 6) * (b * c) :=
    fun k h ↦ by rw [← normEDS_mul_complEDS_div 6 k h, TauCeti.normEDS_six]; ring
  have h3 : ∀ k : ℤ, (3 : ℤ) ∣ k → normEDS b c d k = complEDS b c d 3 (k / 3) * c :=
    fun k h ↦ by rw [← normEDS_mul_complEDS_div 3 k h, normEDS_three]; ring
  have h2 : ∀ k : ℤ, (2 : ℤ) ∣ k → normEDS b c d k = complEDS b c d 2 (k / 2) * b :=
    fun k h ↦ by rw [← normEDS_mul_complEDS_div 2 k h, normEDS_two]; ring
  have hcase : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rw [invarDenom_def]
  rcases hcase with h | h | h | h | h | h
  · rw [reducedInvarDenom_of_emod_six_eq_zero b c d m h, h6 m (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_one b c d m h,
      h6 (m - 1) (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_two b c d m h,
      h3 (m + 1) (by omega), h2 m (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_three b c d m h,
      h3 m (by omega), h2 (m - 1) (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_four b c d m h,
      h3 (m - 1) (by omega), h2 m (by omega)]
    ring
  · rw [reducedInvarDenom_of_emod_six_eq_five b c d m h,
      h6 (m + 1) (by omega)]
    ring
@[simp]
theorem invarNum_normEDS_one_eq_reducedInvarNum_mul :
    invarNum (normEDS b c d) 1 m = reducedInvarNum b c d m * b := by
  simp_rw [reducedInvarNum_def, right_distrib, complEDS₂_mul_b, mul_assoc 2 _ b,
    complEDS₂Aux_mul_b]
  simp [invarNum_def]
  ring
end EDSFormula
variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
theorem map_reducedInvarNum :
    f (reducedInvarNum b c d m) = reducedInvarNum (f b) (f c) (f d) m := by
  simp [reducedInvarNum_def, map_ofNat]
@[simp]
theorem map_reducedInvarDenom :
    f (reducedInvarDenom b c d m) = reducedInvarDenom (f b) (f c) (f d) m := by
  simp [reducedInvarDenom_def, apply_ite f]
section ReducedInvariantIdentity
open MvPolynomial NormEDSParam
open scoped nonZeroDivisors
private theorem reducedInvarNum_eq_reducedInvarDenom_mul_of_mem (hb : b ∈ R⁰) (hc : c ∈ R⁰) :
    reducedInvarNum b c d m = reducedInvarDenom b c d m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb, ← mul_cancel_right_mem_nonZeroDivisors hc,
    ← EDSFormula.invarNum_normEDS_one_eq_reducedInvarNum_mul,
    EDSFormula.invarNum_normEDS_one_mul_eq_invarDenom_mul,
    EDSFormula.invarDenom_normEDS_one_eq_reducedInvarDenom_mul]
  ring
@[simp]
theorem reducedInvarNum_eq_reducedInvarDenom_mul :
    reducedInvarNum b c d m = reducedInvarDenom b c d m * (d + b ^ 4) := by
  have huniv := reducedInvarNum_eq_reducedInvarDenom_mul_of_mem
    (b := (X B : MvPolynomial NormEDSParam ℤ)) (c := X C) (d := X D) (m := m)
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := ℤ) B))
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := ℤ) C))
  simpa only [map_reducedInvarNum, map_reducedInvarDenom, map_mul, map_add, map_pow, aeval_X]
    using congr(aeval (NormEDSParam.rec b c d) $huniv)
end ReducedInvariantIdentity
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega
section
open Polynomial
open scoped Polynomial.Bivariate
namespace WeierstrassCurve
variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)
section
noncomputable section
open WeierstrassCurve.Affine (polynomial polynomialX polynomialY negPolynomial)
protected def ψc : ℤ → R[X][Y] := complEDS₂ W.ψ₂ (C W.Ψ₃) (C W.preΨ₄)
theorem ψc_def : W.ψc = complEDS₂ W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) := (rfl)
@[simp] theorem ψc_zero : W.ψc 0 = 2 := by rw [ψc_def, complEDS₂_zero]
@[simp] theorem ψc_one : W.ψc 1 = W.ψ₂ := by rw [ψc_def, complEDS₂_one]
@[simp] theorem ψc_two : W.ψc 2 = C W.preΨ₄ := by rw [ψc_def, complEDS₂_two]
protected def ω (n : ℤ) : R[X][Y] :=
  reducedInvarDenom W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n *
    ((CC W.a₁ * polynomialY W - polynomialX W) * C W.Ψ₃
      + 4 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq))
  - complEDS₂Aux W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n + negPolynomial W * W.ψ n ^ 3
theorem ω_def (n : ℤ) : W.ω n =
    reducedInvarDenom W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n *
      ((CC W.a₁ * polynomialY W - polynomialX W) * C W.Ψ₃
        + 4 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq))
    - complEDS₂Aux W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n + negPolynomial W * W.ψ n ^ 3 := (rfl)
theorem ω_spec (n : ℤ) :
    2 * W.ω n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 = W.ψc n := by
  rw [ψc_def, complEDS₂_eq_reducedInvarNum_sub, reducedInvarNum_eq_reducedInvarDenom_mul,
    preΨ₄_add_ψ₂_pow_four, mul_assoc (C _), φ_mul_ψ, ψ_eq_normEDS,
    EDSFormula.invarDenom_normEDS_one_eq_reducedInvarDenom_mul, WeierstrassCurve.ω,
    ← ψ_eq_normEDS]
  simp only [invar_def, b₂, b₄, ψ₂, polynomialY, polynomialX, negPolynomial, map_ofNat, C_add,
    C_mul, C_pow]
  ring1
theorem two_mul_ω (n : ℤ) :
    2 * W.ω n = W.ψc n - CC W.a₁ * W.φ n * W.ψ n - CC W.a₃ * W.ψ n ^ 3 := by
  rw [← ω_spec]; abel
theorem ψ_mul_ψc (n : ℤ) : W.ψ n * W.ψc n = W.ψ (2 * n) :=
  normEDS_mul_complEDS₂ _ _ _ _
@[simp] theorem ω_zero : W.ω 0 = 1 := by
  rw [ω_def, reducedInvarDenom_zero, complEDS₂Aux_zero, ψ_zero]
  ring
@[simp] theorem ω_one : W.ω 1 = Y := by
  rw [ω_def, reducedInvarDenom_one, complEDS₂Aux_one, ψ_one, ψ₂, ← Affine.Y_sub_polynomialY]
  ring1
@[simp] theorem ψc_neg (n : ℤ) : W.ψc (-n) = W.ψc n := by simp only [ψc_def, complEDS₂_neg]
end
section Map
@[simp]
theorem map_ψc (f : R →+* S) (n : ℤ) : (W.map f).ψc n = (W.ψc n).map (mapRingHom f) := by
  simp_rw [ψc_def, ← coe_mapRingHom, map_complEDS₂, map_ψ₂, map_Ψ₃, map_preΨ₄]
  simp
open WeierstrassCurve.Affine in
@[simp]
theorem map_ω (f : R →+* S) (n : ℤ) : (W.map f).ω n = (W.ω n).map (mapRingHom f) := by
  simp_rw [WeierstrassCurve.ω, ← coe_mapRingHom, map_add, map_sub, map_mul,
    map_reducedInvarDenom, map_complEDS₂Aux, map_polynomial, map_polynomialX, map_polynomialY,
    map_negPolynomial, map_ψ₂, map_Ψ₃, map_preΨ₄, map_Ψ₂Sq, map_ψ]
  simp
open Universal in
private theorem universal_ω_neg (n : ℤ) :
    curve.ω (-n) = curve.ω n + CC curve.a₁ * curve.φ n * curve.ψ n
      + CC curve.a₃ * curve.ψ n ^ 3 := by
  rw [← mul_cancel_left_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (two_ne_zero (α := Universal.Poly)))]
  simp_rw [left_distrib, two_mul_ω, ψc_neg, ψ_neg, φ_neg]
  ring1
open Universal in
@[simp]
theorem ω_neg (n : ℤ) :
    W.ω (-n) = W.ω n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 := by
  rw [← W.map_specialize, map_ω, universal_ω_neg, map_φ, map_ω, map_ψ]
  simp
end Map
section BaseChange
variable {S : Type*} [CommRing S] [Algebra R S] {A : Type*} [CommRing A] [Algebra R A]
  [Algebra S A] [IsScalarTower R S A] {B : Type*} [CommRing B] [Algebra R B] [Algebra S B]
  [IsScalarTower R S B] (f : A →ₐ[S] B)
lemma baseChange_ψc (n : ℤ) : (W⁄B).ψc n = ((W⁄A).ψc n).map (mapRingHom f) := by
  rw [← map_ψc, map_baseChange]
lemma baseChange_ω (n : ℤ) : (W⁄B).ω n = ((W⁄A).ω n).map (mapRingHom f) := by
  rw [← map_ω, map_baseChange]
end BaseChange
end
end WeierstrassCurve
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Universal
section
section
noncomputable section
open Polynomial
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x y : R}
namespace Universal
lemma evalEval_ψ₂ : W.ψ₂.evalEval x y = polyEval W x y curve.ψ₂ := by
  simp_rw [polyEval_apply, ← map_ψ₂, map_specialize]
lemma evalEval_Ψ₃ : (C W.Ψ₃).evalEval x y = polyEval W x y (C curve.Ψ₃) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_Ψ₃, map_specialize]
lemma evalEval_preΨ₄ : (C W.preΨ₄).evalEval x y = polyEval W x y (C curve.preΨ₄) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_preΨ₄, map_specialize]
variable {n : ℤ}
lemma evalEval_ψ : (W.ψ n).evalEval x y = polyEval W x y (curve.ψ n) := by
  simp_rw [polyEval_apply, ← map_ψ, map_specialize]
lemma evalEval_φ : (W.φ n).evalEval x y = polyEval W x y (curve.φ n) := by
  simp_rw [polyEval_apply, ← map_φ, map_specialize]
lemma isEllipticNet_polyToField_ψ :
    IsEllipticNet fun n : ℤ ↦ polyToField (curve.ψ n) := by
  have h : (fun n : ℤ ↦ polyToField (curve.ψ n))
      = normEDS (polyToField curve.ψ₂) (polyToField (Polynomial.C curve.Ψ₃))
          (polyToField (Polynomial.C curve.preΨ₄)) := by
    funext n; rw [ψ_eq_normEDS, map_normEDS]
  rw [h]
  exact IsEllipticNet.normEDS _ _ _
lemma polyEval_cusp_ψ : polyEval (cusp ℤ) 1 1 (curve.ψ n) = n := by
  rw [WeierstrassCurve.ψ, map_normEDS, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄, cusp_ψ₂,
    cusp_Ψ₃, cusp_preΨ₄]
  simp [evalEval]
lemma polyEval_cusp_φ : polyEval (cusp ℤ) 1 1 (curve.φ n) = 1 := by
  rw [WeierstrassCurve.φ, map_sub (polyEval (cusp ℤ) 1 1), map_mul (polyEval (cusp ℤ) 1 1),
    map_mul (polyEval (cusp ℤ) 1 1), map_pow (polyEval (cusp ℤ) 1 1), polyEval_cusp_ψ,
    polyEval_cusp_ψ, polyEval_cusp_ψ]
  simp [evalEval]
  ring
lemma evalEval_ω : (W.ω n).evalEval x y = polyEval W x y (curve.ω n) := by
  simp_rw [polyEval_apply, ← map_ω, map_specialize]
lemma evalEval_ψc : (W.ψc n).evalEval x y = polyEval W x y (curve.ψc n) := by
  simp_rw [polyEval_apply, ← map_ψc, map_specialize]
lemma polyEval_cusp_ψc : polyEval (cusp ℤ) 1 1 (curve.ψc n) = 2 := by
  rw [ψc_def, map_complEDS₂, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄, cusp_ψ₂,
    cusp_Ψ₃, cusp_preΨ₄]
  simp [evalEval]
lemma polyEval_cusp_ω : polyEval (cusp ℤ) 1 1 (curve.ω n) = 1 := by
  have h := congrArg (polyEval (cusp ℤ) 1 1) (two_mul_ω curve n)
  simp only [map_mul (polyEval (cusp ℤ) 1 1), map_sub (polyEval (cusp ℤ) 1 1), polyEval_cusp_ψc,
    polyEval_cusp_φ] at h
  simpa [polyEval_apply, evalEval] using h
lemma polyToField_ψ_ne_zero (h0 : n ≠ 0) : polyToField (curve.ψ n) ≠ 0 := fun h ↦ by
  rw [polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval (equation_cusp_one_one ℤ) $h)
  rw [ringEval_mk, polyEval_cusp_ψ, map_zero] at h
  exact h0 h
lemma polyToField_φ_ne_zero : polyToField (curve.φ n) ≠ 0 := fun h ↦ by
  rw [polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval (equation_cusp_one_one ℤ) $h)
  rw [ringEval_mk, polyEval_cusp_φ, map_zero] at h
  exact one_ne_zero h
lemma polyToField_Ψ₂Sq : polyToField (C curve.Ψ₂Sq) = polyToField (curve.ψ 2) ^ 2 := by
  rw [ψ_two, polyToField_apply, polyToField_apply, ← map_pow]
  exact (congrArg (algebraMap Universal.Ring Universal.Field)
    (Affine.CoordinateRing.mk_ψ₂_sq curve)).symm
end Universal
end WeierstrassCurve
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Derivation
section
section
open WeierstrassCurve
namespace WeierstrassCurve.Affine
section Formula
variable {K : Type*} [CommRing K] (W : WeierstrassCurve.Affine K)
theorem sub_negY (x y : K) : y - W.negY x y = W.polynomialY.evalEval x y := by
  rw [evalEval_polynomialY, negY]
  ring
theorem evalEval_polynomialY_ne_zero_of_Y_ne {x y : K} (hy : y ≠ W.negY x y) :
    W.polynomialY.evalEval x y ≠ 0 :=
  fun h ↦ hy (sub_eq_zero.1 ((W.sub_negY x y).trans h))
end Formula
section coefficients
variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
private theorem chord_coeff₁ {x₁ x₂ y₁ y₂ : K} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hx : x₁ ≠ x₂) (hu₁ : W.polynomialY.evalEval x₁ y₁ ≠ 0) :
    (2 * ((y₁ - y₂) / (x₁ - x₂)) + W.a₁) * ((x₁ - x₂)⁻¹ ^ 2 *
        ((x₁ - x₂) * (-W.polynomialX.evalEval x₁ y₁ / W.polynomialY.evalEval x₁ y₁) -
          (y₁ - y₂))) - 1 =
      W.polynomialY.evalEval (W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂)))
          (W.addY x₁ x₂ y₁ ((y₁ - y₂) / (x₁ - x₂))) / W.polynomialY.evalEval x₁ y₁ := by
  rw [equation_iff] at h₁ h₂
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  rw [evalEval_polynomialY (W.addX _ _ _)]
  simp only [addX, addY, negAddY, negY]
  generalize hu : W.polynomialY.evalEval x₁ y₁ = u at hu₁ ⊢
  generalize hn : y₁ - y₂ = n
  generalize hdd : x₁ - x₂ = d at hd ⊢
  field_simp [hd, hu₁]
  subst hu hn hdd
  rw [evalEval_polynomialX, evalEval_polynomialY]
  linear_combination (-(2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂))) * h₁ +
    (2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) * h₂
private theorem chord_coeff₂ {x₁ x₂ y₁ y₂ : K} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hx : x₁ ≠ x₂) (hu₂ : W.polynomialY.evalEval x₂ y₂ ≠ 0) :
    (2 * ((y₁ - y₂) / (x₁ - x₂)) + W.a₁) * ((x₁ - x₂)⁻¹ ^ 2 *
        ((y₁ - y₂) -
          (x₁ - x₂) * (-W.polynomialX.evalEval x₂ y₂ / W.polynomialY.evalEval x₂ y₂))) - 1 =
      W.polynomialY.evalEval (W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂)))
          (W.addY x₁ x₂ y₁ ((y₁ - y₂) / (x₁ - x₂))) / W.polynomialY.evalEval x₂ y₂ := by
  rw [equation_iff] at h₁ h₂
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  rw [evalEval_polynomialY (W.addX _ _ _)]
  simp only [addX, addY, negAddY, negY]
  generalize hu : W.polynomialY.evalEval x₂ y₂ = u at hu₂ ⊢
  generalize hn : y₁ - y₂ = n
  generalize hdd : x₁ - x₂ = d at hd ⊢
  field_simp [hd, hu₂]
  subst hu hn hdd
  rw [evalEval_polynomialX, evalEval_polynomialY]
  linear_combination (2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) * h₁ -
    (2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) * h₂
private theorem tangent_coeff {x y N u : K}
    (hN : N = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) (hu : u = 2 * y + W.a₁ * x + W.a₃)
    (hu0 : u ≠ 0) :
    (2 * (N / u) + W.a₁) * (u⁻¹ ^ 2 * (u * ((3 * (x + x) + 2 * W.a₂) - W.a₁ * (N / u)) -
      N * (2 * (N / u) + W.a₁))) - (1 + 1) =
      (2 * W.addY x x y (N / u) + W.a₁ * W.addX x x (N / u) + W.a₃) * (u⁻¹ + u⁻¹) := by
  simp only [addX, addY, negAddY, negY]
  field_simp [hu0]
  subst hN hu
  ring
end coefficients
section CommRing
variable {R K M : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module R M]
  [Module K M] {W : WeierstrassCurve R} (D : Derivation R K M)
theorem Equation.evalEval_polynomialX_smul_add_evalEval_polynomialY_smul_eq_zero {x y : K}
    (h : (W⁄K).toAffine.Equation x y) :
    (W⁄K).toAffine.polynomialX.evalEval x y • D x +
      (W⁄K).toAffine.polynomialY.evalEval x y • D y = 0 := by
  have h0 := congrArg D (((W⁄K).toAffine.equation_iff' x y).1 h)
  rw [evalEval_polynomialX, evalEval_polynomialY]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, sq, pow_three,
    map_zero, map_sub, map_add, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero] at h0 ⊢
  linear_combination (norm := module) h0
@[simp]
theorem derivation_evalEval_polynomialX (x y : K) :
    D ((W⁄K).toAffine.polynomialX.evalEval x y) =
      (W⁄K).toAffine.a₁ • D y - (6 * x + 2 * (W⁄K).toAffine.a₂) • D x := by
  have h2 : D (2 : K) = 0 := by simpa using D.map_natCast 2
  have h3 : D (3 : K) = 0 := by simpa using D.map_natCast 3
  simp only [evalEval_polynomialX, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₄, sq, map_sub,
    map_add, Derivation.leibniz, Derivation.map_algebraMap, h2, h3, smul_zero, add_zero]
  module
@[simp]
theorem derivation_evalEval_polynomialY (x y : K) :
    D ((W⁄K).toAffine.polynomialY.evalEval x y) = 2 • D y + (W⁄K).toAffine.a₁ • D x := by
  have h2 : D (2 : K) = 0 := by simpa using D.map_natCast 2
  simp only [evalEval_polynomialY, WeierstrassCurve.baseChange, map_a₁, map_a₃, map_add,
    Derivation.leibniz, Derivation.map_algebraMap, h2, smul_zero, add_zero]
  module
variable (W) in
theorem derivation_addX (x₁ x₂ ℓ : K) :
    D ((W⁄K).toAffine.addX x₁ x₂ ℓ) = (2 * ℓ + (W⁄K).toAffine.a₁) • D ℓ - D x₁ - D x₂ := by
  simp only [addX, WeierstrassCurve.baseChange, map_a₁, map_a₂, sq, map_sub, map_add,
    Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  module
end CommRing
section Field
variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module R M]
  [Module K M] {W : WeierstrassCurve R} (D : Derivation R K M)
theorem Equation.derivation_Y_eq_smul_derivation_X {x y : K} (h : (W⁄K).toAffine.Equation x y)
    (hu : (W⁄K).toAffine.polynomialY.evalEval x y ≠ 0) :
    D y = (-(W⁄K).toAffine.polynomialX.evalEval x y / (W⁄K).toAffine.polynomialY.evalEval x y) •
      D x := by
  have e : (W⁄K).toAffine.polynomialY.evalEval x y • D y =
      -((W⁄K).toAffine.polynomialX.evalEval x y • D x) :=
    eq_neg_of_add_eq_zero_right
      (h.evalEval_polynomialX_smul_add_evalEval_polynomialY_smul_eq_zero D)
  rw [neg_div, neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← e, smul_smul, inv_mul_cancel₀ hu,
    one_smul]
theorem derivation_slope_of_X_ne [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (hx : x₁ ≠ x₂) :
    D ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂) =
      (x₁ - x₂)⁻¹ ^ 2 • ((x₁ - x₂) • (D y₁ - D y₂) - (y₁ - y₂) • (D x₁ - D x₂)) := by
  rw [slope_of_X_ne hx, D.leibniz_div, map_sub, map_sub]
theorem derivation_slope_self_of_Y_ne [DecidableEq K] {x y : K}
    (hy : y ≠ (W⁄K).toAffine.negY x y) :
    D ((W⁄K).toAffine.slope x x y y) =
      ((W⁄K).toAffine.polynomialY.evalEval x y)⁻¹ ^ 2 •
        ((W⁄K).toAffine.polynomialY.evalEval x y • D (-(W⁄K).toAffine.polynomialX.evalEval x y) -
          (-(W⁄K).toAffine.polynomialX.evalEval x y) •
            D ((W⁄K).toAffine.polynomialY.evalEval x y)) := by
  rw [slope_of_Y_ne_eq_evalEval rfl hy, D.leibniz_div]
private theorem derivation_addX_slope_of_X_ne [DecidableEq K] {x₁ x₂ y₁ y₂ : K}
    (h₁ : (W⁄K).toAffine.Equation x₁ y₁) (h₂ : (W⁄K).toAffine.Equation x₂ y₂) (hx : x₁ ≠ x₂)
    (hu₁ : (W⁄K).toAffine.polynomialY.evalEval x₁ y₁ ≠ 0)
    (hu₂ : (W⁄K).toAffine.polynomialY.evalEval x₂ y₂ ≠ 0) :
    D ((W⁄K).toAffine.addX x₁ x₂ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂)) =
      (W⁄K).toAffine.polynomialY.evalEval
          ((W⁄K).toAffine.addX x₁ x₂ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂))
          ((W⁄K).toAffine.addY x₁ x₂ y₁ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂)) •
        (((W⁄K).toAffine.polynomialY.evalEval x₁ y₁)⁻¹ • D x₁ +
          ((W⁄K).toAffine.polynomialY.evalEval x₂ y₂)⁻¹ • D x₂) := by
  have c₁ := (W⁄K).toAffine.chord_coeff₁ h₁ h₂ hx hu₁
  have c₂ := (W⁄K).toAffine.chord_coeff₂ h₁ h₂ hx hu₂
  rw [derivation_addX W D, derivation_slope_of_X_ne D hx,
    h₁.derivation_Y_eq_smul_derivation_X D hu₁, h₂.derivation_Y_eq_smul_derivation_X D hu₂,
    slope_of_X_ne hx]
  linear_combination (norm := module) c₁ • D x₁ + c₂ • D x₂
theorem derivation_addX_slope_of_right_constant [DecidableEq K] {x₁ x₂ y₁ y₂ : K}
    (h₁ : (W⁄K).toAffine.Equation x₁ y₁) (h₂ : (W⁄K).toAffine.Equation x₂ y₂) (hx : x₁ ≠ x₂)
    (hu₁ : (W⁄K).toAffine.polynomialY.evalEval x₁ y₁ ≠ 0)
    (hx₂ : D x₂ = 0) (hy₂ : D y₂ = 0) :
    D ((W⁄K).toAffine.addX x₁ x₂ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂)) =
      (W⁄K).toAffine.polynomialY.evalEval
          ((W⁄K).toAffine.addX x₁ x₂ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂))
          ((W⁄K).toAffine.addY x₁ x₂ y₁ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂)) •
        (((W⁄K).toAffine.polynomialY.evalEval x₁ y₁)⁻¹ • D x₁) := by
  have c₁ := (W⁄K).toAffine.chord_coeff₁ h₁ h₂ hx hu₁
  rw [derivation_addX W D, derivation_slope_of_X_ne D hx,
    h₁.derivation_Y_eq_smul_derivation_X D hu₁, hx₂, hy₂, slope_of_X_ne hx]
  linear_combination (norm := module) c₁ • D x₁
private theorem derivation_addX_slope_of_Y_ne [DecidableEq K] {x y : K}
    (h : (W⁄K).toAffine.Equation x y) (hy : y ≠ (W⁄K).toAffine.negY x y) :
    D ((W⁄K).toAffine.addX x x ((W⁄K).toAffine.slope x x y y)) =
      (W⁄K).toAffine.polynomialY.evalEval ((W⁄K).toAffine.addX x x ((W⁄K).toAffine.slope x x y y))
          ((W⁄K).toAffine.addY x x y ((W⁄K).toAffine.slope x x y y)) •
        (((W⁄K).toAffine.polynomialY.evalEval x y)⁻¹ • D x +
          ((W⁄K).toAffine.polynomialY.evalEval x y)⁻¹ • D x) := by
  have hu := (W⁄K).toAffine.evalEval_polynomialY_ne_zero_of_Y_ne hy
  have c := (W⁄K).toAffine.tangent_coeff (x := x) (y := y)
    (N := -(W⁄K).toAffine.polynomialX.evalEval x y) (u := (W⁄K).toAffine.polynomialY.evalEval x y)
    (by rw [evalEval_polynomialX]; ring) (evalEval_polynomialY x y) hu
  rw [derivation_addX W D, derivation_slope_self_of_Y_ne D hy, map_neg,
    derivation_evalEval_polynomialX, derivation_evalEval_polynomialY,
    h.derivation_Y_eq_smul_derivation_X D hu, slope_of_Y_ne_eq_evalEval rfl hy,
    evalEval_polynomialY ((W⁄K).toAffine.addX _ _ _)]
  linear_combination (norm := module) c • D x
theorem derivation_addX_slope [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (h₁ : (W⁄K).toAffine.Equation x₁ y₁)
    (h₂ : (W⁄K).toAffine.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = (W⁄K).toAffine.negY x₂ y₂))
    (hu₁ : x₁ ≠ x₂ → (W⁄K).toAffine.polynomialY.evalEval x₁ y₁ ≠ 0)
    (hu₂ : x₁ ≠ x₂ → (W⁄K).toAffine.polynomialY.evalEval x₂ y₂ ≠ 0) :
    D ((W⁄K).toAffine.addX x₁ x₂ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂)) =
      (W⁄K).toAffine.polynomialY.evalEval
          ((W⁄K).toAffine.addX x₁ x₂ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂))
          ((W⁄K).toAffine.addY x₁ x₂ y₁ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂)) •
        (((W⁄K).toAffine.polynomialY.evalEval x₁ y₁)⁻¹ • D x₁ +
          ((W⁄K).toAffine.polynomialY.evalEval x₂ y₂)⁻¹ • D x₂) := by
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · obtain rfl : y₁ = y₂ := (W⁄K).toAffine.Y_eq_of_Y_ne h₁ h₂ rfl fun hy ↦ hxy ⟨rfl, hy⟩
    exact derivation_addX_slope_of_Y_ne D h₁ fun hy ↦ hxy ⟨rfl, hy⟩
  · exact derivation_addX_slope_of_X_ne D h₁ h₂ hx (hu₁ hx) (hu₂ hx)
theorem inv_smul_derivation_addX_slope [DecidableEq K] {x₁ x₂ y₁ y₂ : K}
    (h₁ : (W⁄K).toAffine.Equation x₁ y₁) (h₂ : (W⁄K).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (W⁄K).toAffine.negY x₂ y₂))
    (hu₁ : x₁ ≠ x₂ → (W⁄K).toAffine.polynomialY.evalEval x₁ y₁ ≠ 0)
    (hu₂ : x₁ ≠ x₂ → (W⁄K).toAffine.polynomialY.evalEval x₂ y₂ ≠ 0)
    (hu₃ : (W⁄K).toAffine.polynomialY.evalEval
      ((W⁄K).toAffine.addX x₁ x₂ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂))
      ((W⁄K).toAffine.addY x₁ x₂ y₁ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂)) ≠ 0) :
    ((W⁄K).toAffine.polynomialY.evalEval
        ((W⁄K).toAffine.addX x₁ x₂ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂))
        ((W⁄K).toAffine.addY x₁ x₂ y₁ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂)))⁻¹ •
      D ((W⁄K).toAffine.addX x₁ x₂ ((W⁄K).toAffine.slope x₁ x₂ y₁ y₂)) =
      ((W⁄K).toAffine.polynomialY.evalEval x₁ y₁)⁻¹ • D x₁ +
        ((W⁄K).toAffine.polynomialY.evalEval x₂ y₂)⁻¹ • D x₂ := by
  rw [derivation_addX_slope D h₁ h₂ hxy hu₁ hu₂, smul_smul, inv_mul_cancel₀ hu₃, one_smul]
end Field
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion
section
section
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] {W : Affine R} {e t x y : R}
theorem evalEval_polynomialY_eq_zero_iff : W.polynomialY.evalEval x y = 0 ↔ y = W.negY x y := by
  rw [← W.sub_negY, sub_eq_zero]
theorem Y_eq_of_evalEval_polynomialY_eq_zero [IsReduced R] (hT : W.Equation e t)
    (hψ : W.polynomialY.evalEval e t = 0) {t₀ : R} (hT₀ : W.Equation e t₀) : t₀ = t := by
  rw [equation_iff] at hT hT₀
  rw [evalEval_polynomialY] at hψ
  refine sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := 2) ?_)
  linear_combination hT₀ - hT - (t₀ - t) * hψ
theorem X_ne_of_evalEval_polynomialY_ne_zero [IsReduced R] (hT : W.Equation e t)
    (hψ : W.polynomialY.evalEval e t = 0) (h : W.Equation x y)
    (hy : W.polynomialY.evalEval x y ≠ 0) : x ≠ e := by
  rintro rfl
  obtain rfl := Y_eq_of_evalEval_polynomialY_eq_zero hT hψ h
  exact hy hψ
theorem evalEval_polynomialX_add_evalEval_polynomialX [NoZeroDivisors R] {e₀ t₀ : R}
    (hT : W.Equation e t) (hψ : W.polynomialY.evalEval e t = 0) (hT₀ : W.Equation e₀ t₀)
    (hψ₀ : W.polynomialY.evalEval e₀ t₀ = 0) (he : e₀ ≠ e) :
    W.polynomialX.evalEval e t + W.polynomialX.evalEval e₀ t₀ = -(e - e₀) ^ 2 := by
  rw [equation_iff] at hT hT₀
  rw [evalEval_polynomialY] at hψ hψ₀
  rw [evalEval_polynomialX, evalEval_polynomialX]
  apply mul_left_cancel₀ (sub_ne_zero.2 he)
  linear_combination 2 * hT₀ - 2 * hT - (t₀ - t) * hψ - (t₀ - t) * hψ₀
end WeierstrassCurve.Affine
end
end
