import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RepresentationTheory.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T35

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Verschiebung.Basic
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]
theorem fieldRange_mulByIntIsogenyOfNeZero_le_fieldRange_relativeFrobeniusIsogeny :
    (mulByIntIsogenyOfNeZero W (n := p) (mod_cast expChar_ne_zero F p)).fieldPullback.fieldRange ≤
      (relativeFrobeniusIsogeny p W).fieldPullback.fieldRange := by
  have hdvd : p ∣ (mulByIntIsogenyOfNeZero W (n := p)
      (mod_cast expChar_ne_zero F p)).inseparableDegree := by
    rcases ‹ExpChar F p› with _ | ⟨hp⟩
    · exact one_dvd _
    · exact dvd_inseparableDegree_mulByIntIsogeny W p _ (by simp)
  have h := (fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff p _ (n := 1)).2
    (by rwa [pow_one])
  rwa [fieldRange_iterateRelativeFrobeniusIsogeny, pow_one,
    ← fieldRange_relativeFrobeniusIsogeny] at h
theorem existsUnique_comp_relativeFrobeniusIsogeny_eq_mulByIntIsogenyOfNeZero :
    ∃! χ : Isogeny (W.map (frobenius F p)) W, χ.comp (relativeFrobeniusIsogeny p W) =
      mulByIntIsogenyOfNeZero W (n := p) (mod_cast expChar_ne_zero F p) :=
  (existsUnique_comp_eq_iff_fieldRange_le _ _).2
    (fieldRange_mulByIntIsogenyOfNeZero_le_fieldRange_relativeFrobeniusIsogeny p W)
noncomputable def verschiebungIsogeny : Isogeny (W.map (frobenius F p)) W :=
  (existsUnique_comp_relativeFrobeniusIsogeny_eq_mulByIntIsogenyOfNeZero p W).exists.choose
@[simp]
theorem verschiebungIsogeny_comp_relativeFrobeniusIsogeny :
    (verschiebungIsogeny p W).comp (relativeFrobeniusIsogeny p W) =
      mulByIntIsogenyOfNeZero W (n := p) (mod_cast expChar_ne_zero F p) :=
  (existsUnique_comp_relativeFrobeniusIsogeny_eq_mulByIntIsogenyOfNeZero p W).exists.choose_spec
theorem eq_verschiebungIsogeny_iff_comp_eq {χ : Isogeny (W.map (frobenius F p)) W} :
    χ = verschiebungIsogeny p W ↔ χ.comp (relativeFrobeniusIsogeny p W) =
      mulByIntIsogenyOfNeZero W (n := p) (mod_cast expChar_ne_zero F p) :=
  ⟨fun h ↦ h ▸ verschiebungIsogeny_comp_relativeFrobeniusIsogeny p W, fun h ↦
    comp_right_injective _ (h.trans (verschiebungIsogeny_comp_relativeFrobeniusIsogeny p W).symm)⟩
@[simp]
theorem dual_relativeFrobeniusIsogeny :
    (relativeFrobeniusIsogeny p W).dual = verschiebungIsogeny p W :=
  (eq_verschiebungIsogeny_iff_comp_eq p W).2 <| by
    rw [dual_comp, mulByIntIsogeny_inj, degree_relativeFrobeniusIsogeny]
@[simp]
theorem degree_verschiebungIsogeny : (verschiebungIsogeny p W).degree = p := by
  have h := congrArg degree (verschiebungIsogeny_comp_relativeFrobeniusIsogeny p W)
  rw [degree_comp, degree_relativeFrobeniusIsogeny, degree_mulByIntIsogenyOfNeZero,
    Int.natAbs_natCast, sq] at h
  exact Nat.eq_of_mul_eq_mul_right (expChar_pos F p) h
theorem relativeFrobeniusIsogeny_comp_verschiebungIsogeny :
    (relativeFrobeniusIsogeny p W).comp (verschiebungIsogeny p W) =
      mulByIntIsogenyOfNeZero (W.map (frobenius F p)) (n := p) (mod_cast expChar_ne_zero F p) :=
  comp_right_inj.mp <| by
    rw [comp_assoc, verschiebungIsogeny_comp_relativeFrobeniusIsogeny,
      comp_mulByIntIsogenyOfNeZero]
theorem separableDegree_verschiebungIsogeny :
    (verschiebungIsogeny p W).separableDegree =
      (mulByIntIsogenyOfNeZero W (n := p) (mod_cast expChar_ne_zero F p)).separableDegree := by
  rw [← verschiebungIsogeny_comp_relativeFrobeniusIsogeny, separableDegree_comp,
    separableDegree_relativeFrobeniusIsogeny, mul_one]
theorem isSeparable_or_isPurelyInseparable_verschiebungIsogeny :
    Algebra.IsSeparable (verschiebungIsogeny p W).fieldPullback.fieldRange
        (W.map (frobenius F p)).FunctionField ∨
      IsPurelyInseparable (verschiebungIsogeny p W).fieldPullback.fieldRange
        (W.map (frobenius F p)).FunctionField := by
  rw [← inseparableDegree_eq_one_iff_isSeparable, ← separableDegree_eq_one_iff_isPurelyInseparable]
  have h := (verschiebungIsogeny p W).separableDegree_mul_inseparableDegree
  rw [degree_verschiebungIsogeny] at h
  rcases ‹ExpChar F p› with _ | ⟨hp⟩
  · exact .inl (Nat.eq_one_of_mul_eq_one_left h)
  · rcases hp.eq_one_or_self_of_dvd _ (Dvd.intro _ h) with h₁ | h₁
    · exact .inr h₁
    · rw [h₁] at h
      exact .inl (Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (mul_one p).symm))
theorem ofIsogeny_verschiebungIsogeny_comp_ofIsogeny_relativeFrobeniusIsogeny :
    (Hom.ofIsogeny (verschiebungIsogeny p W)).comp (Hom.ofIsogeny (relativeFrobeniusIsogeny p W)) =
      p • Hom.id W := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, verschiebungIsogeny_comp_relativeFrobeniusIsogeny,
    ofIsogeny_mulByIntIsogeny, natCast_zsmul]
theorem ofIsogeny_relativeFrobeniusIsogeny_comp_ofIsogeny_verschiebungIsogeny :
    (Hom.ofIsogeny (relativeFrobeniusIsogeny p W)).comp (Hom.ofIsogeny (verschiebungIsogeny p W)) =
      p • Hom.id (W.map (frobenius F p)) := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, relativeFrobeniusIsogeny_comp_verschiebungIsogeny,
    ofIsogeny_mulByIntIsogeny, natCast_zsmul]
@[simp]
theorem pointMap_verschiebungIsogeny_pointMap_relativeFrobeniusIsogeny [DecidableEq F]
    (P : W.Point) :
    (Hom.ofIsogeny (verschiebungIsogeny p W)).pointMap
        ((Hom.ofIsogeny (relativeFrobeniusIsogeny p W)).pointMap P) = p • P := by
  rw [← Hom.comp_pointMap, ofIsogeny_verschiebungIsogeny_comp_ofIsogeny_relativeFrobeniusIsogeny,
    Hom.nsmul_pointMap, Hom.id_pointMap]
@[simp]
theorem pointMap_relativeFrobeniusIsogeny_pointMap_verschiebungIsogeny [DecidableEq F]
    (Q : (W.map (frobenius F p)).Point) :
    (Hom.ofIsogeny (relativeFrobeniusIsogeny p W)).pointMap
        ((Hom.ofIsogeny (verschiebungIsogeny p W)).pointMap Q) = p • Q := by
  rw [← Hom.comp_pointMap, ofIsogeny_relativeFrobeniusIsogeny_comp_ofIsogeny_verschiebungIsogeny,
    Hom.nsmul_pointMap, Hom.id_pointMap]
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality
section
section
open Polynomial WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p]
  {W₁ W₂ : WeierstrassCurve.Affine F}
@[simp]
theorem iterateRelativeFrobeniusIsogeny_map {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine F) (n : ℕ) (f : F →+* K) :
    let := expChar_of_injective_ringHom f.injective p
    let e : (W.map (iterateFrobenius F p n)).map f =
        (W.map f).map (iterateFrobenius K p n) :=
      congrArg W.map (f.iterateFrobenius_comm p n)
    (e ▸ (iterateRelativeFrobeniusIsogeny p W n).map f) =
      iterateRelativeFrobeniusIsogeny p (W.map f) n := by
  let := expChar_of_injective_ringHom f.injective p
  apply eq_of_pullback_coords
  · simp [iterateRelativeFrobeniusPullback_apply, CoordinateRing.iterateRelativeFrobenius_of]
  · simp [iterateRelativeFrobeniusPullback_apply]
@[simp]
theorem relativeFrobeniusIsogeny_map {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    let := expChar_of_injective_ringHom f.injective p
    let e : (W.map (frobenius F p)).map f = (W.map f).map (frobenius K p) :=
      congrArg W.map (f.frobenius_comm p)
    (e ▸ (relativeFrobeniusIsogeny p W).map f) =
      relativeFrobeniusIsogeny p (W.map f) := by
  let := expChar_of_injective_ringHom f.injective p
  have h := iterateRelativeFrobeniusIsogeny_map p W 1 f
  simp only [iterateRelativeFrobeniusIsogeny_one] at h
  have eF := iterateFrobenius_one (R := F) p
  have eK := iterateFrobenius_one (R := K) p
  have c := f.iterateFrobenius_comm p 1
  change (congrArg W.map c ▸
    (congrArg W.map eF.symm ▸ relativeFrobeniusIsogeny p W).map f) =
      (congrArg (W.map f).map eK.symm ▸ relativeFrobeniusIsogeny p (W.map f)) at h
  generalize hF : iterateFrobenius F p 1 = g at eF c h
  generalize hK : iterateFrobenius K p 1 = k at eK c h
  cases eF
  cases eK
  exact h
@[simp]
theorem degree_relativeFrobeniusIsogeny_map {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    ((relativeFrobeniusIsogeny p W).map f).degree = p := by
  let := expChar_of_injective_ringHom f.injective p
  have key : ∀ {V : WeierstrassCurve.Affine K} (e : (W.map (frobenius F p)).map f = V)
      (ψ : Isogeny (W.map f) V), e ▸ (relativeFrobeniusIsogeny p W).map f = ψ →
        ((relativeFrobeniusIsogeny p W).map f).degree = ψ.degree := by
    rintro V rfl ψ rfl
    rfl
  exact (key _ _ (relativeFrobeniusIsogeny_map p W f)).trans
    (degree_relativeFrobeniusIsogeny p (W.map f))
@[simp]
theorem separableDegree_relativeFrobeniusIsogeny_map {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    ((relativeFrobeniusIsogeny p W).map f).separableDegree = 1 := by
  let := expChar_of_injective_ringHom f.injective p
  have key : ∀ {V : WeierstrassCurve.Affine K} (e : (W.map (frobenius F p)).map f = V)
      (ψ : Isogeny (W.map f) V), e ▸ (relativeFrobeniusIsogeny p W).map f = ψ →
        ((relativeFrobeniusIsogeny p W).map f).separableDegree = ψ.separableDegree := by
    rintro V rfl ψ rfl
    rfl
  exact (key _ _ (relativeFrobeniusIsogeny_map p W f)).trans
    (separableDegree_relativeFrobeniusIsogeny p (W.map f))
@[simp]
theorem iterateRelativeFrobeniusIsogeny_comp (φ : Isogeny W₁ W₂) (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W₂ n).comp φ =
      (φ.map (iterateFrobenius F p n)).comp (iterateRelativeFrobeniusIsogeny p W₁ n) := by
  apply Isogeny.ext
  apply CoordinateRing.algHom_ext
  · simp [comp_pullback, iterateRelativeFrobeniusPullback_apply,
      CoordinateRing.iterateRelativeFrobenius_of]
  · simp [comp_pullback, iterateRelativeFrobeniusPullback_apply]
@[simp]
theorem relativeFrobeniusIsogeny_comp (φ : Isogeny W₁ W₂) :
    (relativeFrobeniusIsogeny p W₂).comp φ =
      (φ.map (frobenius F p)).comp (relativeFrobeniusIsogeny p W₁) := by
  have h := iterateRelativeFrobeniusIsogeny_comp p φ 1
  simp only [iterateRelativeFrobeniusIsogeny_one] at h
  have e := iterateFrobenius_one (R := F) p
  change (congrArg W₂.map e.symm ▸ relativeFrobeniusIsogeny p W₂).comp φ =
    (φ.map (iterateFrobenius F p 1)).comp
      (congrArg W₁.map e.symm ▸ relativeFrobeniusIsogeny p W₁) at h
  generalize hf : iterateFrobenius F p 1 = f at e h
  cases e
  exact h
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
section
section
open TauCeti.Isogeny WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (W : WeierstrassCurve K) [W.IsElliptic]
private theorem not_isSeparable_verschiebungIsogeny_of_separableDegree_eq_one (hp : p.Prime)
    (hV : (verschiebungIsogeny p W.toAffine).separableDegree = 1) :
    ¬Algebra.IsSeparable (verschiebungIsogeny p W.toAffine).fieldPullback.fieldRange
      (W.map (frobenius K p)).toAffine.FunctionField := fun _ ↦ by
  have h := (verschiebungIsogeny p W.toAffine).separableDegree_mul_inseparableDegree
  rw [hV, inseparableDegree_eq_one_of_isSeparable, degree_verschiebungIsogeny] at h
  exact hp.one_lt.ne h
open scoped Classical in
private theorem separableDegree_mulByIntIsogenyOfNeZero_eq_one_of_isSupersingular
    (hW : W.IsSupersingular p) :
    (mulByIntIsogenyOfNeZero W.toAffine (n := p)
      (mod_cast expChar_ne_zero K p)).separableDegree = 1 := by
  set φ := mulByIntIsogenyOfNeZero W.toAffine (n := p) (mod_cast expChar_ne_zero K p)
  set Ω := AlgebraicClosure W.toAffine.FunctionField
  have htors := (W.isSupersingular_iff_of_isAlgClosed (expChar_ne_zero K p) Ω).1 hW
  have : Subsingleton (Field.Emb φ.fieldPullback.fieldRange W.toAffine.FunctionField) := by
    refine ⟨fun σ τ ↦ AlgHom.restrictScalars_injective K
      (map_genericPoint_injective W.toAffine ?_)⟩
    have hdiff := zsmul_map_sub_map_genericPoint_eq_zero W.toAffine _ (σ.restrictScalars K)
      (τ.restrictScalars K) fun z hz ↦ by
        simpa using (σ.commutes ⟨z, hz⟩).trans (τ.commutes ⟨z, hz⟩).symm
    have hmem : Point.map (σ.restrictScalars K) (genericPoint W.toAffine) -
        Point.map (τ.restrictScalars K) (genericPoint W.toAffine) ∈
          AddSubgroup.torsionBy (W.baseChange Ω).toAffine.Point p :=
      AddSubgroup.torsionBy.nsmul_iff.2 (by exact_mod_cast hdiff)
    rw [htors, AddSubgroup.mem_bot, sub_eq_zero] at hmem
    exact hmem
  rw [separableDegree_def, Field.finSepDegree]
  exact Nat.card_eq_one_iff_unique.2 ⟨this, inferInstance⟩
open scoped Classical in
private theorem isSupersingular_of_separableDegree_verschiebungIsogeny_eq_one
    (hV : (verschiebungIsogeny p W.toAffine).separableDegree = 1) : W.IsSupersingular p := by
  set ι := algebraMap K (AlgebraicClosure K)
  set V := verschiebungIsogeny p W.toAffine
  set Fr := relativeFrobeniusIsogeny p W.toAffine
  have hp : (p : ℤ) ≠ 0 := mod_cast expChar_ne_zero K p
  have hcomp : (V.map ι).comp (Fr.map ι) = mulByIntIsogenyOfNeZero (W.map ι) hp := by
    rw [← TauCeti.Isogeny.comp_map, verschiebungIsogeny_comp_relativeFrobeniusIsogeny,
      mulByIntIsogeny_map]
  have hdeg : (V.map ι).degree = p := by
    have h := congrArg TauCeti.Isogeny.degree hcomp
    rw [degree_comp, degree_relativeFrobeniusIsogeny_map, degree_mulByIntIsogenyOfNeZero,
      Int.natAbs_natCast, sq] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (expChar_ne_zero K p)) h
  have hsep : (V.map ι).separableDegree = 1 := by
    have hdvd := Dvd.intro _ (V.map ι).separableDegree_mul_inseparableDegree
    rw [hdeg] at hdvd
    rcases ‹ExpChar K p› with _ | ⟨hprime⟩
    · exact Nat.dvd_one.1 hdvd
    refine (hprime.eq_one_or_self_of_dvd _ hdvd).resolve_right fun hsp ↦ ?_
    have hins : (V.map ι).inseparableDegree = 1 := by
      have h := (V.map ι).separableDegree_mul_inseparableDegree
      rw [hsp, hdeg] at h
      exact (Nat.mul_eq_left hprime.ne_zero).1 h
    exact not_isSeparable_verschiebungIsogeny_of_separableDegree_eq_one p W hprime hV
      ((isSeparable_map_iff V ι).1 ((V.map ι).inseparableDegree_eq_one_iff_isSeparable.1 hins))
  have hker : (mulByIntIsogenyOfNeZero (W.map ι) hp).ker = ⊥ := by
    refine ker_eq_bot_of_separableDegree_eq_one ?_
    rw [← hcomp, separableDegree_comp, hsep, separableDegree_relativeFrobeniusIsogeny_map]
  rw [ker_mulByIntIsogeny_eq_torsionBy, Affine.baseChange_self] at hker
  exact (W.isSupersingular_iff_of_isAlgClosed (expChar_ne_zero K p) (AlgebraicClosure K)).2 hker
theorem isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one :
    W.IsSupersingular p ↔ (mulByIntIsogenyOfNeZero W.toAffine (n := p)
      (mod_cast expChar_ne_zero K p)).separableDegree = 1 := by
  refine ⟨separableDegree_mulByIntIsogenyOfNeZero_eq_one_of_isSupersingular p W, fun h ↦ ?_⟩
  exact isSupersingular_of_separableDegree_verschiebungIsogeny_eq_one p W
    ((separableDegree_verschiebungIsogeny p W.toAffine).trans h)
theorem isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one {k : ℕ}
    (hk : k ≠ 0) :
    W.IsSupersingular p ↔ (mulByIntIsogenyOfNeZero W.toAffine
      (pow_ne_zero k (mod_cast expChar_ne_zero K p : (p : ℤ) ≠ 0))).separableDegree = 1 := by
  rw [separableDegree_mulByIntIsogenyOfNeZero_pow _ (mod_cast expChar_ne_zero K p), Nat.pow_eq_one,
    or_iff_left hk,
    isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one]
theorem isSupersingular_iff_isPurelyInseparable_verschiebungIsogeny :
    W.IsSupersingular p ↔ IsPurelyInseparable
      (verschiebungIsogeny p W.toAffine).fieldPullback.fieldRange
      (W.map (frobenius K p)).toAffine.FunctionField := by
  rw [← separableDegree_eq_one_iff_isPurelyInseparable, separableDegree_verschiebungIsogeny,
    isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one]
theorem isOrdinary_iff_isSeparable_verschiebungIsogeny (hp : p.Prime) :
    W.IsOrdinary p ↔ Algebra.IsSeparable
      (verschiebungIsogeny p W.toAffine).fieldPullback.fieldRange
      (W.map (frobenius K p)).toAffine.FunctionField := by
  rw [← not_isSupersingular, isSupersingular_iff_isPurelyInseparable_verschiebungIsogeny]
  exact ⟨(isSeparable_or_isPurelyInseparable_verschiebungIsogeny p W.toAffine).resolve_right,
    fun hsep hpi ↦ not_isSeparable_verschiebungIsogeny_of_separableDegree_eq_one p W hp
      ((separableDegree_eq_one_iff_isPurelyInseparable _).2 hpi) hsep⟩
theorem isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_eq (hp : p.Prime) :
    W.IsOrdinary p ↔ (mulByIntIsogenyOfNeZero W.toAffine (n := p)
      (mod_cast expChar_ne_zero K p)).separableDegree = p := by
  rw [isOrdinary_iff_isSeparable_verschiebungIsogeny p W hp, ← separableDegree_verschiebungIsogeny,
    ← separableDegree_eq_degree_iff_isSeparable, degree_verschiebungIsogeny]
theorem isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq (hp : p.Prime) {k : ℕ}
    (hk : k ≠ 0) :
    W.IsOrdinary p ↔ (mulByIntIsogenyOfNeZero W.toAffine
      (pow_ne_zero k (mod_cast expChar_ne_zero K p : (p : ℤ) ≠ 0))).separableDegree = p ^ k := by
  rw [separableDegree_mulByIntIsogenyOfNeZero_pow _ (mod_cast expChar_ne_zero K p),
    Nat.pow_left_injective hk |>.eq_iff,
    isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_eq p W hp]
open scoped Classical in
theorem natCard_torsionBy_le : Nat.card (AddSubgroup.torsionBy W.toAffine.Point p) ≤ p := by
  have h := (mulByIntIsogenyOfNeZero W.toAffine
    (mod_cast expChar_ne_zero K p : (p : ℤ) ≠ 0)).card_ker_le_separableDegree
  rw [ker_mulByIntIsogeny_eq_torsionBy, Affine.baseChange_self,
    ← separableDegree_verschiebungIsogeny] at h
  refine h.trans (Nat.le_of_dvd (expChar_pos K p) ?_)
  have hV := (verschiebungIsogeny p W.toAffine).separableDegree_mul_inseparableDegree
  rw [degree_verschiebungIsogeny] at hV
  exact Dvd.intro _ hV
open scoped Classical in
theorem torsionBy_eq_zmultiples {Q : W.toAffine.Point} (hQ : p • Q = 0) (hQ₀ : Q ≠ 0) :
    AddSubgroup.torsionBy W.toAffine.Point p = AddSubgroup.zmultiples Q := by
  have hp : p.Prime := (expChar_is_prime_or_one K p).resolve_right fun h ↦ by
    subst h
    exact hQ₀ (by simpa using hQ)
  have := W.finite_torsionBy (mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
  refine (AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.2
    ((Submodule.mem_torsionBy_iff _ _).2 (by rwa [natCast_zsmul]))) ?_).symm
  rw [Nat.card_zmultiples, addOrderOf_eq_prime (hp := ⟨hp⟩) hQ hQ₀]
  exact natCard_torsionBy_le p W
open scoped Classical in
theorem natCard_torsionBy_lt (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) (hpn : (p : ℤ) ∣ n) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point n) < n.natAbs ^ 2 := by
  obtain ⟨k, rfl⟩ := hpn
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  have := W.finite_torsionBy (mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
  have := W.finite_torsionBy hk
  have hk' : Nat.card (AddSubgroup.torsionBy W.toAffine.Point k) ≤ k.natAbs ^ 2 := by
    have h := (mulByIntIsogenyOfNeZero W.toAffine hk).card_ker_le_degree
    rwa [ker_mulByIntIsogeny_eq_torsionBy, Affine.baseChange_self,
      degree_mulByIntIsogenyOfNeZero] at h
  let φ := (zsmulAddGroupHom k).comp
    (AddSubgroup.torsionBy W.toAffine.Point ((p : ℤ) * k)).subtype
  have hker : Nat.card φ.ker ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point k) :=
    Nat.card_le_card_of_injective
      (fun x ↦ ⟨x.1.1, (Submodule.mem_torsionBy_iff _ _).2 (AddMonoidHom.mem_ker.1 x.2)⟩)
      fun x y hxy ↦ Subtype.ext (Subtype.ext congr(($hxy).1))
  have hrange : Nat.card φ.range ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) := by
    refine AddSubgroup.card_le_of_le ?_
    rintro _ ⟨x, rfl⟩
    have hx := (Submodule.mem_torsionBy_iff _ _).1 x.2
    exact (Submodule.mem_torsionBy_iff _ _).2 (by simpa [φ, smul_smul, mul_comm] using hx)
  have hcard := TauCeti.CompatE.addSubgroup_card_ker_mul_card_range φ
  have hp' := natCard_torsionBy_le p W
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  calc Nat.card (AddSubgroup.torsionBy W.toAffine.Point ((p : ℤ) * k))
      ≤ k.natAbs ^ 2 * p := by
        rw [← hcard]
        exact Nat.mul_le_mul (hker.trans hk') (hrange.trans (by simpa using hp'))
    _ < (p * k.natAbs) ^ 2 := by
        have h1 := hp.two_le
        have h2 : 0 < k.natAbs := Int.natAbs_pos.2 hk
        nlinarith
end WeierstrassCurve
end
end

-- TauCeti.RingTheory.GradedAlgebra.Quotient
section
section
namespace TauCeti.GradedAlgebra
variable {ι R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) (I : Ideal A) [I.IsTwoSided]
noncomputable def quotientPiece (i : ι) : Submodule R (A ⧸ I) :=
  (𝒜 i).map (Ideal.Quotient.mkₐ R I).toLinearMap
theorem quotientPiece_def (i : ι) :
    quotientPiece 𝒜 I i = (𝒜 i).map (Ideal.Quotient.mkₐ R I).toLinearMap := (rfl)
instance finite_quotientPiece (𝒜 : ι → Submodule R A) (I : Ideal A) [I.IsTwoSided] (n : ι)
    [Module.Finite R (𝒜 n)] : Module.Finite R (quotientPiece 𝒜 I n) := by
  rw [quotientPiece_def]
  infer_instance
@[simp]
theorem finrank_quotientPiece_bot (𝒜 : ι → Submodule R A) (n : ι) :
    Module.finrank R (quotientPiece 𝒜 ⊥ n) = Module.finrank R (𝒜 n) := by
  have hmap : (quotientPiece 𝒜 ⊥ n).map (AlgEquiv.quotientBot R A).toLinearMap = 𝒜 n := by
    simp only [quotientPiece_def, ← Submodule.map_comp]
    have hc : (AlgEquiv.quotientBot R A).toLinearMap.comp
        (Ideal.Quotient.mkₐ R ⊥).toLinearMap = LinearMap.id := by
      ext x
      exact RingEquiv.quotientBot_mk x
    rw [hc, Submodule.map_id]
  exact ((AlgEquiv.quotientBot R A).toLinearEquiv.finrank_map_eq _).symm.trans
    (congrArg (fun p : Submodule R A ↦ Module.finrank R p) hmap)
@[simp]
theorem mem_quotientPiece_iff {i : ι} {x : A ⧸ I} :
    x ∈ quotientPiece 𝒜 I i ↔ ∃ y ∈ 𝒜 i, Ideal.Quotient.mk I y = x :=
  Submodule.mem_map
theorem mk_mem_quotientPiece {i : ι} {y : A} (hy : y ∈ 𝒜 i) :
    Ideal.Quotient.mk I y ∈ quotientPiece 𝒜 I i :=
  Submodule.mem_map.2 ⟨y, hy, rfl⟩
theorem apply_mem_quotientPiece (T : A →ₗ[R] A) (Q : (A ⧸ I) →ₗ[R] (A ⧸ I))
    (hT : ∀ i x, x ∈ 𝒜 i → T x ∈ 𝒜 i)
    (hQ : ∀ x, Q (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (T x))
    (i : ι) (x : A ⧸ I) (hx : x ∈ quotientPiece 𝒜 I i) :
    Q x ∈ quotientPiece 𝒜 I i := by
  obtain ⟨y, hy, rfl⟩ := (mem_quotientPiece_iff 𝒜 I).mp hx
  rw [hQ]
  exact mk_mem_quotientPiece 𝒜 I (hT i y hy)
theorem quotientPiece_eq_span_image {i : ι} {s : Set A} (hs : 𝒜 i = Submodule.span R s) :
    quotientPiece 𝒜 I i = Submodule.span R ((Ideal.Quotient.mk I) '' s) := by
  rw [quotientPiece_def, hs, Submodule.map_span]
  simp only [AlgHom.coe_toLinearMap, Ideal.Quotient.mkₐ_eq_mk]
theorem quotientPiece_le_iff_of_eq_span {i : ι} {s : Set A} (hs : 𝒜 i = Submodule.span R s)
    {N : Submodule R (A ⧸ I)} :
    quotientPiece 𝒜 I i ≤ N ↔ ∀ z ∈ s, Ideal.Quotient.mk I z ∈ N := by
  simp [quotientPiece_eq_span_image 𝒜 I hs, Submodule.span_le, Set.subset_def]
theorem quotientPiece_eq_bot_iff {i : ι} : quotientPiece 𝒜 I i = ⊥ ↔ ∀ y ∈ 𝒜 i, y ∈ I := by
  simp [← le_bot_iff, quotientPiece_def, IsConcreteLE.le_iff, Ideal.Quotient.eq_zero_iff_mem]
theorem quotientPiece_mul_quotientPiece_le [Add ι] [SetLike.GradedMul 𝒜] (m n : ι) :
    quotientPiece 𝒜 I m * quotientPiece 𝒜 I n ≤ quotientPiece 𝒜 I (m + n) := by
  simp only [quotientPiece, ← Submodule.map_mul (𝒜 m) (𝒜 n) (Ideal.Quotient.mkₐ R I)]
  exact Submodule.map_mono (Submodule.mul_le.2 fun _ hx _ hy => SetLike.mul_mem_graded hx hy)
theorem mul_mem_quotientPiece [Add ι] [SetLike.GradedMul 𝒜] {m n : ι} {x y : A ⧸ I}
    (hx : x ∈ quotientPiece 𝒜 I m) (hy : y ∈ quotientPiece 𝒜 I n) :
    x * y ∈ quotientPiece 𝒜 I (m + n) :=
  quotientPiece_mul_quotientPiece_le 𝒜 I m n (Submodule.mul_mem_mul hx hy)
instance [AddMonoid ι] [SetLike.GradedMonoid 𝒜] : SetLike.GradedMonoid (quotientPiece 𝒜 I) where
  one_mem := mk_mem_quotientPiece 𝒜 I SetLike.GradedOne.one_mem
  mul_mem _ _ _ _ hx hy := mul_mem_quotientPiece 𝒜 I hx hy
theorem iSup_quotientPiece_eq_top (h𝒜 : ⨆ i, 𝒜 i = ⊤) : ⨆ i, quotientPiece 𝒜 I i = ⊤ := by
  simp only [quotientPiece]
  rw [← Submodule.map_iSup, h𝒜, Submodule.map_top, LinearMap.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective R I
end TauCeti.GradedAlgebra
namespace TauCeti.GradedAlgebra
variable {ι k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]
theorem map_quotientPiece_quotientPiece (𝒜 : ι → Submodule k A) (I J : Ideal A) (n : ι) :
    (quotientPiece (quotientPiece 𝒜 I) (J.map (Ideal.Quotient.mkₐ k I)) n).map
        (DoubleQuot.quotQuotEquivQuotSupₐ k I J).toLinearMap =
      quotientPiece 𝒜 (I ⊔ J) n := by
  simp only [quotientPiece_def, ← Submodule.map_comp]
  apply congrArg (fun f : A →ₗ[k] A ⧸ (I ⊔ J) ↦ (𝒜 n).map f)
  ext x
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    DoubleQuot.coe_quotQuotEquivQuotSupₐ]
  exact DoubleQuot.quotQuotEquivQuotSup_quotQuotMk I J x
end TauCeti.GradedAlgebra
end
end

-- TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
section
section
namespace TauCeti.GradedAlgebra
open scoped DirectSum
variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (I : Ideal A) [I.IsTwoSided]
theorem isInternal_quotientPiece (hI : I.IsHomogeneous 𝒜) :
    DirectSum.IsInternal (quotientPiece 𝒜 I) := by
  let p (i : ι) : A ⧸ I →+ A ⧸ I :=
    QuotientAddGroup.map I.toAddSubgroup I.toAddSubgroup (GradedRing.proj 𝒜 i)
      (fun x hx => hI.mem_iff.mp hx i)
  have hp_mk (i : ι) (a : A) :
      p i (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (GradedRing.proj 𝒜 i a) :=
    QuotientAddGroup.map_mk I.toAddSubgroup I.toAddSubgroup (GradedRing.proj 𝒜 i) _ a
  have hp (i j : ι) (x : quotientPiece 𝒜 I j) :
      p i x = if i = j then (x : A ⧸ I) else 0 := by
    obtain ⟨a, ha, hqa⟩ := (mem_quotientPiece_iff 𝒜 I).mp x.property
    rw [← hqa, hp_mk, GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 ha]
    split_ifs with hij
    · subst j
      simp
    · simp [DirectSum.of_eq_of_ne _ _ _ hij]
  have hleft (x : ⨁ i, quotientPiece 𝒜 I i) (i : ι) :
      p i (DirectSum.coeAddMonoidHom (quotientPiece 𝒜 I) x) = (x i : A ⧸ I) := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j x =>
      rw [DirectSum.coeAddMonoidHom_of, hp]
      split_ifs with hij
      · subst j
        simp
      · simp [DirectSum.of_eq_of_ne _ _ _ hij]
    | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
  constructor
  · intro x y hxy
    ext i
    rw [← hleft x i, ← hleft y i, hxy]
  · exact (LinearMap.range_eq_top).mp (DirectSum.range_coeLinearMap.trans
      (iSup_quotientPiece_eq_top 𝒜 I (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top))
theorem iSupIndep_quotientPiece (hI : I.IsHomogeneous 𝒜) : iSupIndep (quotientPiece 𝒜 I) :=
  (isInternal_quotientPiece 𝒜 I hI).submodule_iSupIndep
noncomputable abbrev gradedAlgebraQuotientPiece (hI : I.IsHomogeneous 𝒜) :
    GradedAlgebra (quotientPiece 𝒜 I) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_quotientPiece 𝒜 I hI)
end TauCeti.GradedAlgebra
namespace HomogeneousIdeal
variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [CommRing A] [Algebra R A]
  {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
noncomputable abbrev quotientGrading (I : HomogeneousIdeal 𝒜) : ι → Submodule R (A ⧸ I.toIdeal) :=
  TauCeti.GradedAlgebra.quotientPiece 𝒜 I.toIdeal
noncomputable instance (I : HomogeneousIdeal 𝒜) : GradedAlgebra I.quotientGrading :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.toIdeal I.isHomogeneous
end HomogeneousIdeal
end
end

-- TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
section
section
section
namespace HomogeneousLocalization
end HomogeneousLocalization
open HomogeneousLocalization
variable {ι A B R σ τ : Type*} [CommRing A] [CommRing B] [CommRing R] [SetLike σ A]
  [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B] [AddCommMonoid ι] [DecidableEq ι]
  {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ]
variable (𝒜) in
noncomputable def HomogeneousLocalization.Away.lift (φ : A →+* R) {f : A} (hf : IsUnit (φ f)) : Away 𝒜 f →+* R :=
  (IsLocalization.Away.lift f hf).comp (algebraMap (Away 𝒜 f) (Localization.Away f))
private theorem HomogeneousLocalization.Away.lift_apply (φ : A →+* R) {f : A} (hf : IsUnit (φ f)) (z : Away 𝒜 f) :
    Away.lift 𝒜 φ hf z = IsLocalization.Away.lift f hf z.val :=
  (rfl)
@[simp]
theorem HomogeneousLocalization.Away.lift_mk (φ : A →+* R) {f : A} (hf : IsUnit (φ f)) {d : ι} (hfd : f ∈ 𝒜 d) (n : ℕ)
    (a : A) (ha : a ∈ 𝒜 (n • d)) :
    Away.lift 𝒜 φ hf (Away.mk 𝒜 hfd n a ha) = φ a * ↑(hf.unit ^ n)⁻¹ := by
  have hfn : φ (f ^ n) = ↑(hf.unit ^ n) := by
    rw [map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [Away.lift_apply, Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec, mul_left_comm, hfn, Units.mul_inv, mul_one]
@[simp]
theorem HomogeneousLocalization.Away.lift_algebraMap (φ : A →+* R) {f : A} (hf : IsUnit (φ f)) (a : 𝒜 0) :
    Away.lift 𝒜 φ hf (algebraMap (𝒜 0) (Away 𝒜 f) a) = φ a := by
  rw [Away.lift_apply, ← algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝒜 0) A, IsLocalization.Away.lift_eq,
    SetLike.GradeZero.algebraMap_apply]
@[simp]
theorem RingHom.comp_homogeneousLocalizationAwayLift {S : Type*} [CommRing S]
    (ψ : R →+* S) (φ : A →+* R)
    {f : A} (hf : IsUnit (φ f)) :
    ψ.comp (Away.lift 𝒜 φ hf) = Away.lift 𝒜 (ψ.comp φ) (hf.map ψ) := by
  unfold Away.lift
  rw [← RingHom.comp_assoc]
  congr 1
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  ext a
  simp [IsLocalization.Away.lift_eq]
theorem HomogeneousLocalization.Away.lift_comp_awayMap (φ : A →+* R) {e : ι} {f g x : A} (hg : g ∈ 𝒜 e)
    (hx : x = f * g) (hφx : IsUnit (φ x)) (hφf : IsUnit (φ f)) :
    (Away.lift 𝒜 φ hφx).comp (awayMap 𝒜 hg hx) = Away.lift 𝒜 φ hφf := by
  ext z
  rw [RingHom.comp_apply, Away.lift_apply, Away.lift_apply, val_awayMap, ← RingHom.comp_apply]
  congr 1
  refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun a ↦ ?_)
  simp [IsLocalization.Away.lift_eq]
@[simp]
theorem HomogeneousLocalization.Away.lift_comp_map (φ : B →+* R) (F : 𝒜 →+*ᵍ ℬ) {s : A} (hs : IsUnit (φ (F s))) :
    (Away.lift ℬ φ hs).comp (Away.map F s) = Away.lift 𝒜 (φ.comp F.toRingHom) (f := s) hs := by
  ext z
  have hval : (Away.map F s z).val = Localization.awayMap F.toRingHom s z.val := by
    obtain ⟨c, rfl⟩ := mk_surjective z
    simp [Away.map, HomogeneousLocalization.map_mk, Localization.mk_eq_mk',
      IsLocalization.Away.map, IsLocalization.map_mk']
  rw [RingHom.comp_apply, Away.lift_apply, Away.lift_apply, hval, ← RingHom.comp_apply]
  congr 1
  refine IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun a ↦ ?_)
  simp [IsLocalization.Away.lift_eq, IsLocalization.Away.map]
theorem HomogeneousLocalization.Away.map_surjective {F : 𝒜 →+*ᵍ ℬ} (hF : Function.Surjective F) {s : A} {d : ι}
    (hs : s ∈ 𝒜 d) : Function.Surjective (Away.map F s) := by
  intro z
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (Graded.map_mem F hs) z
  obtain ⟨a, rfl⟩ := hF b
  refine ⟨Away.mk 𝒜 hs n (DirectSum.decompose 𝒜 a (n • d)) (SetLike.coe_mem _), ?_⟩
  rw [Away.map_mk]
  congr 1
  rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ hb]
theorem HomogeneousLocalization.Away.map_surjective_of_grade_subset_range {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
    [GradedRing ℬ] {F : 𝒜 →+*ᵍ ℬ} (hF : ∀ i, 0 < i → (ℬ i : Set B) ⊆ Set.range F) {s : A}
    {d : ℕ} (hs : s ∈ 𝒜 d) (hd : 0 < d) : Function.Surjective (Away.map F s) := by
  intro z
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (Graded.map_mem F hs) z
  have hb' : b * F s ∈ ℬ ((n + 1) • d) := by
    rw [succ_nsmul]
    exact SetLike.mul_mem_graded hb (Graded.map_mem F hs)
  obtain ⟨a, ha⟩ := hF _ (by rw [smul_eq_mul]; positivity) hb'
  have hz : Away.mk ℬ (Graded.map_mem F hs) n b hb =
      Away.mk ℬ (Graded.map_mem F hs) (n + 1) (b * F s) hb' := by
    apply val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, pow_succ]; ring⟩
  refine ⟨Away.mk 𝒜 hs (n + 1) (DirectSum.decompose 𝒜 a ((n + 1) • d)) (SetLike.coe_mem _), ?_⟩
  rw [hz, Away.map_mk]
  congr 1
  rw [GradedRingHom.map_directSumDecompose, ha, DirectSum.decompose_of_mem_same ℬ hb']
theorem HomogeneousLocalization.Away.lift_eq_of_forall_mem {𝒜 : ℕ → σ} [GradedRing 𝒜] (φ ψ : A →+* R) (c : Rˣ)
    (h : ∀ n, ∀ a ∈ 𝒜 n, ψ a = c ^ n * φ a) {f : A} {d : ℕ} (hfd : f ∈ 𝒜 d)
    (hψ : IsUnit (ψ f)) (hφ : IsUnit (φ f)) :
    Away.lift 𝒜 ψ hψ = Away.lift 𝒜 φ hφ := by
  ext z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hfd z
  rw [Away.lift_mk, Away.lift_mk, Units.eq_mul_inv_iff_mul_eq, mul_assoc, mul_left_comm,
    Units.inv_mul_eq_iff_eq_mul]
  simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, h _ _ ha, h _ _ hfd, smul_eq_mul]
  ring
theorem HomogeneousLocalization.awayMap_injective {e : ι} {f g x : A} (hg : g ∈ 𝒜 e) (hx : x = f * g)
    (h : g ∈ nonZeroDivisors A) : Function.Injective (awayMap 𝒜 hg hx) := by
  intro z w hzw
  rw [ext_iff_val, val_awayMap, val_awayMap] at hzw
  refine val_injective _ <| IsLocalization.injective_of_map_algebraMap_zero (M := .powers f) _ _
    (fun a ha ↦ ?_) hzw
  rw [IsLocalization.Away.lift_eq] at ha
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq x (ha.trans (map_zero _).symm)
  rw [mul_zero, hx, mul_pow, mul_right_comm,
    mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem h k)] at hk
  exact (IsLocalization.map_eq_zero_iff (.powers f) _ a).mpr
    ⟨⟨f ^ k, pow_mem (Submonoid.mem_powers f) k⟩, hk⟩
variable (𝒜) in
instance HomogeneousLocalization.isReduced (x : Submonoid A) [IsReduced (Localization x)] :
    IsReduced (HomogeneousLocalization 𝒜 x) :=
  isReduced_of_injective (algebraMap _ (Localization x)) (val_injective x)
@[simp]
theorem HomogeneousLocalization.val_map {ι A B σ τ : Type*} [AddCommMonoid ι] [DecidableEq ι]
    [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ι → σ} {ℬ : ι → τ}
    [GradedRing 𝒜] [GradedRing ℬ] (g : 𝒜 →+*ᵍ ℬ)
    {P : Submonoid A} {Q : Submonoid B} (h : P ≤ Q.comap g)
    (z : HomogeneousLocalization 𝒜 P) :
    (map g h z).val = IsLocalization.map (Localization Q) g.toRingHom h z.val := by
  obtain ⟨c, rfl⟩ := mk_surjective z
  simp only [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk']
  exact (IsLocalization.map_mk' (S := Localization P) (Q := Localization Q) (g := g.toRingHom)
    (M := P) (T := Q) h (c.num : A) ⟨c.den, c.den_mem⟩).symm
@[simp]
theorem HomogeneousLocalization.val_fromZeroRingHom' {ι A σ : Type*} [AddCommMonoid ι] [DecidableEq ι]
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ι → σ)
    [GradedRing 𝒜] (P : Submonoid A) (a : 𝒜 0) :
    (fromZeroRingHom 𝒜 P a).val = algebraMap A (Localization P) a :=
  Localization.mk_one_eq_algebraMap _
variable {ι R A : Type*} [AddCommMonoid ι] [DecidableEq ι]
  [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (P : Submonoid A)
instance HomogeneousLocalization.algebra : Algebra R (HomogeneousLocalization 𝒜 P) where
  algebraMap := (fromZeroRingHom 𝒜 P).comp (algebraMap R (𝒜 0))
  commutes' _ _ := mul_comm _ _
  smul_def' r z := by
    apply val_injective P
    simp only [val_smul, Algebra.smul_def, val_mul, RingHom.comp_apply,
      val_fromZeroRingHom', SetLike.GradeZero.coe_algebraMap]
    rw [← IsScalarTower.algebraMap_apply R A (Localization P)]
theorem HomogeneousLocalization.algebraMap_eq_comp :
    algebraMap R (HomogeneousLocalization 𝒜 P) =
      (fromZeroRingHom 𝒜 P).comp (algebraMap R (𝒜 0)) := (rfl)
@[simp]
theorem HomogeneousLocalization.val_algebraMap' (r : R) :
    (algebraMap R (HomogeneousLocalization 𝒜 P) r).val =
      algebraMap R (Localization P) r := by
  rw [algebraMap_eq_comp, RingHom.comp_apply, val_fromZeroRingHom']
  simp only [SetLike.GradeZero.coe_algebraMap,
    ← IsScalarTower.algebraMap_apply R A (Localization P)]
instance HomogeneousLocalization.isScalarTower :
    IsScalarTower R (HomogeneousLocalization 𝒜 P) (Localization P) :=
  IsScalarTower.of_algebraMap_eq' (R := R) (S := HomogeneousLocalization 𝒜 P)
    (A := Localization P) (by
    ext r
    exact (val_algebraMap' 𝒜 P r).symm)
variable {𝒜}
@[simp]
theorem HomogeneousLocalization.awayMap_algebraMap {e : ι} {f g x : A} (hg : g ∈ 𝒜 e) (hx : x = f * g) (r : R) :
    awayMap 𝒜 hg hx (algebraMap R (Away 𝒜 f) r) = algebraMap R (Away 𝒜 x) r := by
  simp only [algebraMap_eq_comp, RingHom.comp_apply, awayMap_fromZeroRingHom]
noncomputable def HomogeneousLocalization.Away.mkLinearMap' {f : A} {d : ι} (hf : f ∈ 𝒜 d) (n : ℕ) :
    𝒜 (n • d) →ₗ[R] Away 𝒜 f where
  toFun a := Away.mk 𝒜 hf n a a.2
  map_add' a b := by
    apply val_injective
    simp only [Away.val_mk, val_add, Submodule.coe_add]
    exact (Localization.add_mk_self _ _ _).symm
  map_smul' r a := by
    apply val_injective
    simp only [Away.val_mk, val_smul, Submodule.coe_smul]
    exact (Localization.smul_mk (S := Submonoid.powers f) r (a : A) _).symm
@[simp]
theorem HomogeneousLocalization.Away.mkLinearMap'_apply {f : A} {d : ι} (hf : f ∈ 𝒜 d) (n : ℕ)
    (a : 𝒜 (n • d)) : Away.mkLinearMap' (𝒜 := 𝒜) hf n a = Away.mk 𝒜 hf n a a.2 := (rfl)
def HomogeneousLocalization.Away.promoteNumerator {f : A} {d : ι} (hf : f ∈ 𝒜 d)
    (n N : ℕ) (hnN : n ≤ N) : 𝒜 (n • d) →ₗ[R] 𝒜 (N • d) where
  toFun a := ⟨(a : A) * f ^ (N - n), by
    have h := SetLike.mul_mem_graded a.2 (SetLike.pow_mem_graded (N - n) hf)
    convert h using 1
    rw [← add_nsmul, Nat.add_sub_of_le hnN]⟩
  map_add' a b := by
    apply Subtype.ext
    exact add_mul (a : A) b (f ^ (N - n))
  map_smul' r a := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply, Algebra.smul_mul_assoc]
@[simp]
theorem HomogeneousLocalization.Away.coe_promoteNumerator {f : A} {d : ι} (hf : f ∈ 𝒜 d)
    (n N : ℕ) (hnN : n ≤ N) (a : 𝒜 (n • d)) :
    (Away.promoteNumerator hf n N hnN a : A) = a * f ^ (N - n) := (rfl)
theorem HomogeneousLocalization.Away.mkLinearMap'_promoteNumerator {f : A} {d : ι} (hf : f ∈ 𝒜 d)
    (n N : ℕ) (hnN : n ≤ N) (a : 𝒜 (n • d)) :
    Away.mkLinearMap' hf N (Away.promoteNumerator hf n N hnN a) =
      Away.mkLinearMap' hf n a := by
  apply val_injective
  simp only [Away.mkLinearMap'_apply, Away.val_mk, Away.coe_promoteNumerator]
  let b : Submonoid.powers f := ⟨f ^ n, ⟨n, rfl⟩⟩
  let c : Submonoid.powers f := ⟨f ^ (N - n), ⟨N - n, rfl⟩⟩
  have hbc : b * c = ⟨f ^ N, ⟨N, rfl⟩⟩ := by
    apply Subtype.ext
    simp only [b, c, Submonoid.coe_mul, ← pow_add, Nat.add_sub_of_le hnN]
  rw [← hbc]
  have hcancel := IsLocalization.mk'_cancel
    (S := Localization (Submonoid.powers f)) (a : A) b c
  rw [← Localization.mk_eq_mk'_apply, ← Localization.mk_eq_mk'_apply] at hcancel
  convert hcancel using 1
end
end
end

-- TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
section
section
open MvPolynomial HomogeneousLocalization
noncomputable local instance instGradedalgebraAt893L2 {I0 R0 : Type*} [CommSemiring R0] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule I0 R0) :=
  MvPolynomial.gradedAlgebra
namespace HomogeneousIdeal
variable {R : Type*} [CommRing R] {n : ℕ}
  (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) R))
theorem mk_X_mem_quotientGrading (j : Fin (n + 1)) :
    Ideal.Quotient.mk I.toIdeal (X j) ∈ I.quotientGrading 1 :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_X R j)
theorem surjective_algebraMap_quotientGrading_zero :
    Function.Surjective (algebraMap R (I.quotientGrading 0)) := by
  intro x
  obtain ⟨p, hp, hpx⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp x.2
  rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
    totalDegree_eq_zero_iff_eq_C] at hp
  refine ⟨p.coeff 0, Subtype.ext ?_⟩
  rw [← hpx, hp]
  simp [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin (n + 1)) R)
    (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)]
instance : Algebra.IsIntegral R (I.quotientGrading 0) :=
  Algebra.isIntegral_of_surjective I.surjective_algebraMap_quotientGrading_zero
theorem irrelevant_le_span_range_mk_X :
    (HomogeneousIdeal.irrelevant I.quotientGrading).toIdeal ≤
      Ideal.span (Set.range fun j ↦ Ideal.Quotient.mk I.toIdeal (X j)) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro x hx
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hx
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨q, hq, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  have hqX : q ∈ idealOfVars (Fin (n + 1)) R := by
    simpa only [pow_one] using (mem_pow_idealOfVars_iff 1 q).mpr fun s hs ↦ by
      rw [Finsupp.degree_eq_weight_one]
      exact (hq (mem_support_iff.mp hs)).symm ▸ hm
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I.toIdeal) hqX
  rwa [idealOfVars, Ideal.map_span, ← Set.range_comp] at this
instance : Algebra.FiniteType (I.quotientGrading 0) (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) :=
  haveI : IsScalarTower R (I.quotientGrading 0) (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) :=
    ⟨fun r a x ↦ smul_mul_assoc r (a : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) x⟩
  .of_restrictScalars_finiteType R _ _
variable (i : Fin (n + 1))
private noncomputable def quotientDehomogenize :
    MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal →ₐ[R]
      MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i) :=
  Ideal.quotientMapₐ _ (TauCeti.dehomogenize i) Ideal.le_comap_map
private theorem quotientDehomogenize_mk (p : MvPolynomial (Fin (n + 1)) R) :
    I.quotientDehomogenize i (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (TauCeti.dehomogenize i p) :=
  (rfl)
private theorem isUnit_quotientDehomogenize_mk_X_self :
    IsUnit (I.quotientDehomogenize i (Ideal.Quotient.mk _ (X i))) := by
  rw [quotientDehomogenize_mk, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one]
  exact isUnit_one
private noncomputable def awayToDehomogenize :
    Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) →+*
      MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i) :=
  Away.lift I.quotientGrading (I.quotientDehomogenize i).toRingHom
    (I.isUnit_quotientDehomogenize_mk_X_self i)
private theorem awayToDehomogenize_mk {m : ℕ} {a : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal}
    (ha : a ∈ I.quotientGrading (m • 1)) :
    I.awayToDehomogenize i (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) m a ha) =
      I.quotientDehomogenize i a := by
  have hu : (I.isUnit_quotientDehomogenize_mk_X_self i).unit = 1 :=
    Units.ext ((I.quotientDehomogenize_mk i _).trans (by simp))
  rw [awayToDehomogenize, Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
private theorem awayToDehomogenize_algebraMap (r : R) :
    I.awayToDehomogenize i (algebraMap R _ r) = algebraMap R _ r := by
  refine (Away.lift_algebraMap _ _ (algebraMap R (I.quotientGrading 0) r)).trans ?_
  rw [SetLike.GradeZero.coe_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
private noncomputable def awayCoord (j : Fin (n + 1)) :
    Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) :=
  Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) 1 (Ideal.Quotient.mk _ (X j))
    (by simpa using I.mk_X_mem_quotientGrading j)
private theorem awayCoord_self : I.awayCoord i i = 1 := by
  apply val_injective
  rw [awayCoord, Away.val_mk, val_one, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  simp
private theorem aeval_awayCoord {m : ℕ} {p : MvPolynomial (Fin (n + 1)) R}
    (hp : p ∈ homogeneousSubmodule (Fin (n + 1)) R m) :
    aeval (I.awayCoord i) p =
      Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) m (Ideal.Quotient.mk _ p)
        (by simpa using TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal hp) := by
  apply val_injective
  let L := Localization.Away (Ideal.Quotient.mk I.toIdeal (X i))
  let a : L := Localization.mk 1 ⟨Ideal.Quotient.mk I.toIdeal (X i), 1, pow_one _⟩
  have hcoord : (algebraMap (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))) L) ∘
      I.awayCoord i = fun j ↦ a * ((algebraMap (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) L) ∘
        fun j ↦ Ideal.Quotient.mk I.toIdeal (X j)) j := by
    ext j
    rw [Function.comp_apply, HomogeneousLocalization.algebraMap_apply, awayCoord, Away.val_mk,
      Function.comp_apply, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    congr 1 <;> simp
  have hbase : (algebraMap (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))) L).comp
      (algebraMap R _) = (algebraMap (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) L).comp
        (algebraMap R _) :=
    (IsScalarTower.algebraMap_eq R _ L).symm.trans (IsScalarTower.algebraMap_eq R _ L)
  have hmk : eval₂ (algebraMap R _) (fun j ↦ Ideal.Quotient.mk I.toIdeal (X j)) p =
      Ideal.Quotient.mk _ p :=
    (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ R I.toIdeal)) p).symm
  rw [aeval_def, ← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left, hbase, hcoord,
    ((mem_homogeneousSubmodule m p).mp hp).eval₂_const_mul', ← eval₂_comp_left, hmk, Away.val_mk,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul]
  congr 1
  · simp
  · exact Subtype.ext (by simp)
private theorem insertNth_awayCoord_comp_succAbove :
    i.insertNth 1 (I.awayCoord i ∘ i.succAbove) = I.awayCoord i :=
  Fin.insertNth_eq_iff.mpr ⟨(I.awayCoord_self i).symm, rfl⟩
private theorem aeval_awayCoord_succAbove_dehomogenize (p : MvPolynomial (Fin (n + 1)) R) :
    aeval (I.awayCoord i ∘ i.succAbove) (TauCeti.dehomogenize i p) = aeval (I.awayCoord i) p := by
  rw [TauCeti.aeval_dehomogenize, insertNth_awayCoord_comp_succAbove]
private theorem aeval_awayCoord_eq_zero {p : MvPolynomial (Fin (n + 1)) R} (hp : p ∈ I.toIdeal) :
    aeval (I.awayCoord i) p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [I.aeval_awayCoord i (homogeneousComponent_mem m p)]
  apply val_injective
  rw [Away.val_mk, val_zero, Ideal.Quotient.eq_zero_iff_mem.mpr
    (homogeneousComponent_mem_of_mem I.isHomogeneous hp m), Localization.mk_zero]
private noncomputable def dehomogenizeToAway :
    (MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i)) →ₐ[R]
      Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) :=
  Ideal.Quotient.liftₐ _ (aeval (I.awayCoord i ∘ i.succAbove)) fun p hp ↦ by
    have : I.toIdeal ≤ (RingHom.ker (aeval (I.awayCoord i ∘ i.succAbove))).comap
        (TauCeti.dehomogenize i) := fun q hq ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, aeval_awayCoord_succAbove_dehomogenize]
      exact I.aeval_awayCoord_eq_zero i hq
    exact (Ideal.map_le_iff_le_comap.mpr this) hp
private theorem dehomogenizeToAway_mk (p : MvPolynomial (Fin n) R) :
    I.dehomogenizeToAway i (Ideal.Quotient.mk _ p) = aeval (I.awayCoord i ∘ i.succAbove) p :=
  Ideal.Quotient.liftₐ_apply _ _ _ _
private theorem awayToDehomogenize_comp_dehomogenizeToAway :
    (I.awayToDehomogenize i).comp (I.dehomogenizeToAway i).toRingHom = RingHom.id _ := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_)
  · simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [dehomogenizeToAway_mk, aeval_C, awayToDehomogenize_algebraMap, ← MvPolynomial.algebraMap_eq,
      Ideal.Quotient.mk_algebraMap]
  · simp [dehomogenizeToAway_mk, awayCoord, awayToDehomogenize_mk, quotientDehomogenize_mk]
private theorem dehomogenizeToAway_comp_awayToDehomogenize :
    (I.dehomogenizeToAway i).toRingHom.comp (I.awayToDehomogenize i) = RingHom.id _ := by
  ext z
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective I.quotientGrading (I.mk_X_mem_quotientGrading i) z
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
  rw [smul_eq_mul, mul_one] at hp
  rw [RingHom.comp_apply, awayToDehomogenize_mk, quotientDehomogenize_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, dehomogenizeToAway_mk, aeval_awayCoord_succAbove_dehomogenize,
    I.aeval_awayCoord i hp, RingHom.id_apply]
noncomputable def awayEquivDehomogenize :
    Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) ≃ₐ[R]
      MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i) :=
  (AlgEquiv.ofAlgHom (I.dehomogenizeToAway i)
    { I.awayToDehomogenize i with commutes' := I.awayToDehomogenize_algebraMap i }
    (AlgHom.ext fun z ↦ DFunLike.congr_fun (I.dehomogenizeToAway_comp_awayToDehomogenize i) z)
    (AlgHom.ext fun z ↦ DFunLike.congr_fun (I.awayToDehomogenize_comp_dehomogenizeToAway i) z)).symm
@[simp]
theorem awayEquivDehomogenize_mk {m : ℕ} {p : MvPolynomial (Fin (n + 1)) R}
    (hp : Ideal.Quotient.mk I.toIdeal p ∈ I.quotientGrading (m • 1)) :
    I.awayEquivDehomogenize i
        (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) m _ hp) =
      Ideal.Quotient.mk _ (TauCeti.dehomogenize i p) :=
  I.awayToDehomogenize_mk i hp
@[simp]
theorem awayEquivDehomogenize_symm_mk_X (j : Fin n) :
    (I.awayEquivDehomogenize i).symm (Ideal.Quotient.mk _ (X j)) =
      Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) 1
        (Ideal.Quotient.mk _ (X (i.succAbove j)))
        (by simpa using I.mk_X_mem_quotientGrading (i.succAbove j)) :=
  (I.dehomogenizeToAway_mk i (X j)).trans (aeval_X _ _)
end HomogeneousIdeal
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.CoordinateRing
section
section
namespace WeierstrassCurve.Projective
open MvPolynomial
noncomputable local instance instGradedalgebraAt894L3 {I0 R0 : Type*} [CommSemiring R0] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule I0 R0) :=
  MvPolynomial.gradedAlgebra
variable {R : Type*} [CommRing R] (W' : Projective R)
theorem isHomogeneous_polynomial : W'.polynomial.IsHomogeneous 3 := by
  have hX (i : Fin 3) : (X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_X R i
  have hC (r : R) : (C r : MvPolynomial (Fin 3) R).IsHomogeneous 0 := isHomogeneous_C _ r
  rw [polynomial]
  refine ((((hX 1).pow 2).mul (hX 2)).add ((((hC _).mul (hX 0)).mul (hX 1)).mul (hX 2))).add
    (((hC _).mul (hX 1)).mul ((hX 2).pow 2)) |>.sub ?_
  exact ((((hX 0).pow 3).add (((hC _).mul ((hX 0).pow 2)).mul (hX 2))).add
    (((hC _).mul (hX 0)).mul ((hX 2).pow 2))).add ((hC _).mul ((hX 2).pow 3))
abbrev CoordinateRing : Type _ :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span {W'.polynomial}
noncomputable def homogeneousIdeal :
    HomogeneousIdeal (homogeneousSubmodule (Fin 3) R) where
  toSubmodule := Ideal.span {W'.polynomial}
  is_homogeneous' :=
    Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨3, W'.isHomogeneous_polynomial⟩)
@[simp]
theorem toIdeal_homogeneousIdeal : W'.homogeneousIdeal.toIdeal = Ideal.span {W'.polynomial} :=
  (rfl)
noncomputable def grading (n : ℕ) : Submodule R W'.CoordinateRing :=
  W'.homogeneousIdeal.quotientGrading n
theorem mem_grading_iff {n : ℕ} {x : W'.CoordinateRing} :
    x ∈ W'.grading n ↔
      ∃ p : MvPolynomial (Fin 3) R, p.IsHomogeneous n ∧ Ideal.Quotient.mk _ p = x :=
  TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _
theorem mk_mem_grading {n : ℕ} {p : MvPolynomial (Fin 3) R} (hp : p.IsHomogeneous n) :
    Ideal.Quotient.mk (Ideal.span {W'.polynomial}) p ∈ W'.grading n :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hp
noncomputable instance : GradedAlgebra W'.grading :=
  inferInstanceAs (GradedAlgebra W'.homogeneousIdeal.quotientGrading)
instance : Algebra.FiniteType (W'.grading 0) W'.CoordinateRing :=
  inferInstanceAs (Algebra.FiniteType (W'.homogeneousIdeal.quotientGrading 0)
    (MvPolynomial (Fin 3) R ⧸ W'.homogeneousIdeal.toIdeal))
noncomputable def evalZero : W'.CoordinateRing →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (aeval ![0, 1, 0]) fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    have h : eval ![0, 1, 0] W'.polynomial = 0 := W'.equation_zero
    simp [h]
@[simp]
theorem evalZero_mk (p : MvPolynomial (Fin 3) R) :
    W'.evalZero (Ideal.Quotient.mk _ p) = eval ![0, 1, 0] p := by
  simp [evalZero]
instance : FaithfulSMul R W'.CoordinateRing :=
  (faithfulSMul_iff_algebraMap_injective R _).mpr <|
    Function.LeftInverse.injective W'.evalZero.commutes
theorem bijective_algebraMap_grading_zero : Function.Bijective (algebraMap R (W'.grading 0)) := by
  refine ⟨fun r s h => ?_, fun x => ?_⟩
  · exact FaithfulSMul.algebraMap_injective R W'.CoordinateRing congr(($h : W'.CoordinateRing))
  · exact W'.homogeneousIdeal.surjective_algebraMap_quotientGrading_zero x
noncomputable def gradingZeroEquiv : R ≃ₐ[R] W'.grading 0 :=
  AlgEquiv.ofBijective (Algebra.ofId R _) W'.bijective_algebraMap_grading_zero
@[simp]
theorem gradingZeroEquiv_apply (r : R) : W'.gradingZeroEquiv r = algebraMap R (W'.grading 0) r :=
  W'.gradingZeroEquiv.commutes r
noncomputable abbrev coord (i : Fin 3) : W'.CoordinateRing :=
  Ideal.Quotient.mk _ (X i)
theorem coord_mem_grading (i : Fin 3) : W'.coord i ∈ W'.grading 1 :=
  W'.homogeneousIdeal.mk_X_mem_quotientGrading i
theorem irrelevant_le_span_range_coord :
    (HomogeneousIdeal.irrelevant W'.grading).toIdeal ≤ Ideal.span (Set.range W'.coord) :=
  W'.homogeneousIdeal.irrelevant_le_span_range_mk_X
theorem ringHom_ext {S : Type*} [Semiring S] {f₁ f₂ : W'.CoordinateRing →+* S}
    (h₁ : f₁.comp (algebraMap R W'.CoordinateRing) = f₂.comp (algebraMap R W'.CoordinateRing))
    (h₂ : f₁ ∘ W'.coord = f₂ ∘ W'.coord) : f₁ = f₂ :=
  Ideal.Quotient.ringHom_ext <|
    MvPolynomial.ringHom_ext (fun r ↦ RingHom.congr_fun h₁ r) (fun i ↦ congrFun h₂ i)
section Eval
theorem equation_map_iff_aeval {S : Type*} [CommRing S] [Algebra R S] (P : Fin 3 → S) :
    (W'.map (algebraMap R S)).Equation P ↔ aeval P W'.polynomial = 0 := by
  rw [Equation, map_polynomial, eval_map, aeval_def]
variable {S : Type*} [CommRing S] (g : R →+* S) {P : Fin 3 → S} (hP : (W'.map g).Equation P)
noncomputable def evalHom : W'.CoordinateRing →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom g P) <| (RingHom.ker _).span_singleton_le_iff_mem.mpr <| by
    simpa [Equation] using hP
@[simp]
theorem evalHom_mk (p : MvPolynomial (Fin 3) R) :
    W'.evalHom g hP (Ideal.Quotient.mk _ p) = eval₂ g P p :=
  Ideal.Quotient.lift_mk _ _ _
@[simp]
theorem evalHom_comp_algebraMap : (W'.evalHom g hP).comp (algebraMap R W'.CoordinateRing) = g :=
  RingHom.ext fun r ↦ (W'.evalHom_mk g hP (C r)).trans (eval₂_C g P r)
@[simp]
theorem evalHom_comp_coord : W'.evalHom g hP ∘ W'.coord = P :=
  funext fun i ↦ (W'.evalHom_mk g hP (X i)).trans (eval₂_X g P i)
@[simp]
theorem map_evalHom :
    (W'.map (algebraMap R W'.CoordinateRing)).map (W'.evalHom g hP) = W'.map g :=
  (W'.map_map _ _).trans (congrArg W'.map (W'.evalHom_comp_algebraMap g hP))
theorem eq_evalHom {f : W'.CoordinateRing →+* S} (h₁ : f.comp (algebraMap R W'.CoordinateRing) = g)
    (h₂ : f ∘ W'.coord = P) : f = W'.evalHom g hP :=
  W'.ringHom_ext (h₁.trans (W'.evalHom_comp_algebraMap g hP).symm)
    (h₂.trans (W'.evalHom_comp_coord g hP).symm)
end Eval
theorem equation_coord : (W'.map (algebraMap R W'.CoordinateRing)).Equation W'.coord := by
  rw [Equation, map_polynomial, eval_map, ← mk_eq_eval₂, RingHom.toFun_eq_coe,
    Ideal.Quotient.mk_singleton_self]
theorem coord_ne_zero [Nontrivial R] : W'.coord ≠ 0 :=
  fun h ↦ by simpa using congrArg W'.evalZero (congrFun h 1)
end WeierstrassCurve.Projective
end
end

-- TauCeti.Algebra.MvPolynomial.PDeriv
section
section
namespace MvPolynomial
variable {R σ τ : Type*} [CommSemiring R]
theorem pderiv_aeval [Fintype σ] (f : σ → MvPolynomial τ R) (j : τ) (p : MvPolynomial σ R) :
    pderiv j (aeval f p) = ∑ i, aeval f (pderiv i p) * pderiv j (f i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm]) (by simp)]
      simp [mul_comm]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
theorem pderiv_aeval_of_vars_subset (f : σ → MvPolynomial τ R) (j : τ) {p : MvPolynomial σ R}
    {s : Finset σ} (hs : p.vars ⊆ s) :
    pderiv j (aeval f p) = ∑ i ∈ s, aeval f (pderiv i p) * pderiv j (f i) := by
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range p ((↑) : s → σ) Subtype.val_injective
    (by simpa using hs)
  rw [aeval_rename, pderiv_aeval, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_rename Subtype.val_injective, aeval_rename, Function.comp_apply]
theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have h := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at h
  omega
theorem totalDegree_iterate_pderiv_le (i : σ) (k : ℕ) (p : MvPolynomial σ R) :
    ((pderiv i)^[k] p).totalDegree ≤ p.totalDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := totalDegree_pderiv_le i ((pderiv i)^[k] p)
    omega
theorem iterate_pderiv_eq_zero_of_totalDegree_lt {i : σ} {k : ℕ} {p : MvPolynomial σ R}
    (h : p.totalDegree < k) : (pderiv i)^[k] p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Function.iterate_succ_apply', totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1
    ((totalDegree_iterate_pderiv_le i _ p).trans (by omega))), pderiv_C]
theorem coeff_pderiv_mem {S : Type*} [SetLike S R] [AddSubmonoidClass S R] {s : S}
    {p : MvPolynomial σ R} (hp : ∀ m, p.coeff m ∈ s) (i : σ) (m : σ →₀ ℕ) :
    (pderiv i p).coeff m ∈ s := by
  rw [coeff_pderiv, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul]
  exact nsmul_mem (hp _) _
theorem coeff_iterate_pderiv_mem {S : Type*} [SetLike S R] [AddSubmonoidClass S R] {s : S}
    {p : MvPolynomial σ R} (hp : ∀ m, p.coeff m ∈ s) (i : σ) (k : ℕ) (m : σ →₀ ℕ) :
    ((pderiv i)^[k] p).coeff m ∈ s := by
  induction k generalizing m with
  | zero => exact hp m
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact coeff_pderiv_mem ih i m
end MvPolynomial
end
end

-- TauCeti.RingTheory.MvPolynomial.Rescale
section
section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
noncomputable def rescale (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ C (a i) * X i
theorem rescale_eq_aeval (a : σ → R) : rescale a = aeval fun i ↦ C (a i) * X i :=
  (rfl)
@[simp]
theorem rescale_X (a : σ → R) (i : σ) : rescale a (X i) = C (a i) * X i :=
  aeval_X _ _
theorem aeval_rescale {S : Type*} [CommSemiring S] [Algebra R S] (a : σ → R) (x : σ → S)
    (p : MvPolynomial σ R) : aeval x (rescale a p) = aeval (fun i ↦ a i • x i) p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  simp [Algebra.smul_def]
@[simp]
theorem rescale_monomial (a : σ → R) (n : σ →₀ ℕ) (r : R) :
    rescale a (monomial n r) = monomial n ((n.prod fun i k ↦ a i ^ k) * r) := by
  simp only [rescale_eq_aeval, monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod,
    map_prod, map_pow, aeval_X, mul_pow, Finset.prod_mul_distrib]
  ring
@[simp]
theorem coeff_rescale (a : σ → R) (p : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (rescale a p).coeff n = (n.prod fun i k ↦ a i ^ k) * p.coeff n := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    classical
    rw [rescale_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => simp [hp, hq, mul_add]
theorem support_rescale_subset (a : σ → R) (p : MvPolynomial σ R) :
    (rescale a p).support ⊆ p.support := by
  intro n hn
  rw [mem_support_iff, coeff_rescale] at hn
  exact mem_support_iff.2 (right_ne_zero_of_mul hn)
@[simp]
theorem rescale_one : rescale (1 : σ → R) = AlgHom.id R (MvPolynomial σ R) :=
  algHom_ext fun i ↦ by simp
theorem rescale_rescale (a b : σ → R) (p : MvPolynomial σ R) :
    rescale b (rescale a p) = rescale (a * b) p := by
  ext n
  simp only [coeff_rescale, Pi.mul_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
  ring
theorem rescale_mul (a b : σ → R) : rescale (a * b) = (rescale b).comp (rescale a) :=
  AlgHom.ext fun p ↦ (rescale_rescale a b p).symm
theorem rescale_rescale_of_mul_eq_one {a b : σ → R} (h : ∀ i, a i * b i = 1)
    (p : MvPolynomial σ R) : rescale b (rescale a p) = p := by
  have hab : a * b = 1 := funext fun i ↦ by rw [Pi.mul_apply, Pi.one_apply, h]
  rw [rescale_rescale, hab, rescale_one, AlgHom.id_apply]
noncomputable def rescaleEquiv (u : σ → Rˣ) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (rescale fun i ↦ (u i : R)) (rescale fun i ↦ (↑((u i)⁻¹) : R))
    (AlgHom.ext <| rescale_rescale_of_mul_eq_one
      (a := fun i ↦ (↑((u i)⁻¹) : R)) (b := fun i ↦ (u i : R)) (fun i ↦ (u i).inv_mul))
    (AlgHom.ext <| rescale_rescale_of_mul_eq_one
      (a := fun i ↦ (u i : R)) (b := fun i ↦ (↑((u i)⁻¹) : R)) (fun i ↦ (u i).mul_inv))
@[simp]
theorem rescaleEquiv_apply (u : σ → Rˣ) (p : MvPolynomial σ R) :
    rescaleEquiv u p = rescale (fun i ↦ (u i : R)) p :=
  (rfl)
@[simp]
theorem toAlgHom_rescaleEquiv (u : σ → Rˣ) :
    (rescaleEquiv u : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) = rescale fun i ↦ (u i : R) :=
  (rfl)
@[simp]
theorem rescaleEquiv_symm (u : σ → Rˣ) :
    (rescaleEquiv u).symm = rescaleEquiv (R := R) u⁻¹ :=
  (rfl)
theorem comap_rescale {a b : σ → R} (h : ∀ i, a i * b i = 1) (I : Ideal (MvPolynomial σ R)) :
    I.comap (rescale a) = I.map (rescale b) := by
  have h' (i : σ) : b i * a i = 1 := by rw [mul_comm, h]
  exact le_antisymm (Ideal.comap_le_map_of_inverse _ _ _ (rescale_rescale_of_mul_eq_one h))
    (Ideal.map_le_comap_of_inverse _ _ _ (rescale_rescale_of_mul_eq_one h'))
end MvPolynomial
end
end

-- TauCeti.RingTheory.MvPolynomial.LinearSubst
section
section
open Matrix MulOpposite
namespace MvPolynomial
variable {σ R : Type*} [Fintype σ] [CommSemiring R]
omit [Fintype σ] in
theorem eq_zero_of_add_self_eq_zero (h2 : Function.Injective fun r : R ↦ 2 * r)
    {p : MvPolynomial σ R} (h : p + p = 0) : p = 0 := by
  ext m
  apply h2
  simpa [two_mul] using congrArg (fun q : MvPolynomial σ R ↦ q.coeff m) h
noncomputable def linearSubst (M : Matrix σ σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ ∑ j, C (M i j) * X j
theorem linearSubst_eq_aeval (M : Matrix σ σ R) :
    linearSubst M = aeval fun i ↦ ∑ j, C (M i j) * X j :=
  (rfl)
@[simp]
theorem linearSubst_X (M : Matrix σ σ R) (i : σ) :
    linearSubst M (X i) = ∑ j, C (M i j) * X j :=
  aeval_X _ _
theorem map_linearSubst {S : Type*} [CommSemiring S] (f : R →+* S) (M : Matrix σ σ R)
    (p : MvPolynomial σ R) :
    map f (linearSubst M p) = linearSubst (M.map f) (map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linearSubst_eq_aeval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem linearSubst_diagonal [DecidableEq σ] (v : σ → R) :
    linearSubst (Matrix.diagonal v) = rescale v := by
  refine algHom_ext fun i ↦ ?_
  rw [linearSubst_X, rescale_X, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (by simp), diagonal_apply_eq]
@[simp]
theorem linearSubst_diagonal_monomial [DecidableEq σ] (v : σ → R) (s : σ →₀ ℕ) :
    linearSubst (Matrix.diagonal v) (monomial s 1) =
      (s.prod fun i k => v i ^ k) • monomial s 1 := by
  rw [linearSubst_diagonal, rescale_monomial, smul_eq_C_mul, C_mul_monomial]
theorem coeff_linearSubst_upperTriangular_monomial (a b d : R) (s : Fin 2 →₀ ℕ) :
    (linearSubst !![a, b; 0, d] (monomial s 1)).coeff s = a ^ s 0 * d ^ s 1 := by
  have hCX (r : R) (i : Fin 2) :
      C r * X i = monomial (Finsupp.single i 1) r := by
    rw [X, C_mul_monomial, mul_one]
  have hMC (u : Fin 2 →₀ ℕ) (r q : R) :
      monomial u r * C q = monomial u (r * q) := by
    rw [mul_comm, C_mul_monomial, mul_comm]
  have hnat (m : ℕ) : (m : MvPolynomial (Fin 2) R) = C (m : R) := by
    simp
  have hexp (x : ℕ) (hx : x ≤ s 0) :
      Finsupp.single (0 : Fin 2) x +
          (Finsupp.single (1 : Fin 2) (s 0) - Finsupp.single (1 : Fin 2) x) +
          Finsupp.single (1 : Fin 2) (s 1) = s ↔
        x = s 0 := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h (0 : Fin 2)
      simpa using h0
    · rintro rfl
      ext i
      fin_cases i <;> simp
  have hsplit :
      Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single (1 : Fin 2) (s 1) = s := by
    ext i
    fin_cases i <;> simp
  rw [linearSubst_eq_aeval, aeval_monomial, map_one, one_mul,
    s.prod_fintype _ (by simp), Fin.prod_univ_two]
  simp only [Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, Fin.isValue, C_0, zero_mul, zero_add]
  rw [hCX, hCX, hCX, add_pow, Finset.sum_mul]
  simp_rw [monomial_pow, monomial_mul_monomial, hnat]
  rw [coeff_sum]
  simp_rw [hMC, monomial_mul_monomial]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single (s 0)]
  · simp [hsplit]
  · intro x hx hne
    simp [hexp _ (Nat.le_of_lt_succ (Finset.mem_range.mp hx)), hne]
  · simp
theorem aeval_linearSubst {S : Type*} [CommSemiring S] [Algebra R S] (M : Matrix σ σ R)
    (x : σ → S) (p : MvPolynomial σ R) :
    aeval x (linearSubst M p) = aeval (M.map (algebraMap R S) *ᵥ x) p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  simp [mulVec, dotProduct]
theorem eval_linearSubst (M : Matrix σ σ R) (x : σ → R) (p : MvPolynomial σ R) :
    eval x (linearSubst M p) = eval (M *ᵥ x) p := by
  simpa using aeval_linearSubst M x p
theorem pderiv_linearSubst (M : Matrix σ σ R) (j : σ) (p : MvPolynomial σ R) :
    pderiv j (linearSubst M p) = ∑ i, C (M i j) * linearSubst M (pderiv i p) := by
  classical
  rw [linearSubst_eq_aeval, pderiv_aeval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [pderiv_X, Pi.single_apply, mul_comm]
theorem exists_aeval_pderiv_linearSubst_ne_zero [DecidableEq σ] {k K : Type*} [CommRing k]
    [CommRing K] [NoZeroDivisors K] [Algebra k K] [FaithfulSMul k K]
    {p : MvPolynomial σ k} {M : Matrix σ σ k} (hM : M.det ≠ 0)
    (hp : ∀ b : σ → K, b ≠ 0 → aeval b p = 0 → ∃ l, aeval b (pderiv l p) ≠ 0)
    {b : σ → K} (hb : b ≠ 0) (hpb : aeval b (linearSubst M p) = 0) :
    ∃ l, aeval b (pderiv l (linearSubst M p)) ≠ 0 := by
  set M' := M.map (algebraMap k K)
  have hM' : M'.det ≠ 0 := by
    simpa only [M', ← RingHom.mapMatrix_apply, ← RingHom.map_det] using
      (FaithfulSMul.algebraMap_eq_zero_iff k K).not.mpr hM
  rw [aeval_linearSubst] at hpb
  obtain ⟨l, hl⟩ := hp (M' *ᵥ b) (fun h ↦ hb (eq_zero_of_mulVec_eq_zero hM' h)) hpb
  by_contra! h
  have hvec : (fun i ↦ aeval (M' *ᵥ b) (pderiv i p)) ᵥ* M' = 0 := by
    ext j
    have hj := h j
    rw [pderiv_linearSubst] at hj
    simpa [vecMul, dotProduct, aeval_linearSubst, M', mul_comm] using hj
  exact hl (congrFun (eq_zero_of_vecMul_eq_zero hM' hvec) l)
@[simp]
theorem linearSubst_one [DecidableEq σ] : linearSubst (1 : Matrix σ σ R) = AlgHom.id R _ :=
  algHom_ext fun i ↦ by simp [Matrix.one_apply]
theorem linearSubst_mul (M N : Matrix σ σ R) :
    linearSubst (M * N) = (linearSubst N).comp (linearSubst M) := by
  refine algHom_ext fun i ↦ ?_
  simp only [map_sum C, Finset.sum_mul, mul_assoc, linearSubst_X, AlgHom.comp_apply, map_sum,
    map_mul, algHom_C, Matrix.mul_apply, Finset.mul_sum, algebraMap_eq]
  exact Finset.sum_comm
theorem linearSubst_mul_apply (M N : Matrix σ σ R) (p : MvPolynomial σ R) :
    linearSubst (M * N) p = linearSubst N (linearSubst M p) := by
  rw [linearSubst_mul, AlgHom.comp_apply]
theorem IsHomogeneous.linearSubst {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (M : Matrix σ σ R) : (MvPolynomial.linearSubst M p).IsHomogeneous n := by
  rw [linearSubst_eq_aeval, ← one_mul n]
  exact hp.aeval _ fun i ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (M i j) j
theorem IsHomogeneous.linearSubst_smul {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (c : R) (M : Matrix σ σ R) :
    MvPolynomial.linearSubst (c • M) p = c ^ n • MvPolynomial.linearSubst M p := by
  simpa only [linearSubst_eq_aeval, Pi.smul_def, Finset.smul_sum, Matrix.smul_apply,
    smul_eq_mul, smul_eq_C_mul, map_mul, mul_assoc] using
    hp.aeval_smul_of_algebra (S := R) (A := MvPolynomial σ R) (fun i ↦ ∑ j, C (M i j) * X j) c
theorem IsHomogeneous.linearSubst_neg {R : Type*} [CommRing R] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (M : Matrix σ σ R) :
    MvPolynomial.linearSubst (-M) p = (-1 : R) ^ n • MvPolynomial.linearSubst M p := by
  rw [← neg_one_smul R M, hp.linearSubst_smul]
variable (σ R) in
noncomputable def linearSubstRep [DecidableEq σ] (n : ℕ) :
    Representation R (Matrix σ σ R)ᵐᵒᵖ (homogeneousSubmodule σ R n) where
  toFun M := (linearSubst M.unop).toLinearMap.restrict fun _ hp ↦ IsHomogeneous.linearSubst hp _
  map_one' := LinearMap.ext fun p ↦ Subtype.ext <| by simp
  map_mul' M N := LinearMap.ext fun p ↦ Subtype.ext <| linearSubst_mul_apply _ _ _
@[simp]
theorem coe_linearSubstRep_apply [DecidableEq σ] {n : ℕ} (M : (Matrix σ σ R)ᵐᵒᵖ)
    (p : homogeneousSubmodule σ R n) :
    (linearSubstRep σ R n M p : MvPolynomial σ R) = linearSubst M.unop p :=
  (rfl)
end MvPolynomial
end
end
