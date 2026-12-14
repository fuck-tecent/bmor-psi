import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Rat.Floor
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T39

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti 12f052f135ad64b77f5eb238c44a85138a7b175d.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Authors include The Tau Ceti contributors, Wentao Li
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.LinearAlgebra.Matrix.QuadraticFormCongruence
section
section
open Matrix TauCeti.Matrix
namespace TauCeti.Matrix
variable {ℓ : ℕ} {q t D r s : ℤ}
theorem intCast_eq_quadratic_form_of_det_trace {M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)}
    (hdet : M.det = (q : ZMod ℓ)) (htrace : M.trace = (t : ZMod ℓ))
    (hpencil : ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).det = (D : ZMod ℓ)) :
    (D : ZMod ℓ) = ((q * r ^ 2 - t * (r * s) + s ^ 2 : ℤ) : ZMod ℓ) := by
  rw [← hpencil, det_smul_sub_smul_one_fin_two, hdet, htrace]
  push_cast
  ring
theorem intCast_eq_quadratic_form_of_det_det_one_sub {M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)}
    (hdet : M.det = (q : ZMod ℓ)) (hdetOneSub : (1 - M).det = ((q + 1 - t : ℤ) : ZMod ℓ))
    (hpencil : ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).det = (D : ZMod ℓ)) :
    (D : ZMod ℓ) = ((q * r ^ 2 - t * (r * s) + s ^ 2 : ℤ) : ZMod ℓ) := by
  refine intCast_eq_quadratic_form_of_det_trace hdet ?_ hpencil
  have h := det_one_sub_fin_two M
  rw [hdetOneSub, hdet] at h
  push_cast at h
  linear_combination h
theorem eq_quadratic_form_of_det_trace
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → ∃ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
      M.det = (q : ZMod ℓ) ∧ M.trace = (t : ZMod ℓ) ∧
        ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).det = (D : ZMod ℓ)) :
    D = q * r ^ 2 - t * (r * s) + s ^ 2 :=
  Int.eq_of_eventually_prime_intCast_eq <| h.mono fun _ hM hℓ ↦
    let ⟨_, hdet, htrace, hpencil⟩ := hM hℓ
    intCast_eq_quadratic_form_of_det_trace hdet htrace hpencil
theorem eq_quadratic_form_of_det_det_one_sub
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → ∃ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
      M.det = (q : ZMod ℓ) ∧ (1 - M).det = ((q + 1 - t : ℤ) : ZMod ℓ) ∧
        ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).det = (D : ZMod ℓ)) :
    D = q * r ^ 2 - t * (r * s) + s ^ 2 :=
  Int.eq_of_eventually_prime_intCast_eq <| h.mono fun _ hM hℓ ↦
    let ⟨_, hdet, hdetOneSub, hpencil⟩ := hM hℓ
    intCast_eq_quadratic_form_of_det_det_one_sub hdet hdetOneSub hpencil
end TauCeti.Matrix
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Pencil
section
private theorem transportSubAt952 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (a b : M) : f (a-b) = f a - f b := map_sub f a b
private theorem transportZsmulAt952 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (n : ℤ) (a : M) : f (n • a) = n • f a := map_zsmul f n a
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  (W : WeierstrassCurve.Affine F)
namespace Hom
variable [W.IsElliptic]
theorem zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_ne_zero (r s : ℤ) (hs : (s : K) ≠ 0) :
    r • ofIsogeny (baseChangeFrobenius K W) - s • id (W⁄K).toAffine ≠ 0 := by
  apply zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero _ r s hs
  rw [pullbackDifferential_ofIsogeny,
    pullbackDifferential_baseChangeFrobenius_invariantDifferential]
@[simp]
theorem isSeparable_toIsogeny_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_iff (r s : ℤ)
    (h : r • ofIsogeny (baseChangeFrobenius K W) - s • id (W⁄K).toAffine ≠ 0) :
    Algebra.IsSeparable (toIsogeny h).fieldPullback.fieldRange (W⁄K).toAffine.FunctionField ↔
      (s : K) ≠ 0 := by
  apply isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero _ r s h
  rw [pullbackDifferential_ofIsogeny,
    pullbackDifferential_baseChangeFrobenius_invariantDifferential]
variable [IsSepClosed K]
theorem degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id (r s : ℤ) :
    ((r • ofIsogeny (baseChangeFrobenius K W) - s • id (W⁄K).toAffine).degree : ℤ) =
      (Nat.card F : ℤ) * r ^ 2 -
        ((Nat.card F : ℤ) + 1 - (id (W⁄K).toAffine -
          ofIsogeny (baseChangeFrobenius K W)).degree) * (r * s) + s ^ 2 := by
  classical
  refine TauCeti.Matrix.eq_quadratic_form_of_det_det_one_sub <|
    (Filter.eventually_cofinite_ne (ringChar K)).mono fun ℓ hℓne hℓ ↦ ?_
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓK : (ℓ : K) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime K hℓ hℓne.symm
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy (W⁄K) ℓ hℓK
  let π := ofIsogeny (baseChangeFrobenius K W)
  let M := LinearMap.toMatrix b b (π.torsionLinearMap ℓ)
  have hmatrix (a c : ℤ) :
      (a : ZMod ℓ) • M - (c : ZMod ℓ) • 1 =
        LinearMap.toMatrix b b ((a • π - c • id (W⁄K).toAffine).torsionLinearMap ℓ) := by
    simp only [torsionLinearMap_sub, torsionLinearMap_zsmul, torsionLinearMap_id,
      transportSubAt952, transportZsmulAt952, LinearMap.toMatrix_id, Int.cast_smul_eq_zsmul, M]
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [LinearMap.det_toMatrix]
    simpa only [Int.cast_natCast, π] using
      det_torsionLinearMap_ofIsogeny_baseChangeFrobenius W hℓK
  · have hone : (1 - M) =
        LinearMap.toMatrix b b ((id (W⁄K).toAffine - π).torsionLinearMap ℓ) := by
      simpa only [Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub_neg] using hmatrix (-1) (-1)
    rw [hone, LinearMap.det_toMatrix, det_torsionLinearMap hℓK]
    simp only [sub_sub_cancel, Int.cast_natCast, π]
  · rw [hmatrix, LinearMap.det_toMatrix, det_torsionLinearMap hℓK, Int.cast_natCast]
end Hom
end TauCeti.Isogeny
end
end

-- TauCeti.FieldTheory.Finite.FrobeniusFixed
section
section
open Polynomial
section
namespace TauCeti
end TauCeti
open TauCeti
section
namespace TauCeti.FiniteField
end TauCeti.FiniteField
open TauCeti.FiniteField
@[simp]
theorem TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap {K L : Type*} [Field K] [Fintype K]
    [CommRing L] [IsDomain L] [Algebra K L] (a : L) :
    a ^ Fintype.card K = a ↔ a ∈ Set.range (algebraMap K L) := by
  classical
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hsplits : ((X ^ Fintype.card K - X : K[X]).map (algebraMap K K)).Splits :=
    IsSplittingField.splits (L := K) (X ^ Fintype.card K - X)
  have himg := hsplits.image_rootSet (Algebra.ofId K L)
  have hK : (X ^ Fintype.card K - X : K[X]).rootSet K = Set.univ := by
    simp [Polynomial.rootSet_def, Polynomial.aroots_def, Algebra.algebraMap_self,
      FiniteField.roots_X_pow_card_sub_X K]
  rw [Set.ext_iff] at himg
  have := himg a
  simp only [hK, Set.image_univ, Algebra.ofId_apply, mem_rootSet_of_ne hne, aeval_def,
    eval₂_sub, eval₂_X_pow, eval₂_X, sub_eq_zero] at this
  exact this.symm
section Finite
variable {K L : Type*} [Field K] [Finite K] [CommRing L] [IsDomain L] [Algebra K L]
theorem TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (a : L) :
    a ^ Nat.card K = a ↔ a ∈ Set.range (algebraMap K L) := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_self_iff_mem_range_algebraMap a
theorem TauCeti.FiniteField.pow_natCard_ne {a : L} (ha : a ∉ Set.range (algebraMap K L)) : a ^ Nat.card K ≠ a :=
  fun h => ha ((pow_natCard_eq_self_iff_mem_range_algebraMap a).mp h)
theorem TauCeti.FiniteField.units_map_algebraMap_pow_natCard (a : Kˣ) :
    Units.map (algebraMap K L : K →* L) a ^ Nat.card K = Units.map (algebraMap K L : K →* L) a :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val]
    exact (pow_natCard_eq_self_iff_mem_range_algebraMap _).mpr ⟨(a : K), rfl⟩)
end Finite
section Quadratic
variable {K L : Type*} [Field K] [Finite K]
section DivisionRing
variable [DivisionRing L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
theorem TauCeti.FiniteField.pow_natCard_pow_natCard (a : L) :
    (a ^ Nat.card K) ^ Nat.card K = a := by
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two K L
  have : Finite L := Module.finite_of_finite K
  let _ := Fintype.ofFinite L
  have hcard : Nat.card L = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), h2]
  rw [← pow_mul, ← pow_two, ← hcard, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card a
theorem TauCeti.FiniteField.units_pow_natCard_pow_natCard (a : Lˣ) :
    (a ^ Nat.card K) ^ Nat.card K = a :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact pow_natCard_pow_natCard (a : L))
end DivisionRing
variable [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
theorem TauCeti.FiniteField.units_powMonoidHom_comp_powMonoidHom :
    (powMonoidHom (Nat.card K) : Lˣ →* Lˣ).comp (powMonoidHom (Nat.card K)) = MonoidHom.id Lˣ :=
  MonoidHom.ext fun a => units_pow_natCard_pow_natCard a
theorem TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap {a : L}
    (ha : a ∉ Set.range (algebraMap K L)) : a ^ Nat.card K ∉ Set.range (algebraMap K L) := by
  intro hmem
  have h1 := (pow_natCard_eq_self_iff_mem_range_algebraMap _).mpr hmem
  rw [pow_natCard_pow_natCard] at h1
  exact ha ((pow_natCard_eq_self_iff_mem_range_algebraMap a).mp h1.symm)
end Quadratic
@[simp]
theorem AlgHom.frobeniusAlgHom_comm {K L Ω : Type*} [Field K] [Fintype K] [CommRing L]
    [Algebra K L] [CommRing Ω] [Algebra K Ω] (σ : L →ₐ[K] Ω) :
    σ.comp (FiniteField.frobeniusAlgHom K L) =
      (FiniteField.frobeniusAlgHom K Ω).comp σ := by
  ext x
  simp [FiniteField.coe_frobeniusAlgHom]
end
theorem TauCeti.algebraMap_bijective_of_pow_card_eq_self {K L : Type*} [Field K] [Fintype K] [CommRing L]
    [IsDomain L] [Algebra K L] (h : ∀ x : L, x ^ Fintype.card K = x) :
    Function.Bijective (algebraMap K L) :=
  ⟨(algebraMap K L).injective,
    fun x => (FiniteField.pow_card_eq_self_iff_mem_range_algebraMap x).mp (h x)⟩
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
section
section
namespace WeierstrassCurve.Affine.Point
variable {K L : Type*} [Field K] [Fintype K] [Field L] [DecidableEq L] [Algebra K L]
  (W : WeierstrassCurve K)
@[simp]
theorem map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange [DecidableEq K]
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom K L) P = P ↔
      P ∈ Set.range (Affine.Point.baseChange (W' := W) K L) := by
  have hmap : (Algebra.ofId K L : K → L) = algebraMap K L :=
    funext (Algebra.ofId_apply L)
  rw [Set.mem_range, exists_map_eq_iff, hmap]
  cases P with
  | zero => simp [← Affine.Point.zero_def]
  | some x y h =>
    simpa only [Affine.Point.map_some, Affine.Point.some.injEq, xCoord_some, yCoord_some,
      FiniteField.coe_frobeniusAlgHom] using and_congr
        (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap x)
        (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap y)
theorem ncard_setOf_map_frobeniusAlgHom_eq_self : {P : (W.baseChange L).toAffine.Point |
        Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom K L) P = P}.ncard =
      Nat.card W.toAffine.Point := by
  classical
  have hset : {P : (W.baseChange L).toAffine.Point |
      Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom K L) P = P} =
      Set.range (Affine.Point.baseChange (W' := W) K L) :=
    Set.ext fun P => map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange W P
  rw [hset]
  exact Set.ncard_range_of_injective (Affine.Point.map_injective _)
end WeierstrassCurve.Affine.Point
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
section
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti.Isogeny.Hom
variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]
theorem degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount [IsSepClosed K] :
    (id (W⁄K).toAffine - ofIsogeny (baseChangeFrobenius K W)).degree = W.pointCount := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [show id (W⁄K).toAffine - ofIsogeny (baseChangeFrobenius K W) =
      (-1 : ℤ) • ofIsogeny (baseChangeFrobenius K W) - (-1 : ℤ) • id (W⁄K).toAffine by
    rw [neg_one_zsmul, neg_one_zsmul, neg_sub_neg]]
  have hf := zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_ne_zero (K := K) W (-1) (-1) (by simp)
  have :=
    (isSeparable_toIsogeny_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_iff W (-1) (-1) hf).2
      (by simp)
  rw [← ofIsogeny_toIsogeny hf, degree_ofIsogeny, ← ncard_fiber_toPointHom_eq_degree _ 0,
    WeierstrassCurve.pointCount_eq_card_point,
    ← Point.ncard_setOf_map_frobeniusAlgHom_eq_self (L := K) W]
  refine congrArg Set.ncard (Set.ext fun P ↦ ?_)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← pointMap_ofIsogeny_eq_toPointHom,
    ofIsogeny_toIsogeny, neg_one_zsmul, neg_one_zsmul, neg_sub_neg, sub_pointMap, id_pointMap,
    pointMap_ofIsogeny_baseChangeFrobenius, sub_eq_zero, eq_comm]
theorem degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace [IsSepClosed K]
    (r s : ℤ) :
    ((r • ofIsogeny (baseChangeFrobenius K W) - s • id (W⁄K).toAffine).degree : ℤ) =
      (Nat.card F : ℤ) * r ^ 2 - W.frobeniusTrace * (r * s) + s ^ 2 := by
  rw [degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id W r s,
    degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount, WeierstrassCurve.frobeniusTrace_def]
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
section
private theorem transportSubAt956 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (a b : M) : f (a-b) = f a - f b := map_sub f a b
private theorem transportNsmulAt956 {M N H : Type*} [FunLike H M N] [AddMonoid M] [AddMonoid N]
    [AddMonoidHomClass H M N] (f : H) (n : ℕ) (a : M) : f (n • a) = n • f a := map_nsmul f n a
private theorem transportZsmulAt956 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (n : ℤ) (a : M) : f (n • a) = n • f a := map_zsmul f n a
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
namespace Hom
variable {K : Type*} [Field K] [Algebra F K] [IsSepClosed K]
private theorem torsionLinearMap_baseChangeFrobenius_comp [DecidableEq K] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0) :
    ((ofIsogeny (baseChangeFrobenius K W)).comp
        (ofIsogeny (baseChangeFrobenius K W))).torsionLinearMap ℓ =
      (W.frobeniusTrace • ofIsogeny (baseChangeFrobenius K W) -
        Nat.card F • id (W⁄K).toAffine).torsionLinearMap ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy (W⁄K) ℓ hℓK
  set π := ofIsogeny (baseChangeFrobenius K W)
  set M := LinearMap.toMatrix b b (π.torsionLinearMap ℓ)
  have hdet : M.det = (Nat.card F : ZMod ℓ) := by
    rw [LinearMap.det_toMatrix]
    exact det_torsionLinearMap_ofIsogeny_baseChangeFrobenius W hℓK
  have hdetOneSub : (1 - M).det = (W.pointCount : ZMod ℓ) := by
    rw [← degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount (K := K) W,
      ← det_torsionLinearMap hℓK, ← LinearMap.det_toMatrix b, torsionLinearMap_sub,
      torsionLinearMap_id, transportSubAt956, LinearMap.toMatrix_id]
  have htrace : M.trace = (W.frobeniusTrace : ZMod ℓ) := by
    have h := Matrix.det_one_sub_fin_two M
    rw [hdetOneSub, hdet] at h
    rw [frobeniusTrace_def]
    push_cast
    linear_combination h
  have hcayley : M * M - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 0 := by
    simpa [Matrix.charpoly_fin_two, sq, Algebra.smul_def] using Matrix.aeval_self_charpoly M
  apply (LinearMap.toMatrix b b).injective
  rw [htrace, hdet, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul] at hcayley
  rw [torsionLinearMap_comp, torsionLinearMap_sub, torsionLinearMap_zsmul, torsionLinearMap_nsmul,
    torsionLinearMap_id, LinearMap.toMatrix_comp b b b, transportSubAt956, transportZsmulAt956,
    transportNsmulAt956, LinearMap.toMatrix_id b, ← sub_eq_zero, ← hcayley]
  abel
private theorem baseChangeFrobenius_comp_baseChangeFrobenius :
    (ofIsogeny (baseChangeFrobenius K W)).comp (ofIsogeny (baseChangeFrobenius K W)) =
      W.frobeniusTrace • ofIsogeny (baseChangeFrobenius K W) - Nat.card F • id (W⁄K).toAffine := by
  classical
  refine ext_pointMap_of_prime_zsmul_eq_zero fun ℓ hℓ hℓK P hP ↦ ?_
  rw [← torsionLinearMap_apply _ ℓ ⟨P, hP⟩, ← torsionLinearMap_apply _ ℓ ⟨P, hP⟩,
    torsionLinearMap_baseChangeFrobenius_comp W hℓ hℓK]
end Hom
theorem ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny :
    (Hom.ofIsogeny (frobeniusIsogeny W)).comp (Hom.ofIsogeny (frobeniusIsogeny W)) =
      W.frobeniusTrace • Hom.ofIsogeny (frobeniusIsogeny W) - Nat.card F • Hom.id W := by
  classical
  have h := Hom.baseChangeFrobenius_comp_baseChangeFrobenius W (K := AlgebraicClosure F)
  rw [baseChangeFrobenius_def] at h
  rw [← Hom.map_inj (algebraMap F (AlgebraicClosure F))]
  simp only [Hom.map_sub, Hom.map_zsmul, Hom.map_nsmul, Hom.comp_map, Hom.id_map,
    Hom.ofIsogeny_map]
  exact h
theorem ofIsogeny_dualFrobeniusIsogeny :
    Hom.ofIsogeny (dualFrobeniusIsogeny W) =
      W.frobeniusTrace • Hom.id W - Hom.ofIsogeny (frobeniusIsogeny W) := by
  refine mul_right_cancel₀ (Hom.ofIsogeny_ne_zero (frobeniusIsogeny W)) ?_
  rw [Hom.mul_def, Hom.mul_def, ofIsogeny_dualFrobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny,
    Hom.sub_comp, Hom.zsmul_comp, Hom.id_comp,
    ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny, sub_sub_cancel]
theorem ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny :
    Hom.ofIsogeny (frobeniusIsogeny W) + Hom.ofIsogeny (dualFrobeniusIsogeny W) =
      W.frobeniusTrace • Hom.id W := by
  rw [ofIsogeny_dualFrobeniusIsogeny, add_sub_cancel]
theorem pointMap_frobeniusIsogeny_add_pointMap_dualFrobeniusIsogeny [DecidableEq F]
    (P : W.Point) :
    (Hom.ofIsogeny (frobeniusIsogeny W)).pointMap P +
        (Hom.ofIsogeny (dualFrobeniusIsogeny W)).pointMap P = W.frobeniusTrace • P := by
  rw [← Hom.add_pointMap, ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny,
    Hom.zsmul_pointMap, Hom.id_pointMap]
theorem map_frobeniusAlgHom_map_frobeniusAlgHom [Fintype F] {K : Type*} [Field K] [Algebra F K]
    [DecidableEq K] (P : (W⁄K).toAffine.Point) :
    Point.map (FiniteField.frobeniusAlgHom F K) (Point.map (FiniteField.frobeniusAlgHom F K) P) =
      W.frobeniusTrace • Point.map (FiniteField.frobeniusAlgHom F K) P - Nat.card F • P := by
  have h : (Hom.ofIsogeny (baseChangeFrobenius K W)).comp
        (Hom.ofIsogeny (baseChangeFrobenius K W)) =
      W.frobeniusTrace • Hom.ofIsogeny (baseChangeFrobenius K W) -
        Nat.card F • Hom.id (W⁄K).toAffine := by
    have h := congrArg (fun f ↦ Hom.map f (algebraMap F K))
      (ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W)
    simp only [Hom.map_sub, Hom.map_zsmul, Hom.map_nsmul, Hom.comp_map, Hom.id_map,
      Hom.ofIsogeny_map] at h
    rw [baseChangeFrobenius_def]
    exact h
  have hP := congrArg (fun f ↦ Hom.pointMap f P) h
  simp only [Hom.sub_pointMap, Hom.zsmul_pointMap, Hom.nsmul_pointMap, Hom.comp_pointMap,
    Hom.id_pointMap, Hom.pointMap_ofIsogeny_baseChangeFrobenius] at hP
  exact hP
end TauCeti.Isogeny
end
end

-- TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
section
section
noncomputable section
open Complex PeriodPair Filter
open scoped Real UpperHalfPlane
namespace UpperHalfPlane
def periodPair (z : ℍ) : PeriodPair where
  ω₁ := z
  ω₂ := 1
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t h ↦ ?_
    have hs : s = 0 := by
      have him := congrArg Complex.im h
      simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_one, Complex.zero_im] at him
      exact (mul_eq_zero.mp him).resolve_right z.im_pos.ne'
    subst hs
    simpa using h
@[simp]
lemma periodPair_ω₁ (z : ℍ) : z.periodPair.ω₁ = z := (rfl)
@[simp]
lemma periodPair_ω₂ (z : ℍ) : z.periodPair.ω₂ = 1 := (rfl)
end UpperHalfPlane
namespace PeriodPair
lemma ext {L L' : PeriodPair} (h₁ : L.ω₁ = L'.ω₁) (h₂ : L.ω₂ = L'.ω₂) : L = L' := by
  cases L
  cases L'
  congr
instance instSMulUnitsComplex : SMul ℂˣ PeriodPair where
  smul c L :=
    { ω₁ := c * L.ω₁
      ω₂ := c * L.ω₂
      indep := by
        have h : ![c * L.ω₁, c * L.ω₂] = (LinearMap.mulLeft ℝ (c : ℂ)) ∘ ![L.ω₁, L.ω₂] := by
          ext i
          fin_cases i <;> rfl
        rw [h]
        exact L.indep.map' (LinearMap.mulLeft ℝ (c : ℂ))
          (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ c.ne_zero)) }
variable (L : PeriodPair) (c : ℂˣ)
@[simp]
lemma smul_ω₁ : (c • L).ω₁ = c * L.ω₁ := rfl
@[simp]
lemma smul_ω₂ : (c • L).ω₂ = c * L.ω₂ := rfl
instance instMulActionUnitsComplex : MulAction ℂˣ PeriodPair where
  one_smul L := by apply PeriodPair.ext <;> simp
  mul_smul c d L := by apply PeriodPair.ext <;> simp [mul_assoc]
lemma lattice_smul : (c • L).lattice = L.lattice.map (LinearMap.mulLeft ℤ (c : ℂ)) := by
  simp [lattice, Submodule.map_span]
def latticeSMulEquiv : L.lattice ≃ₗ[ℤ] (c • L).lattice :=
  (Submodule.equivMapOfInjective _ (mul_right_injective₀ c.ne_zero) L.lattice).trans
    (LinearEquiv.ofEq _ _ (L.lattice_smul c).symm)
@[simp]
lemma coe_latticeSMulEquiv (l : L.lattice) : (L.latticeSMulEquiv c l : ℂ) = c * l := by
  simp only [latticeSMulEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact Submodule.coe_equivMapOfInjective_apply ..
@[simp]
lemma mul_mem_lattice_smul_iff {x : ℂ} : (c : ℂ) * x ∈ (c • L).lattice ↔ x ∈ L.lattice := by
  rw [lattice_smul, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ mul_right_injective₀ c.ne_zero hyx ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩
@[simp]
lemma G_smul (n : ℕ) : (c • L).G n = L.G n / (c : ℂ) ^ n := by
  rw [G, G, ← (L.latticeSMulEquiv c).toEquiv.tsum_eq, div_eq_mul_inv, ← tsum_mul_right]
  simp [mul_pow, mul_comm]
@[simp]
lemma g₂_smul : (c • L).g₂ = L.g₂ / (c : ℂ) ^ 4 := by
  rw [g₂, g₂, G_smul, mul_div_assoc]
@[simp]
lemma g₃_smul : (c • L).g₃ = L.g₃ / (c : ℂ) ^ 6 := by
  rw [g₃, g₃, G_smul, mul_div_assoc]
@[simp]
lemma weierstrassP_smul (z : ℂ) : ℘[c • L] (c * z) = ℘[L] z / (c : ℂ) ^ 2 := by
  rw [weierstrassP, weierstrassP, ← (L.latticeSMulEquiv c).toEquiv.tsum_eq, div_eq_mul_inv,
    ← tsum_mul_right]
  congr 1 with l
  simp only [LinearEquiv.coe_toEquiv, coe_latticeSMulEquiv, ← mul_sub, mul_pow, one_div, mul_inv]
  ring
@[simp]
lemma derivWeierstrassP_smul (z : ℂ) : ℘'[c • L] (c * z) = ℘'[L] z / (c : ℂ) ^ 3 := by
  rw [derivWeierstrassP, derivWeierstrassP, ← (L.latticeSMulEquiv c).toEquiv.tsum_eq,
    neg_div, div_eq_mul_inv, ← tsum_mul_right]
  congr 2 with l
  simp only [LinearEquiv.coe_toEquiv, coe_latticeSMulEquiv, ← mul_sub, mul_pow, div_eq_mul_inv,
    mul_inv]
  ring
lemma G_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) : L.G = L'.G := by
  ext n
  rw [G, G, h]
lemma weierstrassP_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    ℘[L] = ℘[L'] := by
  ext z
  rw [weierstrassP, weierstrassP, h]
lemma derivWeierstrassP_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    ℘'[L] = ℘'[L'] := by
  ext z
  rw [derivWeierstrassP, derivWeierstrassP, h]
lemma lattice_smul_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    (c • L).lattice = (c • L').lattice := by
  rw [lattice_smul, lattice_smul, h]
lemma ω₁_ne_zero : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0
lemma ω₂_ne_zero : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1
lemma countable_lattice : (L.lattice : Set ℂ).Countable :=
  countable_of_Lindelof_of_discrete (X := L.lattice)
lemma eventually_notMem_lattice (l₀ : ℂ) : ∀ᶠ u in nhdsWithin l₀ {l₀}ᶜ, u ∉ L.lattice := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds l₀),
    self_mem_nhdsWithin] with u hu hne using fun h ↦ hu ⟨h, hne⟩
lemma im_ω₁_div_ω₂_ne_zero : (L.ω₁ / L.ω₂).im ≠ 0 := by
  intro h
  have hr : ((L.ω₁ / L.ω₂).re : ℂ) = L.ω₁ / L.ω₂ := Complex.ext (by simp) (by simp [h])
  obtain ⟨hs, -⟩ := LinearIndependent.pair_iff.mp L.indep 1 (-(L.ω₁ / L.ω₂).re) (by
    rw [one_smul, Complex.real_smul, Complex.ofReal_neg, hr, neg_mul,
      div_mul_cancel₀ _ L.ω₂_ne_zero, add_neg_cancel])
  exact one_ne_zero hs
lemma exists_lattice_eq_smul_periodPair :
    ∃ (c : ℂˣ) (τ : ℍ), L.lattice = (c • τ.periodPair).lattice := by
  rcases L.im_ω₁_div_ω₂_ne_zero.lt_or_gt with h | h
  · have h' : 0 < (L.ω₂ / L.ω₁).im := by
      rw [← inv_div, Complex.inv_im]
      exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr (div_ne_zero L.ω₁_ne_zero L.ω₂_ne_zero))
    refine ⟨Units.mk0 L.ω₁ L.ω₁_ne_zero, .mk _ h', ?_⟩
    simp only [lattice, smul_ω₁, smul_ω₂, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Units.val_mk0,
      mul_div_cancel₀ _ L.ω₁_ne_zero, mul_one, Set.pair_comm]
  · refine ⟨Units.mk0 L.ω₂ L.ω₂_ne_zero, .mk _ h, ?_⟩
    simp only [lattice, smul_ω₁, smul_ω₂, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Units.val_mk0,
      mul_div_cancel₀ _ L.ω₂_ne_zero, mul_one]
end PeriodPair
namespace UpperHalfPlane
end UpperHalfPlane
end
end
end

-- TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
section
noncomputable section
open Complex ModularForm UpperHalfPlane WeierstrassCurve
open scoped Real
namespace UpperHalfPlane
lemma G_periodPair (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    τ.periodPair.G k = 2 * riemannZeta k * E hk τ := by
  have h := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
  rw [PeriodPair.G,
    ← ((finTwoArrowEquiv ℤ).trans τ.periodPair.latticeEquivProd.symm.toEquiv).tsum_eq]
  have hE : E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := rfl
  rw [hE, mul_comm 2, mul_assoc, ← mul_assoc 2, mul_one_div_cancel two_ne_zero, one_mul, ← h]
  refine tsum_congr fun v ↦ ?_
  simp [EisensteinSeries.eisSummand, PeriodPair.latticeEquiv_symm_apply]
lemma g₂_periodPair (τ : ℍ) : τ.periodPair.g₂ = 4 * π ^ 4 / 3 * E₄ τ := by
  rw [PeriodPair.g₂, G_periodPair τ (by norm_num), Nat.cast_ofNat, riemannZeta_four]
  ring
lemma g₃_periodPair (τ : ℍ) : τ.periodPair.g₃ = 8 * π ^ 6 / 27 * E₆ τ := by
  have hζ : riemannZeta 6 = π ^ 6 / 945 := by
    have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
    norm_num [show bernoulli 6 = 1 / 42 by decide +kernel, Nat.factorial] at h
    rw [h]
    ring
  rw [PeriodPair.g₃, G_periodPair τ (by norm_num), Nat.cast_ofNat, hζ]
  ring
end UpperHalfPlane
namespace PeriodPair
variable (L : PeriodPair)
def weierstrassCurve : WeierstrassCurve ℂ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -(L.g₂ / 4)
  a₆ := -(L.g₃ / 4)
@[simp] lemma weierstrassCurve_a₁ : L.weierstrassCurve.a₁ = 0 := by unfold weierstrassCurve; rfl
@[simp] lemma weierstrassCurve_a₂ : L.weierstrassCurve.a₂ = 0 := by unfold weierstrassCurve; rfl
@[simp] lemma weierstrassCurve_a₃ : L.weierstrassCurve.a₃ = 0 := by unfold weierstrassCurve; rfl
@[simp] lemma weierstrassCurve_a₄ : L.weierstrassCurve.a₄ = -(L.g₂ / 4) := by
  unfold weierstrassCurve; rfl
@[simp] lemma weierstrassCurve_a₆ : L.weierstrassCurve.a₆ = -(L.g₃ / 4) := by
  unfold weierstrassCurve; rfl
lemma weierstrassCurve_Δ : L.weierstrassCurve.Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃,
    weierstrassCurve_a₄, weierstrassCurve_a₆]
  ring
lemma weierstrassCurve_smul (c : ℂˣ) :
    (c • L).weierstrassCurve = (⟨c, 0, 0, 0⟩ : VariableChange ℂ) • L.weierstrassCurve := by
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, g₂_smul, g₃_smul] <;> ring
lemma weierstrassCurve_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.weierstrassCurve = L'.weierstrassCurve := by
  ext <;> simp [g₂, g₃, G_eq_of_lattice_eq h]
end PeriodPair
namespace UpperHalfPlane
lemma weierstrassCurve_Δ_periodPair (τ : ℍ) :
    τ.periodPair.weierstrassCurve.Δ = (2 * π) ^ 12 * discriminant τ := by
  rw [PeriodPair.weierstrassCurve_Δ, g₂_periodPair, g₃_periodPair,
    discriminant_eq_E₄_cube_sub_E₆_sq]
  ring
end UpperHalfPlane
namespace PeriodPair
variable (L : PeriodPair)
lemma weierstrassCurve_Δ_ne_zero : L.weierstrassCurve.Δ ≠ 0 := by
  obtain ⟨c, τ, h⟩ := L.exists_lattice_eq_smul_periodPair
  rw [weierstrassCurve_eq_of_lattice_eq h, weierstrassCurve_smul, variableChange_Δ,
    weierstrassCurve_Δ_periodPair]
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (mul_ne_zero (by simp [Real.pi_ne_zero])
    (discriminant_ne_zero τ))
instance : L.weierstrassCurve.IsElliptic :=
  ⟨L.weierstrassCurve_Δ_ne_zero.isUnit⟩
lemma weierstrassCurve_j :
    L.weierstrassCurve.j = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  rw [j_eq, weierstrassCurve_Δ]
  simp only [c₄, b₂, b₄, weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃,
    weierstrassCurve_a₄]
  ring
end PeriodPair
namespace UpperHalfPlane
lemma weierstrassCurve_j_periodPair (τ : ℍ) :
    τ.periodPair.weierstrassCurve.j = E₄ τ ^ 3 / discriminant τ := by
  rw [j_eq, weierstrassCurve_Δ_periodPair]
  simp only [c₄, b₂, b₄, PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
    PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄, g₂_periodPair]
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp
  ring
end UpperHalfPlane
namespace PeriodPair
variable (L : PeriodPair) {z : ℂ}
lemma equation_weierstrassP (hz : z ∉ L.lattice) :
    L.weierstrassCurve.toAffine.Equation (℘[L] z) (℘'[L] z / 2) := by
  rw [Affine.equation_iff]
  simp only [weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃, weierstrassCurve_a₄,
    weierstrassCurve_a₆]
  linear_combination L.derivWeierstrassP_sq z hz / 4
lemma nonsingular_weierstrassP (hz : z ∉ L.lattice) :
    L.weierstrassCurve.toAffine.Nonsingular (℘[L] z) (℘'[L] z / 2) :=
  Affine.equation_iff_nonsingular.mp (L.equation_weierstrassP hz)
open Classical in
def weierstrassPoint (z : ℂ) : L.weierstrassCurve.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (L.nonsingular_weierstrassP hz)
lemma weierstrassPoint_of_mem (hz : z ∈ L.lattice) : L.weierstrassPoint z = 0 := by
  simp [weierstrassPoint, hz]
lemma weierstrassPoint_of_notMem (hz : z ∉ L.lattice) :
    L.weierstrassPoint z = .some _ _ (L.nonsingular_weierstrassP hz) := by
  simp [weierstrassPoint, hz]
@[simp]
lemma weierstrassPoint_coe (l : L.lattice) : L.weierstrassPoint l = 0 :=
  L.weierstrassPoint_of_mem l.2
@[simp]
lemma weierstrassPoint_zero : L.weierstrassPoint 0 = 0 :=
  L.weierstrassPoint_of_mem (zero_mem _)
@[simp]
lemma weierstrassPoint_eq_zero_iff : L.weierstrassPoint z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ by_contra fun hz ↦ ?_, L.weierstrassPoint_of_mem⟩
  rw [L.weierstrassPoint_of_notMem hz] at h
  exact Affine.Point.some_ne_zero _ h
lemma weierstrassPoint_add_coe (z : ℂ) (l : L.lattice) :
    L.weierstrassPoint (z + l) = L.weierstrassPoint z := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem hz, L.weierstrassPoint_of_mem (add_mem hz l.2)]
  · have hzl : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h l.2)
    rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hzl]
    simp [weierstrassP_add_coe, derivWeierstrassP_add_coe]
lemma periodic_weierstrassPoint (l : L.lattice) : L.weierstrassPoint.Periodic l :=
  (L.weierstrassPoint_add_coe · l)
@[simp]
lemma weierstrassPoint_neg (z : ℂ) : L.weierstrassPoint (-z) = -L.weierstrassPoint z := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem hz, L.weierstrassPoint_of_mem (neg_mem hz), Affine.Point.neg_zero]
  · rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem (by simpa using hz),
      Affine.Point.neg_some]
    simp [weierstrassP_neg, derivWeierstrassP_neg, Affine.negY, neg_div]
end PeriodPair
namespace PeriodPair
open Filter Topology
variable (L : PeriodPair) {l₀ : ℂ}
private lemma analyticAt_denominator (l₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ (z - l₀) ^ 3 * ℘'[L - l₀] z - 2) l₀ ∧
      (l₀ - l₀) ^ 3 * ℘'[L - l₀] l₀ - 2 ≠ 0 :=
  ⟨by fun_prop, by simp⟩
lemma inv_derivWeierstrassP_eq (hl₀ : l₀ ∈ L.lattice) (z : ℂ) :
    (℘'[L] z)⁻¹ = (z - l₀) ^ 3 / ((z - l₀) ^ 3 * ℘'[L - l₀] z - 2) := by
  rcases eq_or_ne z l₀ with rfl | hz
  · simp [L.derivWeierstrassP_coe ⟨z, hl₀⟩]
  have h3 : (z - l₀) ^ 3 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  rw [L.derivWeierstrassPExcept_def ⟨l₀, hl₀⟩, mul_add, mul_div_cancel₀ _ h3, add_sub_cancel_right, div_mul_cancel_left₀ h3]
lemma weierstrassP_div_derivWeierstrassP_eq (hl₀ : l₀ ∈ L.lattice) (z : ℂ) :
    ℘[L] z / ℘'[L] z = (z - l₀) * (((z - l₀) ^ 2 * (℘[L - l₀] z - 1 / l₀ ^ 2) + 1) /
      ((z - l₀) ^ 3 * ℘'[L - l₀] z - 2)) := by
  rcases eq_or_ne z l₀ with rfl | hz
  · simp [L.weierstrassP_coe ⟨z, hl₀⟩]
  have h2 : (z - l₀) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  rw [div_eq_mul_inv, L.inv_derivWeierstrassP_eq hl₀, L.weierstrassPExcept_def ⟨l₀, hl₀⟩]
  field_simp
  ring
private lemma analyticAt_cofactor (l₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ ((z - l₀) ^ 2 * (℘[L - l₀] z - 1 / l₀ ^ 2) + 1) /
      ((z - l₀) ^ 3 * ℘'[L - l₀] z - 2)) l₀ :=
  (by fun_prop : AnalyticAt ℂ (fun z ↦ (z - l₀) ^ 2 * (℘[L - l₀] z - 1 / l₀ ^ 2) + 1) l₀).div
    (L.analyticAt_denominator l₀).1 (L.analyticAt_denominator l₀).2
lemma analyticAt_inv_derivWeierstrassP {z₀ : ℂ} (h : ℘'[L] z₀ ≠ 0 ∨ z₀ ∈ L.lattice) :
    AnalyticAt ℂ (fun z ↦ (℘'[L] z)⁻¹) z₀ := by
  rcases h with h | hz₀
  · exact (L.analyticOnNhd_derivWeierstrassP z₀ fun hz ↦ h (L.derivWeierstrassP_coe ⟨z₀, hz⟩)).inv h
  · simp_rw [L.inv_derivWeierstrassP_eq hz₀]
    exact (by fun_prop : AnalyticAt ℂ (fun z ↦ (z - z₀) ^ 3) z₀).div
      (L.analyticAt_denominator z₀).1 (L.analyticAt_denominator z₀).2
lemma analyticAt_weierstrassP_div_derivWeierstrassP {z₀ : ℂ}
    (h : ℘'[L] z₀ ≠ 0 ∨ z₀ ∈ L.lattice) :
    AnalyticAt ℂ (fun z ↦ ℘[L] z / ℘'[L] z) z₀ := by
  rcases h with h | hz₀
  · have hz₀ : z₀ ∉ L.lattice := fun hz ↦ h (L.derivWeierstrassP_coe ⟨z₀, hz⟩)
    exact (L.analyticOnNhd_weierstrassP z₀ hz₀).div (L.analyticOnNhd_derivWeierstrassP z₀ hz₀) h
  · simp_rw [L.weierstrassP_div_derivWeierstrassP_eq hz₀]
    exact (by fun_prop : AnalyticAt ℂ (fun z ↦ z - z₀) z₀).mul (L.analyticAt_cofactor z₀)
lemma hasDerivAt_weierstrassP_div_derivWeierstrassP (hl₀ : l₀ ∈ L.lattice) :
    HasDerivAt (fun z ↦ ℘[L] z / ℘'[L] z) (-1 / 2) l₀ := by
  simp_rw [L.weierstrassP_div_derivWeierstrassP_eq hl₀]
  refine (((hasDerivAt_id' l₀).sub_const l₀).mul
    (L.analyticAt_cofactor l₀).differentiableAt.hasDerivAt).congr_deriv ?_
  norm_num
lemma eventually_derivWeierstrassP_ne_zero (hl₀ : l₀ ∈ L.lattice) :
    ∀ᶠ z in 𝓝[≠] l₀, ℘'[L] z ≠ 0 := by
  have h := (L.analyticAt_denominator l₀).1.continuousAt.eventually_ne
    (L.analyticAt_denominator l₀).2
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z hz (hzl : z ≠ l₀) h0
  have := L.inv_derivWeierstrassP_eq hl₀ z
  rw [h0, inv_zero, eq_comm, div_eq_zero_iff] at this
  exact this.elim (fun h ↦ sub_ne_zero.mpr hzl (pow_eq_zero_iff three_ne_zero |>.mp h)) hz
private lemma nonsingular_toAffine_affineChart {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassCurve.toProjective.Nonsingular ![℘[L] z, ℘'[L] z / 2, 1] ∧
      Projective.Point.toAffine L.weierstrassCurve.toProjective ![℘[L] z, ℘'[L] z / 2, 1] =
        L.weierstrassPoint z := by
  have hn : L.weierstrassCurve.toProjective.Nonsingular ![℘[L] z, ℘'[L] z / 2, 1] :=
    (Projective.nonsingular_some _ _).mpr (L.nonsingular_weierstrassP hz)
  rw [Projective.Point.toAffine_some hn, L.weierstrassPoint_of_notMem hz]
  exact ⟨hn, rfl⟩
private lemma nonsingular_toAffine_chartAtInfinity {z : ℂ} (h : ℘'[L] z ≠ 0 ∨ z ∈ L.lattice) :
    L.weierstrassCurve.toProjective.Nonsingular
        ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] ∧
      Projective.Point.toAffine L.weierstrassCurve.toProjective
        ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] = L.weierstrassPoint z := by
  rcases h with h | hz
  · have hz : z ∉ L.lattice := fun hz ↦ h (L.derivWeierstrassP_coe ⟨z, hz⟩)
    have hu : IsUnit (2 * (℘'[L] z)⁻¹) := by simp [h]
    have he : ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] =
        (2 * (℘'[L] z)⁻¹) • ![℘[L] z, ℘'[L] z / 2, 1] := by
      ext i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul] <;> field_simp
    rw [he, Projective.nonsingular_smul _ hu, Projective.Point.toAffine_smul _ hu]
    exact L.nonsingular_toAffine_affineChart hz
  · have he : ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] = ![0, 1, 0] := by
      simp [L.weierstrassP_coe ⟨z, hz⟩, L.derivWeierstrassP_coe ⟨z, hz⟩]
    rw [he, Projective.Point.toAffine_zero, L.weierstrassPoint_of_mem hz]
    exact ⟨Projective.nonsingular_zero, rfl⟩
private lemma analyticAt_vecCons₃ {f g h : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀) :
    AnalyticAt ℂ (fun z ↦ ![f z, g z, h z]) z₀ := by
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> assumption
theorem exists_analyticAt_toAffine_eq_weierstrassPoint (z₀ : ℂ) :
    ∃ P : ℂ → Fin 3 → ℂ, AnalyticAt ℂ P z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      L.weierstrassCurve.toProjective.Nonsingular (P z) ∧
        Projective.Point.toAffine L.weierstrassCurve.toProjective (P z) = L.weierstrassPoint z := by
  by_cases hz₀ : z₀ ∈ L.lattice
  · refine ⟨fun z ↦ ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹], ?_, ?_⟩
    · exact analyticAt_vecCons₃
        (analyticAt_const.mul (L.analyticAt_weierstrassP_div_derivWeierstrassP (.inr hz₀)))
        analyticAt_const (analyticAt_const.mul (L.analyticAt_inv_derivWeierstrassP (.inr hz₀)))
    · filter_upwards [eventually_nhdsWithin_iff.mp (L.eventually_derivWeierstrassP_ne_zero hz₀)]
        with z hz
      refine L.nonsingular_toAffine_chartAtInfinity ?_
      rcases eq_or_ne z z₀ with rfl | hne
      · exact .inr hz₀
      · exact .inl (hz hne)
  · refine ⟨fun z ↦ ![℘[L] z, ℘'[L] z / 2, 1], ?_, ?_⟩
    · exact analyticAt_vecCons₃ (L.analyticOnNhd_weierstrassP z₀ hz₀)
        ((L.analyticOnNhd_derivWeierstrassP z₀ hz₀).div_const) analyticAt_const
    · filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz₀] with z hz
      exact L.nonsingular_toAffine_affineChart hz
lemma weierstrassP_div_derivWeierstrassP_eq_of_weierstrassPoint_eq {z w : ℂ}
    (h : L.weierstrassPoint z = L.weierstrassPoint w) :
    ℘[L] z / ℘'[L] z = ℘[L] w / ℘'[L] w := by
  by_cases hz : z ∈ L.lattice
  · have hw : w ∈ L.lattice := by
      rwa [← L.weierstrassPoint_eq_zero_iff, ← h, L.weierstrassPoint_eq_zero_iff]
    simp [L.weierstrassP_coe ⟨z, hz⟩, L.weierstrassP_coe ⟨w, hw⟩]
  · have hw : w ∉ L.lattice := by
      rwa [← L.weierstrassPoint_eq_zero_iff, ← h, L.weierstrassPoint_eq_zero_iff]
    rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hw,
      Affine.Point.some.injEq] at h
    rw [h.1, (div_left_inj₀ two_ne_zero).mp h.2]
theorem exists_mem_nhds_injOn_weierstrassPoint (hl₀ : l₀ ∈ L.lattice) :
    ∃ U ∈ 𝓝 l₀, Set.InjOn L.weierstrassPoint U := by
  have h := (L.analyticAt_weierstrassP_div_derivWeierstrassP (.inr hl₀)).hasStrictDerivAt
  rw [(L.hasDerivAt_weierstrassP_div_derivWeierstrassP hl₀).deriv] at h
  obtain ⟨U, hU, hinv⟩ := (h.eventually_left_inverse (by norm_num)).exists_mem
  refine ⟨U, hU, fun z hz w hw hzw ↦ ?_⟩
  rw [← hinv z hz, ← hinv w hw,
    L.weierstrassP_div_derivWeierstrassP_eq_of_weierstrassPoint_eq hzw]
end PeriodPair
namespace PeriodPair
variable (L : PeriodPair)
private lemma inv_weierstrassP_sub_eq (x : ℂ) {l₀ z : ℂ} (hl₀ : l₀ ∈ L.lattice) (hz : z ≠ l₀) :
    (℘[L] z - x)⁻¹ = (z - l₀) ^ 2 / ((z - l₀) ^ 2 * (℘[L - l₀] z - 1 / l₀ ^ 2 - x) + 1) := by
  have h2 : (z - l₀) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  rw [L.weierstrassPExcept_def ⟨l₀, hl₀⟩,
    show (z - l₀) ^ 2 * (℘[L] z + (1 / l₀ ^ 2 - 1 / (z - l₀) ^ 2) - 1 / l₀ ^ 2 - x) + 1 =
      (z - l₀) ^ 2 * (℘[L] z - x) by field_simp; ring,
    div_mul_cancel_left₀ h2]
theorem exists_weierstrassP_eq (x : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = x := by
  classical
  by_contra! h
  let f : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have hdiff : Differentiable ℂ f := by
    intro z₀
    by_cases hz₀ : z₀ ∈ L.lattice
    ·
      have hg : AnalyticAt ℂ (fun z ↦ (z - z₀) ^ 2 * (℘[L - z₀] z - 1 / z₀ ^ 2 - x) + 1) z₀ := by
        have := L.analyticAt_weierstrassPExcept z₀
        fun_prop
      refine (((by fun_prop : AnalyticAt ℂ (fun z ↦ (z - z₀) ^ 2) z₀).div hg
        (by simp)).differentiableAt).congr_of_eventuallyEq ?_
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z₀] with z hz
      rcases eq_or_ne z z₀ with rfl | hzz
      · simp [f, hz₀]
      · have hzl : z ∉ L.lattice := fun h ↦ hz ⟨h, hzz⟩
        simp only [f, hzl, ↓reduceIte]
        exact L.inv_weierstrassP_sub_eq x hz₀ hzz
    · refine (((L.analyticOnNhd_weierstrassP z₀ hz₀).sub analyticAt_const).inv
        (sub_ne_zero.mpr (h z₀ hz₀))).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz₀] with z hz
      simp [f, show z ∉ L.lattice from hz]
  have hper : ∀ z w, w ∈ L.lattice → f (z + w) = f z := fun z w hw ↦ by
    lift w to L.lattice using hw
    simp [f, L.lattice.add_mem_iff_left w.2, weierstrassP_add_coe]
  have h0 := hdiff.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice f hdiff.continuous hper).isBounded
    (L.ω₁ / 2) 0
  simp only [f, L.ω₁_div_two_notMem_lattice, zero_mem, ↓reduceIte] at h0
  exact inv_ne_zero (sub_ne_zero.mpr (h _ L.ω₁_div_two_notMem_lattice)) h0
theorem weierstrassPoint_surjective : Function.Surjective L.weierstrassPoint := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, L.weierstrassPoint_zero⟩
  obtain ⟨z, hz, rfl⟩ := L.exists_weierstrassP_eq x
  have hy : y ^ 2 = (℘'[L] z / 2) ^ 2 := by
    have h₁ := (Affine.equation_iff ..).mp h.1
    have h₂ := (Affine.equation_iff ..).mp (L.equation_weierstrassP hz)
    simp only [weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃] at h₁ h₂
    linear_combination h₁ - h₂
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl | rfl
  · exact ⟨z, L.weierstrassPoint_of_notMem hz⟩
  · refine ⟨-z, ?_⟩
    rw [weierstrassPoint_neg, L.weierstrassPoint_of_notMem hz, Affine.Point.neg_some]
    simp [Affine.negY]
end PeriodPair
namespace PeriodPair
variable {L L' : PeriodPair} {c : ℂˣ}
lemma weierstrassCurve_eq_smul_of_lattice_eq (h : L'.lattice = (c • L).lattice) :
    L'.weierstrassCurve = (⟨c, 0, 0, 0⟩ : VariableChange ℂ) • L.weierstrassCurve := by
  rw [weierstrassCurve_eq_of_lattice_eq h, weierstrassCurve_smul]
lemma weierstrassCurve_j_eq_of_lattice_eq_smul (h : L'.lattice = (c • L).lattice) :
    L'.weierstrassCurve.j = L.weierstrassCurve.j := by
  simp only [weierstrassCurve_eq_smul_of_lattice_eq h, variableChange_j]
def pointAddEquivOfLatticeEq (h : L'.lattice = (c • L).lattice) :
    L'.weierstrassCurve.toAffine.Point ≃+ L.weierstrassCurve.toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
    (weierstrassCurve_eq_smul_of_lattice_eq h)).trans
    (Affine.Point.addEquivVariableChange L.weierstrassCurve _)
lemma pointAddEquivOfLatticeEq_some (h : L'.lattice = (c • L).lattice) {x y x' y' : ℂ}
    (hxy : L'.weierstrassCurve.toAffine.Nonsingular x y)
    (hxy' : L.weierstrassCurve.toAffine.Nonsingular x' y') (hx : x' = c ^ 2 * x)
    (hy : y' = c ^ 3 * y) :
    pointAddEquivOfLatticeEq h (.some x y hxy) = .some x' y' hxy' := by
  simp [pointAddEquivOfLatticeEq, Affine.Point.cast_some (weierstrassCurve_eq_smul_of_lattice_eq h),
    hx, hy]
@[simp]
theorem pointAddEquivOfLatticeEq_weierstrassPoint (h : L'.lattice = (c • L).lattice) (z : ℂ) :
    pointAddEquivOfLatticeEq h (L'.weierstrassPoint (c * z)) = L.weierstrassPoint z := by
  have hmem : (c : ℂ) * z ∈ L'.lattice ↔ z ∈ L.lattice := by
    rw [h, mul_mem_lattice_smul_iff]
  by_cases hz : z ∈ L.lattice
  · rw [L'.weierstrassPoint_of_mem (hmem.mpr hz), L.weierstrassPoint_of_mem hz, map_zero]
  rw [L'.weierstrassPoint_of_notMem (mt hmem.mp hz), L.weierstrassPoint_of_notMem hz]
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  refine pointAddEquivOfLatticeEq_some h _ _ ?_ ?_
  · rw [weierstrassP_eq_of_lattice_eq h, weierstrassP_smul]
    field_simp
  · rw [derivWeierstrassP_eq_of_lattice_eq h, derivWeierstrassP_smul]
    field_simp
@[simp]
theorem pointAddEquivOfLatticeEq_symm_weierstrassPoint (h : L'.lattice = (c • L).lattice)
    (z : ℂ) : (pointAddEquivOfLatticeEq h).symm (L.weierstrassPoint z) =
      L'.weierstrassPoint (c * z) := by
  rw [AddEquiv.symm_apply_eq, pointAddEquivOfLatticeEq_weierstrassPoint]
end PeriodPair
end
end

-- TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
section
noncomputable section
open Complex Filter Topology WeierstrassCurve
namespace PeriodPair
variable (L : PeriodPair) {z w : ℂ}
lemma hasDerivAt_weierstrassP (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z := by
  simpa using (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
theorem hasDerivAt_derivWeierstrassP (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  have hopen := L.isClosed_lattice.isOpen_compl
  have hmul : ∀ u ∉ L.lattice,
      ℘'[L] u * (deriv ℘'[L] u - (6 * ℘[L] u ^ 2 - L.g₂ / 2)) = 0 := by
    intro u hu
    have h℘ := L.hasDerivAt_weierstrassP hu
    have h1 := ((L.analyticOnNhd_derivWeierstrassP u hu).differentiableAt.hasDerivAt).pow 2
    have h2 := (((h℘.pow 3).const_mul 4).sub (h℘.const_mul L.g₂)).sub_const L.g₃
    have heq : (fun v ↦ ℘'[L] v ^ 2) =ᶠ[𝓝 u]
        fun v ↦ 4 * ℘[L] v ^ 3 - L.g₂ * ℘[L] v - L.g₃ := by
      filter_upwards [hopen.mem_nhds hu] with v hv using L.derivWeierstrassP_sq v hv
    have := h1.unique (h2.congr_of_eventuallyEq heq)
    linear_combination this / 2
  have hk : ContinuousAt (fun u ↦ deriv ℘'[L] u - (6 * ℘[L] u ^ 2 - L.g₂ / 2)) z := by
    have := (L.analyticOnNhd_derivWeierstrassP.deriv z hz).continuousAt
    have := (L.analyticOnNhd_weierstrassP z hz).continuousAt
    fun_prop
  have hz' : deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
    rcases (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero
      with h | h
    ·
      have h0 := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (L.countable_lattice.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected hz h
      obtain ⟨u, hu, hul⟩ := ((L.eventually_derivWeierstrassP_ne_zero (zero_mem _)).and
        (L.eventually_notMem_lattice 0)).exists
      exact (hu (h0 hul)).elim
    · refine sub_eq_zero.mp (tendsto_nhds_unique
        (hk.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))) (tendsto_const_nhds.congr' ?_))
      filter_upwards [h, L.eventually_notMem_lattice z] with u hu hul
      exact ((mul_eq_zero.mp (hmul u hul)).resolve_left hu).symm
  exact hz' ▸ (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
@[simp]
lemma deriv_derivWeierstrassP (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 :=
  (L.hasDerivAt_derivWeierstrassP hz).deriv
private lemma hasDerivAt_addition (s : ℂ) (hz : z ∉ L.lattice) (hsz : s - z ∉ L.lattice)
    (hne : ℘[L] z ≠ ℘[L] (s - z)) :
    HasDerivAt (fun u ↦ ℘[L] u + ℘[L] (s - u) -
      ((℘'[L] u - ℘'[L] (s - u)) / (2 * (℘[L] u - ℘[L] (s - u)))) ^ 2) 0 z := by
  have h1 := L.hasDerivAt_weierstrassP hz
  have h2 := (L.hasDerivAt_weierstrassP hsz).comp_const_sub s z
  have hD : 2 * (℘[L] z - ℘[L] (s - z)) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
  refine ((h1.add h2).sub ((((L.hasDerivAt_derivWeierstrassP hz).sub
    ((L.hasDerivAt_derivWeierstrassP hsz).comp_const_sub s z)).div
      ((h1.sub h2).const_mul 2) hD).pow 2)).congr_deriv ?_
  have hne' := sub_ne_zero.mpr hne
  simp only [Pi.sub_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  field_simp
  linear_combination 2 * (℘'[L] z - ℘'[L] (s - z)) *
    (L.derivWeierstrassP_sq z hz - L.derivWeierstrassP_sq _ hsz)
private lemma eventually_weierstrassP_ne {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    ∀ᶠ t in 𝓝[≠] 0, ℘[L] t ≠ g t := by
  have hcont : ContinuousAt (fun t ↦ 1 + t ^ 2 * (L.weierstrassPExcept 0 t - g t)) 0 := by
    have := (L.analyticAt_weierstrassPExcept 0).continuousAt
    fun_prop
  filter_upwards [nhdsWithin_le_nhds (hcont.eventually_ne
    (by simp : 1 + (0 : ℂ) ^ 2 * (L.weierstrassPExcept 0 0 - g 0) ≠ 0)), self_mem_nhdsWithin]
    with t ht (ht0 : t ≠ 0) heq
  apply ht
  rw [← heq, ← L.weierstrassPExcept_add ⟨0, zero_mem _⟩]
  simp only [sub_zero]
  field_simp
  ring
private lemma tendsto_addition (s : ℂ) (hs : s ∉ L.lattice) :
    Tendsto (fun z ↦ ℘[L] z + ℘[L] (s - z) -
      ((℘'[L] z - ℘'[L] (s - z)) / (2 * (℘[L] z - ℘[L] (s - z)))) ^ 2) (𝓝[≠] 0)
      (𝓝 (-℘[L] s)) := by
  set D : ℂ → ℂ := fun z ↦ 1 + z ^ 2 * (L.weierstrassPExcept 0 z - ℘[L] (s - z))
  set F : ℂ → ℂ := fun z ↦ L.weierstrassPExcept 0 z + ℘[L] (s - z) -
    (z ^ 4 * (L.derivWeierstrassPExcept 0 z - ℘'[L] (s - z)) ^ 2 -
      4 * z * (L.derivWeierstrassPExcept 0 z - ℘'[L] (s - z)) -
      8 * (L.weierstrassPExcept 0 z - ℘[L] (s - z)) -
      4 * z ^ 2 * (L.weierstrassPExcept 0 z - ℘[L] (s - z)) ^ 2) / (4 * D z ^ 2)
  have hs' : s - 0 ∉ L.lattice := by simpa using hs
  have hp : ContinuousAt (fun z ↦ ℘[L] (s - z)) 0 :=
    (L.analyticOnNhd_weierstrassP _ hs').continuousAt.comp (by fun_prop)
  have hq : ContinuousAt (fun z ↦ ℘'[L] (s - z)) 0 :=
    (L.analyticOnNhd_derivWeierstrassP _ hs').continuousAt.comp (by fun_prop)
  have ha := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hb := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hD0 : D 0 = 1 := by simp [D]
  have hF : ContinuousAt F 0 :=
    (by fun_prop : ContinuousAt (fun z ↦ L.weierstrassPExcept 0 z + ℘[L] (s - z)) 0).sub
      ((by fun_prop : ContinuousAt (fun z ↦ z ^ 4 *
        (L.derivWeierstrassPExcept 0 z - ℘'[L] (s - z)) ^ 2 -
        4 * z * (L.derivWeierstrassPExcept 0 z - ℘'[L] (s - z)) -
        8 * (L.weierstrassPExcept 0 z - ℘[L] (s - z)) -
        4 * z ^ 2 * (L.weierstrassPExcept 0 z - ℘[L] (s - z)) ^ 2) 0).div
        (by fun_prop) (by simp [hD0]))
  have hF0 : F 0 = -℘[L] s := by
    simp only [F, hD0]
    norm_num
    ring
  refine hF0 ▸ (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [L.eventually_weierstrassP_ne hp, self_mem_nhdsWithin] with z hne (hz0 : z ≠ 0)
  have key : ℘[L] z - ℘[L] (s - z) = D z / z ^ 2 := by
    rw [← L.weierstrassPExcept_add ⟨0, zero_mem _⟩ z]
    simp only [D, sub_zero]
    field_simp
    ring
  have hDz : D z ≠ 0 := by
    have := sub_ne_zero.mpr hne
    rw [key] at this
    exact (div_ne_zero_iff.mp this).1
  simp only [F, key]
  rw [← L.weierstrassPExcept_add ⟨0, zero_mem _⟩ z,
    ← L.derivWeierstrassPExcept_sub ⟨0, zero_mem _⟩ z]
  simp only [sub_zero]
  field_simp
  simp only [D]
  ring
private lemma exists_isOpen_addition (s : ℂ) (hs : s ∉ L.lattice) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, z ∉ L.lattice ∧ s - z ∉ L.lattice ∧
      4 * (℘[L] z + ℘[L] (s - z) + ℘[L] s) * (℘[L] z - ℘[L] (s - z)) ^ 2 =
        (℘'[L] z - ℘'[L] (s - z)) ^ 2 := by
  set h : ℂ → ℂ := fun z ↦ ℘[L] z + ℘[L] (s - z) -
    ((℘'[L] z - ℘'[L] (s - z)) / (2 * (℘[L] z - ℘[L] (s - z)))) ^ 2
  have hp : ContinuousAt (fun z ↦ ℘[L] (s - z)) 0 :=
    (L.analyticOnNhd_weierstrassP (s - 0) (by simpa using hs)).continuousAt.comp (by fun_prop)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      z ∉ L.lattice ∧ s - z ∉ L.lattice ∧ ℘[L] z ≠ ℘[L] (s - z) := by
    filter_upwards [eventually_nhdsWithin_iff.mp (L.eventually_notMem_lattice 0),
      (by fun_prop : ContinuousAt (fun z : ℂ ↦ s - z) 0).eventually
        (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hs)),
      eventually_nhdsWithin_iff.mp (L.eventually_weierstrassP_ne hp)] with z h₁ h₂ h₃ hz
      using ⟨h₁ hz, h₂, h₃ hz⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set V : Set ℂ := Metric.ball 0 r ∩ {z | 0 < z.re}
  have hVopen : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_re)
  have hV0 : V ⊆ {0}ᶜ := fun z hz h ↦ by simp_all [V]
  have hV : ∀ z ∈ V, z ∉ L.lattice ∧ s - z ∉ L.lattice ∧ ℘[L] z ≠ ℘[L] (s - z) := fun z hz ↦
    hball z hz.1 (hV0 hz)
  have hconst : ∀ z ∈ V, ∀ z' ∈ V, h z = h z' := fun z hz z' hz' ↦
    hVopen.is_const_of_deriv_eq_zero
      ((convex_ball _ _).inter (convex_halfSpace_re_gt 0)).isPreconnected
      (fun u hu ↦ (L.hasDerivAt_addition s (hV u hu).1 (hV u hu).2.1 (hV u hu).2.2)
        |>.differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (L.hasDerivAt_addition s (hV u hu).1 (hV u hu).2.1 (hV u hu).2.2).deriv) hz hz'
  have hcl : (0 : ℂ) ∈ closure V := by
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    have hm : 0 < min ε r := lt_min hε hr
    refine ⟨(min ε r / 2 : ℝ), ⟨?_, ?_⟩, ?_⟩
    · simpa [abs_of_pos hm] using (half_lt_self hm).trans_le (min_le_right _ _)
    · simpa using hm
    · simpa [abs_of_pos hm] using (half_lt_self hm).trans_le (min_le_left _ _)
  have hval : ∀ z ∈ V, h z = -℘[L] s := by
    intro z hz
    have := mem_closure_iff_nhdsWithin_neBot.mp hcl
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      ((L.tendsto_addition s hs).mono_left (nhdsWithin_mono _ hV0))
    filter_upwards [self_mem_nhdsWithin] with u hu using hconst z hz u hu
  refine ⟨V, hVopen, closure_nonempty_iff.mp ⟨0, hcl⟩, fun z hz ↦ ⟨(hV z hz).1, (hV z hz).2.1, ?_⟩⟩
  have h' := hval z hz
  have hne' := sub_ne_zero.mpr (hV z hz).2.2
  simp only [h] at h'
  field_simp at h'
  linear_combination h'
private lemma addition_poly (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z + w ∉ L.lattice) :
    4 * (℘[L] z + ℘[L] w + ℘[L] (z + w)) * (℘[L] z - ℘[L] w) ^ 2 = (℘'[L] z - ℘'[L] w) ^ 2 := by
  set s := z + w
  obtain ⟨V, hVo, ⟨z₀, hz₀⟩, hV⟩ := L.exists_isOpen_addition s hzw
  set U : Set ℂ := (↑L.lattice ∪ (s - ·) ⁻¹' ↑L.lattice)ᶜ
  have hU : IsPreconnected U :=
    ((L.countable_lattice.union (L.countable_lattice.preimage sub_right_injective)
      ).isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hmem : ∀ {u}, u ∉ L.lattice → s - u ∉ L.lattice → u ∈ U := fun h₁ h₂ ↦ by
    simp [U, h₁, h₂]
  have han : AnalyticOnNhd ℂ (fun u ↦ 4 * (℘[L] u + ℘[L] (s - u) + ℘[L] s) *
      (℘[L] u - ℘[L] (s - u)) ^ 2 - (℘'[L] u - ℘'[L] (s - u)) ^ 2) U := by
    intro u hu
    simp only [U, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, SetLike.mem_coe,
      not_or] at hu
    have h₁ := L.analyticOnNhd_weierstrassP u hu.1
    have h₂ : AnalyticAt ℂ (fun u ↦ ℘[L] (s - u)) u :=
      (L.analyticOnNhd_weierstrassP (s - u) hu.2).comp (by fun_prop)
    have h₃ := L.analyticOnNhd_derivWeierstrassP u hu.1
    have h₄ : AnalyticAt ℂ (fun u ↦ ℘'[L] (s - u)) u :=
      (L.analyticOnNhd_derivWeierstrassP (s - u) hu.2).comp (by fun_prop)
    exact ((analyticAt_const.mul ((h₁.add h₂).add analyticAt_const)).mul
      ((h₁.sub h₂).pow 2)).sub ((h₃.sub h₄).pow 2)
  have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU
    (hmem (hV z₀ hz₀).1 (hV z₀ hz₀).2.1)
    (by filter_upwards [hVo.mem_nhds hz₀] with u hu using sub_eq_zero.mpr (hV u hu).2.2)
  have h := sub_eq_zero.mp (h0 (hmem hz (by simpa [s] using hw)))
  simpa [s] using h
private lemma add_notMem_lattice_of_weierstrassP_ne (h : ℘[L] z ≠ ℘[L] w) :
    z + w ∉ L.lattice := fun hzw ↦ h <| by
  have hw : w = -z + ((⟨z + w, hzw⟩ : L.lattice) : ℂ) := by simp
  rw [hw, L.weierstrassP_add_coe, weierstrassP_neg]
theorem weierstrassP_add (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (h : ℘[L] z ≠ ℘[L] w) :
    ℘[L] (z + w) = ((℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)) ^ 2 / 4 - ℘[L] z - ℘[L] w := by
  have := L.addition_poly hz hw (L.add_notMem_lattice_of_weierstrassP_ne h)
  have h' := sub_ne_zero.mpr h
  field_simp
  linear_combination this
theorem derivWeierstrassP_add (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (h : ℘[L] z ≠ ℘[L] w) :
    ℘'[L] (z + w) =
      -((℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)) * (℘[L] (z + w) - ℘[L] z) - ℘'[L] z := by
  have hzw := L.add_notMem_lattice_of_weierstrassP_ne h
  have hev : (fun u ↦ ℘[L] (u + w)) =ᶠ[𝓝 z]
      fun u ↦ ((℘'[L] u - ℘'[L] w) / (℘[L] u - ℘[L] w)) ^ 2 / 4 - ℘[L] u - ℘[L] w := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      (L.analyticOnNhd_weierstrassP z hz).continuousAt.eventually_ne h] with u hu hne
      using L.weierstrassP_add hu hw hne
  have h₁ := L.hasDerivAt_weierstrassP hz
  have h' := sub_ne_zero.mpr h
  have hd := ((((((L.hasDerivAt_derivWeierstrassP hz).sub_const (℘'[L] w)).div
    (h₁.sub_const (℘[L] w)) h').pow 2).div_const 4).sub h₁).sub_const (℘[L] w)
  have := ((L.hasDerivAt_weierstrassP hzw).comp_add_const z w).unique
    (hd.congr_of_eventuallyEq hev)
  rw [this, L.weierstrassP_add hz hw h]
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  linear_combination
    -(℘'[L] z - ℘'[L] w) * (L.derivWeierstrassP_sq z hz - L.derivWeierstrassP_sq w hw)
private lemma weierstrassPoint_add_of_weierstrassP_ne (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (h : ℘[L] z ≠ ℘[L] w) :
    L.weierstrassPoint (z + w) = L.weierstrassPoint z + L.weierstrassPoint w := by
  have hzw := L.add_notMem_lattice_of_weierstrassP_ne h
  have h' := sub_ne_zero.mpr h
  rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hw,
    L.weierstrassPoint_of_notMem hzw, Affine.Point.add_of_X_ne h, Affine.Point.some.injEq,
    Affine.slope_of_X_ne h]
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, weierstrassCurve_a₁,
    weierstrassCurve_a₂, weierstrassCurve_a₃]
  constructor
  · rw [L.weierstrassP_add hz hw h]
    field_simp
    ring
  · rw [L.derivWeierstrassP_add hz hw h, L.weierstrassP_add hz hw h]
    field_simp
    ring
private lemma eventually_weierstrassP_add_ne (hw : w ∉ L.lattice) :
    ∀ᶠ t in 𝓝[≠] 0, ℘[L] (w + t) ≠ ℘[L] w := by
  have hw' : w + 0 ∉ L.lattice := by simpa using hw
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), w + t ∉ L.lattice :=
    (by fun_prop : ContinuousAt (fun t : ℂ ↦ w + t) 0).eventually
      (L.isClosed_lattice.isOpen_compl.mem_nhds hw')
  have han : AnalyticAt ℂ (fun t ↦ ℘[L] (w + t) - ℘[L] w) 0 :=
    ((L.analyticOnNhd_weierstrassP _ hw').comp (by fun_prop)).sub analyticAt_const
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h' : (fun t ↦ ℘[L] (w + t) - ℘[L] w) =ᶠ[𝓝 0] 0 := h
    have hd : (fun t ↦ ℘'[L] (w + t)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [h'.deriv, hev] with t ht htl
      rw [← ((L.hasDerivAt_weierstrassP htl).comp_const_add w t).sub_const (℘[L] w) |>.deriv, ht]
      simp
    have h₁ : ℘'[L] w = 0 := by simpa using hd.self_of_nhds
    have h₂ : 6 * ℘[L] w ^ 2 - L.g₂ / 2 = 0 := by
      simpa using ((L.hasDerivAt_derivWeierstrassP hw').comp_const_add w 0).unique
        ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hd)
    have hns := (Affine.nonsingular_iff _ _).mp (L.nonsingular_weierstrassP hw)
    simp only [weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃, weierstrassCurve_a₄,
      h₁] at hns
    rcases hns.2 with h | h
    · exact h (by linear_combination -h₂ / 2)
    · exact h (by ring)
  · filter_upwards [h] with t ht using sub_ne_zero.mp ht
set_option maxHeartbeats 480000 in
@[simp]
theorem weierstrassPoint_add (z w : ℂ) :
    L.weierstrassPoint (z + w) = L.weierstrassPoint z + L.weierstrassPoint w := by
  by_cases hz : z ∈ L.lattice
  · rw [add_comm, L.weierstrassPoint_add_coe w ⟨z, hz⟩, L.weierstrassPoint_of_mem hz, zero_add]
  by_cases hw : w ∈ L.lattice
  · rw [L.weierstrassPoint_add_coe z ⟨w, hw⟩, L.weierstrassPoint_of_mem hw, add_zero]
  by_cases hzw : z + w ∈ L.lattice
  ·
    have hw' : w = -z + ((⟨z + w, hzw⟩ : L.lattice) : ℂ) := by simp
    rw [L.weierstrassPoint_of_mem hzw, hw', L.weierstrassPoint_add_coe, weierstrassPoint_neg, add_neg_cancel]
  rcases ne_or_eq (℘[L] z) (℘[L] w) with h | h
  · exact L.weierstrassPoint_add_of_weierstrassP_ne hz hw h
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), w + t ∉ L.lattice := by
    have hw' : w + 0 ∉ L.lattice := by simpa using hw
    exact (by fun_prop : ContinuousAt (fun t : ℂ ↦ w + t) 0).eventually
      (L.isClosed_lattice.isOpen_compl.mem_nhds hw')
  obtain ⟨t, ht, ht₁, ht₂, ht₃, ht₄⟩ := ((L.eventually_notMem_lattice 0).and
    ((L.eventually_weierstrassP_ne continuousAt_const).and
    ((L.eventually_weierstrassP_ne continuousAt_const).and
    ((L.eventually_weierstrassP_add_ne hw).and (nhdsWithin_le_nhds hev))))).exists
  have e₁ := L.weierstrassPoint_add_of_weierstrassP_ne hzw ht (Ne.symm ht₁)
  have e₂ := L.weierstrassPoint_add_of_weierstrassP_ne hz ht₄ (by rw [h]; exact ht₃.symm)
  have e₃ := L.weierstrassPoint_add_of_weierstrassP_ne hw ht (Ne.symm ht₂)
  rw [add_assoc, e₂, e₃, ← add_assoc] at e₁
  exact (add_right_cancel e₁).symm
def weierstrassPointHom : ℂ →+ L.weierstrassCurve.toAffine.Point where
  toFun := L.weierstrassPoint
  map_zero' := L.weierstrassPoint_zero
  map_add' := L.weierstrassPoint_add
@[simp]
lemma weierstrassPointHom_apply (z : ℂ) : L.weierstrassPointHom z = L.weierstrassPoint z := (rfl)
lemma ker_weierstrassPointHom : L.weierstrassPointHom.ker = L.lattice.toAddSubgroup := by
  ext z
  simp
def weierstrassPointEquiv :
    (ℂ ⧸ L.lattice.toAddSubgroup) ≃+ L.weierstrassCurve.toAffine.Point :=
  QuotientAddGroup.liftEquiv _
    (fun P ↦ by simpa using L.weierstrassPoint_surjective P) L.ker_weierstrassPointHom.symm
@[simp]
lemma weierstrassPointEquiv_mk (z : ℂ) :
    L.weierstrassPointEquiv (QuotientAddGroup.mk z) = L.weierstrassPoint z := by
  exact (QuotientAddGroup.liftEquiv_mk _ _ _ z).trans (L.weierstrassPointHom_apply z)
@[simp]
lemma weierstrassPointEquiv_symm_weierstrassPoint (z : ℂ) :
    L.weierstrassPointEquiv.symm (L.weierstrassPoint z) = QuotientAddGroup.mk z := by
  rw [AddEquiv.symm_apply_eq, weierstrassPointEquiv_mk]
end PeriodPair
end
end

-- TauCeti.Algebra.QuadraticDiscriminant
section
section
theorem nonneg_of_discrim_le_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b c : R} (ha : 0 < a) (hd : discrim a b c ≤ 0) (x y : R) :
    0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  have hb : 0 ≤ 4 * a * c - b ^ 2 := by rw [discrim] at hd; linarith
  nlinarith [sq_nonneg (2 * a * x + b * y), mul_nonneg hb (sq_nonneg y)]
theorem discrim_pos_of_exists_pos_of_exists_neg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b c : R}
    (hpos : ∃ x y, 0 < a * x ^ 2 + b * x * y + c * y ^ 2)
    (hneg : ∃ x y, a * x ^ 2 + b * x * y + c * y ^ 2 < 0) : 0 < discrim a b c := by
  by_contra! hd
  obtain ⟨xp, yp, hp⟩ := hpos
  obtain ⟨xn, yn, hn⟩ := hneg
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have h := nonneg_of_discrim_le_zero (neg_pos.mpr ha)
      ((discrim_neg a b c).symm ▸ hd) xp yp
    nlinarith
  · subst a
    have hb : b = 0 := by
      rw [discrim] at hd
      nlinarith [sq_nonneg b]
    subst b
    simp only [zero_mul, zero_add] at hp hn
    rcases le_or_gt c 0 with hc | hc
    · exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg yp))
    · exact hn.not_ge (mul_nonneg hc.le (sq_nonneg yn))
  · exact hn.not_ge (nonneg_of_discrim_le_zero ha hd xn yn)
theorem pos_of_nonneg_of_discrim_lt_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b c : R} (ha : 0 ≤ a) (hd : discrim a b c < 0) : 0 < a :=
  ha.lt_of_ne' fun ha ↦ hd.not_ge <| by simp [discrim, ha, sq_nonneg]
private theorem exists_abs_two_mul_add_le {a m x₀ z : ℤ} (ha : 0 < a) (hm : 0 < m) :
    ∃ k : ℤ, |2 * a * (x₀ + m * k) + z| ≤ a * m := by
  have ham : (0 : ℚ) < 2 * (a : ℚ) * (m : ℚ) := by
    positivity
  set t : ℚ := (-(z : ℚ) - 2 * (a : ℚ) * (x₀ : ℚ)) / (2 * (a : ℚ) * (m : ℚ)) with htdef
  refine ⟨round t, ?_⟩
  have hcast : ((2 * a * (x₀ + m * round t) + z : ℤ) : ℚ)
      = 2 * (a : ℚ) * (m : ℚ) * ((round t : ℚ) - t) := by
    rw [htdef]; field_simp; push_cast; ring
  have hq : |((2 * a * (x₀ + m * round t) + z : ℤ) : ℚ)| ≤ ((a * m : ℤ) : ℚ) := by
    rw [hcast, abs_mul, abs_of_pos ham]
    push_cast
    nlinarith [abs_sub_round t, abs_nonneg ((round t : ℚ) - t), abs_sub_comm (round t : ℚ) t]
  exact_mod_cast hq
private theorem discrim_le_zero_of_pos_of_nonneg_on_progression {a b c m x₀ y : ℤ} (ha : 0 < a)
    (hm : 0 < m) (hy : a * m < |y|)
    (h : ∀ k : ℤ, 0 ≤ a * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2) :
    discrim a b c ≤ 0 := by
  by_contra! hcon
  rw [discrim] at hcon
  obtain ⟨k, hxa⟩ := exists_abs_two_mul_add_le (x₀ := x₀) (z := b * y) ha hm
  set x : ℤ := x₀ + m * k
  have hsq : (2 * a * x + b * y) ^ 2 ≤ (a * m) ^ 2 := by
    have habs := abs_le.mp hxa
    nlinarith [habs.1, habs.2]
  have ham0 : 0 < a * m := by positivity
  have hy2 : (a * m) ^ 2 < y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  have hkey : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2)
      = (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
  nlinarith [h k, hsq, hy2, hkey]
private theorem not_forall_nonneg_on_progression_of_neg {a b c m x₀ y : ℤ} (ha : a < 0)
    (hm : 0 < m) :
    ¬ ∀ k : ℤ, 0 ≤ a * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2 := fun h => by
  have hA0 : 0 ≤ |b * y| := abs_nonneg _
  have hB0 : 0 ≤ |c * y ^ 2| := abs_nonneg _
  set M : ℤ := |b * y| + |c * y ^ 2| + 1
  have hM1 : 1 ≤ M := by omega
  set k : ℤ := M + |x₀| with hk
  have hk0 : 0 ≤ k := by have := abs_nonneg x₀; omega
  set x : ℤ := x₀ + m * k with hx
  have hxM : M ≤ x := by
    have h1 : k ≤ m * k := le_mul_of_one_le_left hk0 hm
    have h2 : -|x₀| ≤ x₀ := neg_abs_le x₀
    rw [hx, hk] at *
    linarith
  have h1 : a * x ^ 2 ≤ -(x ^ 2) := by nlinarith [sq_nonneg x]
  have h2 : b * x * y ≤ |b * y| * x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self (b * y))) (by linarith : (0 : ℤ) ≤ x)]
  have h3 : c * y ^ 2 ≤ |c * y ^ 2| := le_abs_self _
  have h4 : |b * y| * x + |c * y ^ 2| + 1 ≤ x ^ 2 := by nlinarith
  linarith [h k]
private theorem eq_zero_of_forall_nonneg_on_progression_of_ne {b c m x₀ y : ℤ} (hy : y ≠ 0)
    (hm : 0 < m)
    (h : ∀ k : ℤ, 0 ≤ 0 * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2) : b = 0 := by
  by_contra hb
  set C : ℤ := b * y * x₀ + c * y ^ 2 with hC
  have hid : ∀ k : ℤ, 0 * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2
      = b * y * m * k + C := fun k => by rw [hC]; ring
  have hC0 : 0 ≤ |C| := abs_nonneg _
  have hCle : C ≤ |C| := le_abs_self _
  have hpos : 0 < (b * y * m) ^ 2 := by positivity
  have hx := h (-((|C| + 1) * (b * y * m)))
  rw [hid] at hx
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ |C| + 1)
    (by linarith : (0 : ℤ) ≤ (b * y * m) ^ 2 - 1)]
private theorem discrim_le_zero_of_nonneg_on_progression {a b c m x₀ y : ℤ} (hm : 0 < m)
    (hy : a * m < |y|)
    (h : ∀ k : ℤ, 0 ≤ a * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2) :
    discrim a b c ≤ 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact absurd h (not_forall_nonneg_on_progression_of_neg ha hm)
  · subst ha
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    rw [discrim, eq_zero_of_forall_nonneg_on_progression_of_ne hy0 hm h]
    simp
  · exact discrim_le_zero_of_pos_of_nonneg_on_progression ha hm hy h
theorem Int.discrim_le_zero_of_nonneg_of_lt_abs {a b c y : ℤ} (hy : a < |y|)
    (h : ∀ x : ℤ, 0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2) : discrim a b c ≤ 0 :=
  discrim_le_zero_of_nonneg_on_progression (x₀ := 0) one_pos (by simpa using hy)
    fun k => by simpa using h k
private theorem forall_int_nonneg_and_discrim_pos :
    (∀ x : ℤ, 0 ≤ 1 * x ^ 2 + (-1) * x * 1 + 0 * 1 ^ 2) ∧ 0 < discrim (1 : ℤ) (-1) 0 := by
  refine ⟨fun x => ?_, by norm_num [discrim]⟩
  rcases le_or_gt x 0 with hx | hx
  · nlinarith
  · nlinarith [Int.add_one_le_iff.mpr hx]
private theorem not_dvd_one_add_max_mul {d : ℤ} (hd : ¬ IsUnit d) (k : ℤ) :
    ¬ d ∣ 1 + max |d| 2 * k := by
  intro hdvd
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [zero_dvd_iff] at hdvd
    rw [abs_zero, max_eq_right (by norm_num)] at hdvd
    omega
  · have hd2 : 1 < |d| := by
      have h1 : d.natAbs ≠ 1 := fun hh => hd (Int.isUnit_iff_natAbs_eq.mpr hh)
      have h0 : d.natAbs ≠ 0 := fun hh => hd0 (Int.natAbs_eq_zero.mp hh)
      have : (1 : ℤ) < (d.natAbs : ℤ) := by
        exact_mod_cast Nat.lt_of_le_of_ne (by omega) (by omega)
      rwa [Int.abs_eq_natAbs]
    rw [max_eq_left (by omega), add_comm] at hdvd
    have hd1 : d ∣ (1 : ℤ) :=
      (dvd_add_right (((dvd_abs d d).mpr dvd_rfl).mul_right k)).mp hdvd
    exact absurd (Int.le_of_dvd one_pos ((abs_dvd d 1).mpr hd1)) (by omega)
theorem Int.discrim_le_zero_of_nonneg_of_not_dvd_of_not_dvd {a b c d : ℤ} (hd : ¬ IsUnit d)
    (h : ∀ x y : ℤ, ¬ d ∣ x → ¬ d ∣ y → 0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2) :
    discrim a b c ≤ 0 := by
  set m : ℤ := max |d| 2 with hmdef
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm0 : 0 < m := by omega
  have hdm : ∀ k : ℤ, ¬ d ∣ 1 + m * k := fun k => by rw [hmdef]; exact not_dvd_one_add_max_mul hd k
  have hA : 0 ≤ |a| := abs_nonneg a
  have haA : a ≤ |a| := le_abs_self a
  have hAm : 0 ≤ |a| * m := mul_nonneg hA hm0.le
  set y : ℤ := 1 + m * (|a| * m) with hy
  have hmm : 0 ≤ m * (|a| * m) := mul_nonneg hm0.le hAm
  have hy0 : 0 < y := by rw [hy]; linarith
  have hheight : a * m < |y| := by
    rw [abs_of_pos hy0, hy]
    have h1 : a * m ≤ |a| * m := mul_le_mul_of_nonneg_right haA hm0.le
    have h2 : |a| * m ≤ m * (|a| * m) := by nlinarith
    linarith
  have hyd : ¬ d ∣ y := hdm _
  exact discrim_le_zero_of_nonneg_on_progression hm0 hheight fun k => h _ y (hdm k) hyd
@[simp]
theorem Int.discrim_emod_four (a b c : ℤ) : discrim a b c % 4 = b % 2 := by
  rw [discrim, mul_assoc, Int.sub_mul_emod_self_left, Int.sq_emod_four]
namespace TauCeti
variable {R : Type*} [CommRing R]
theorem not_dvd_two_mul_mul_add_of_not_dvd_discrim {p a b c x : R}
    (hd : ¬ p ∣ discrim a b c) (hx : p ∣ a * (x * x) + b * x + c) : ¬ p ∣ 2 * a * x + b :=
  fun h ↦ hd <| by
    rw [show discrim a b c = (2 * a * x + b) ^ 2 - 4 * a * (a * (x * x) + b * x + c) by
      rw [discrim]; ring]
    exact dvd_sub (dvd_pow h two_ne_zero) (hx.mul_left _)
theorem not_dvd_two_mul_add_of_not_dvd_sq_add_four_mul {p b c x : R} (hd : ¬ p ∣ b ^ 2 + 4 * c)
    (hx : p ∣ x ^ 2 + b * x - c) : ¬ p ∣ 2 * x + b := by
  simpa using not_dvd_two_mul_mul_add_of_not_dvd_discrim (a := 1) (c := -c)
    (by rwa [discrim, mul_neg, sub_neg_eq_add, mul_one]) (by rwa [one_mul, ← sq, ← sub_eq_add_neg])
end TauCeti
end
end
