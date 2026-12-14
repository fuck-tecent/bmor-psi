import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Data.Int.GCD
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T43

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Separable
section
section
open WeierstrassCurve.Affine
namespace TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
@[simp]
theorem pullbackDifferential_oneSubFrobeniusIsogeny_invariantDifferential :
    (oneSubFrobeniusIsogeny W).pullbackDifferential (invariantDifferential W) =
      invariantDifferential W := by
  rw [← Hom.pullbackDifferential_ofIsogeny]
  simp
theorem isSeparable_oneSubFrobeniusIsogeny :
    Algebra.IsSeparable (oneSubFrobeniusIsogeny W).fieldPullback.fieldRange W.FunctionField :=
  (isSeparable_iff_pullbackDifferential_ne_zero _).2 (by
    rw [pullbackDifferential_oneSubFrobeniusIsogeny_invariantDifferential]
    exact invariantDifferential_ne_zero W)
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.TautologicalPoint
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
theorem tautologicalPoint_oneSubFrobeniusIsogeny :
    (oneSubFrobeniusIsogeny W).pullback.tautologicalPoint =
      genericPoint W - (frobeniusIsogeny W).pullback.tautologicalPoint := by
  rw [← Hom.tautologicalPoint_ofIsogeny, ofIsogeny_oneSubFrobeniusIsogeny]
  simp [Hom.one_def, Hom.id_def]
theorem map_tautologicalPoint_oneSubFrobeniusIsogeny {Ω : Type*} [Field Ω] [DecidableEq Ω]
    [Algebra F Ω] (σ : W.FunctionField →ₐ[F] Ω) :
    letI := Fintype.ofFinite F
    Point.map σ (oneSubFrobeniusIsogeny W).pullback.tautologicalPoint =
      Point.map σ (genericPoint W) -
        Point.map (FiniteField.frobeniusAlgHom F Ω) (Point.map σ (genericPoint W)) := by
  let _ := Fintype.ofFinite F
  rw [tautologicalPoint_oneSubFrobeniusIsogeny, map_sub, tautologicalPoint_eq_map_genericPoint,
    fieldPullback_frobeniusIsogeny, Point.map_map, Point.map_map,
    AlgHom.frobeniusAlgHom_comm]
theorem map_frobeniusAlgHom_sub_map_genericPoint_eq_self {Ω : Type*} [Field Ω] [DecidableEq Ω]
    [Algebra F Ω] (σ τ : W.FunctionField →ₐ[F] Ω)
    (h : ∀ z ∈ (oneSubFrobeniusIsogeny W).fieldPullback.fieldRange, σ z = τ z) :
    letI := Fintype.ofFinite F
    Point.map (FiniteField.frobeniusAlgHom F Ω)
        (Point.map σ (genericPoint W) - Point.map τ (genericPoint W)) =
      Point.map σ (genericPoint W) - Point.map τ (genericPoint W) := by
  let _ := Fintype.ofFinite F
  have hmem : ∀ x : W.CoordinateRing,
      (oneSubFrobeniusIsogeny W).pullback x ∈
        (oneSubFrobeniusIsogeny W).fieldPullback.fieldRange := fun x ↦
    AlgHom.mem_fieldRange.2 ⟨algebraMap W.CoordinateRing W.FunctionField x,
      (oneSubFrobeniusIsogeny W).fieldPullback_algebraMap x⟩
  have key := CoordinatePullback.map_tautologicalPoint_eq_of_apply_eq
    (oneSubFrobeniusIsogeny W).pullback σ τ (h _ (hmem _)) (h _ (hmem _))
  rw [map_tautologicalPoint_oneSubFrobeniusIsogeny,
    map_tautologicalPoint_oneSubFrobeniusIsogeny] at key
  rw [map_sub, eq_comm, ← sub_eq_zero]
  rw [← sub_eq_zero] at key
  rw [← key]
  abel
theorem exists_baseChange_eq_sub_map_genericPoint {Ω : Type*} [Field Ω] [DecidableEq Ω]
    [Algebra F Ω] [DecidableEq F] (σ τ : W.FunctionField →ₐ[F] Ω)
    (h : ∀ z ∈ (oneSubFrobeniusIsogeny W).fieldPullback.fieldRange, σ z = τ z) :
    ∃ P : (W⁄F).toAffine.Point, Point.baseChange F Ω P =
      Point.map σ (genericPoint W) - Point.map τ (genericPoint W) := by
  let _ := Fintype.ofFinite F
  exact (WeierstrassCurve.Affine.Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange
    W _).1 (map_frobeniusAlgHom_sub_map_genericPoint_eq_self W σ τ h)
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Kernel
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Finite F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]
@[simp]
theorem ker_oneSubFrobeniusIsogeny : (oneSubFrobeniusIsogeny W).ker = ⊤ := by
  refine eq_top_iff.2 fun P _ ↦ (mem_ker_iff_map_tautologicalPoint_eq _).2 ?_
  rw [tautologicalPoint_oneSubFrobeniusIsogeny, map_sub, map_translation_genericPoint,
    translatedGenericPoint_def, map_translation_tautologicalPoint_frobeniusIsogeny]
  abel
theorem card_ker_oneSubFrobeniusIsogeny :
    Nat.card (oneSubFrobeniusIsogeny W).ker = Nat.card (W⁄F).toAffine.Point := by
  rw [ker_oneSubFrobeniusIsogeny, AddSubgroup.card_top]
omit [DecidableEq F] in
theorem pointCount_le_degree_oneSubFrobeniusIsogeny :
    W.pointCount ≤ (oneSubFrobeniusIsogeny W).degree := by
  classical
  rw [WeierstrassCurve.pointCount_eq_card_point]
  exact (card_ker_oneSubFrobeniusIsogeny W).symm.trans_le (card_ker_le_degree _)
omit [DecidableEq F] in
theorem pointCount_dvd_degree_oneSubFrobeniusIsogeny :
    W.pointCount ∣ (oneSubFrobeniusIsogeny W).degree := by
  classical
  have := isSeparable_oneSubFrobeniusIsogeny W
  have h := card_ker_dvd_separableDegree (oneSubFrobeniusIsogeny W)
  rw [separableDegree_eq_degree_of_isSeparable, card_ker_oneSubFrobeniusIsogeny] at h
  rw [WeierstrassCurve.pointCount_eq_card_point]
  exact h
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
theorem card_emb_oneSubFrobeniusIsogeny_le_pointCount :
    Nat.card (Field.Emb (oneSubFrobeniusIsogeny W).fieldPullback.fieldRange W.FunctionField) ≤
      W.pointCount := by
  classical
  rw [WeierstrassCurve.pointCount_eq_card_point]
  set L := (oneSubFrobeniusIsogeny W).fieldPullback.fieldRange
  have hagree : ∀ σ τ : Field.Emb L W.FunctionField, ∀ z ∈ L,
      (σ.restrictScalars F) z = (τ.restrictScalars F) z := by
    intro σ τ z hz
    simpa using (σ.commutes ⟨z, hz⟩).trans (τ.commutes ⟨z, hz⟩).symm
  obtain ⟨σ₀⟩ : Nonempty (Field.Emb L W.FunctionField) := inferInstance
  choose f hf using fun σ : Field.Emb L W.FunctionField ↦
    exists_baseChange_eq_sub_map_genericPoint W (σ.restrictScalars F) (σ₀.restrictScalars F)
      (hagree σ σ₀)
  refine Nat.card_le_card_of_injective f fun σ τ h ↦
    AlgHom.restrictScalars_injective F
      (eq_of_baseChange_eq_sub_map_genericPoint W
        (fun σ : Field.Emb L W.FunctionField ↦ σ.restrictScalars F) (σ₀.restrictScalars F) hf h)
theorem degree_oneSubFrobeniusIsogeny_le_pointCount :
    (oneSubFrobeniusIsogeny W).degree ≤ W.pointCount := by
  have := isSeparable_oneSubFrobeniusIsogeny W
  rw [← separableDegree_eq_degree_of_isSeparable, separableDegree_def]
  exact card_emb_oneSubFrobeniusIsogeny_le_pointCount W
@[simp]
theorem degree_oneSubFrobeniusIsogeny_eq_pointCount :
    (oneSubFrobeniusIsogeny W).degree = W.pointCount :=
  le_antisymm (degree_oneSubFrobeniusIsogeny_le_pointCount W)
    (pointCount_le_degree_oneSubFrobeniusIsogeny W)
theorem card_ker_oneSubFrobeniusIsogeny_eq_degree [DecidableEq F] :
    Nat.card (oneSubFrobeniusIsogeny W).ker = (oneSubFrobeniusIsogeny W).degree := by
  rw [degree_oneSubFrobeniusIsogeny_eq_pointCount, WeierstrassCurve.pointCount_eq_card_point]
  calc
    Nat.card (oneSubFrobeniusIsogeny W).ker = Nat.card (W⁄F).toAffine.Point :=
      card_ker_oneSubFrobeniusIsogeny W
    _ = Nat.card W.Point := by rw [WeierstrassCurve.Affine.baseChange_self]
end TauCeti.Isogeny
end
end

-- TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
section
section
namespace Matrix
variable {K : Type*} [CommRing K]
@[simp]
theorem adjugate_mul_self_eq_one_iff_det_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) :
    Matrix.adjugate A * A = 1 ↔ A.det = 1 := by
  cases isEmpty_or_nonempty n with
  | inl _ =>
      constructor
      · intro _
        simp
      · intro _
        exact Subsingleton.elim _ _
  | inr _ =>
      constructor
      · intro h
        rw [Matrix.adjugate_mul] at h
        let i : n := Classical.choice (inferInstance : Nonempty n)
        have hii := congrArg (fun M : Matrix n n K ↦ M i i) h
        simpa using hii
      · intro h
        rw [Matrix.adjugate_mul, h, one_smul]
theorem adjugate_eq_det_smul_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n K} (h : A * B = 1) : A.adjugate = A.det • B := by
  rw [← Matrix.mul_one A.adjugate, ← h, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul]
theorem det_smul_eq_zero_of_sum_smul_eq_zero {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module K M] (A : Matrix ι ι K) {v : ι → M}
    (hv : ∀ i, ∑ j, A i j • v j = 0) (k : ι) : A.det • v k = 0 := by
  calc A.det • v k = ∑ j, (A.adjugate * A) k j • v j := by
        simp [adjugate_mul, Matrix.smul_apply, Matrix.one_apply, ite_smul]
    _ = ∑ i, A.adjugate k i • ∑ j, A i j • v j := by
        simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [hv]
theorem mul_eq_smul_one_comm {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n K} {c : K}
    (hc : c ∈ nonZeroDivisors K) : A * B = c • 1 ↔ B * A = c • 1 := by
  suffices key : ∀ A B : Matrix n n K, A * B = c • 1 → B * A = c • 1 from ⟨key A B, key B A⟩
  intro A B h
  have hdet : A.det ∈ nonZeroDivisors K := by
    have := congrArg det h
    rw [det_mul, det_smul, det_one, mul_one] at this
    exact (mul_mem_nonZeroDivisors.mp (this ▸ pow_mem hc _)).1
  refine (isRegular_of_isLeftRegular_det
    (isRegular_iff_mem_nonZeroDivisors.mpr hdet).left).left ?_
  change A * (B * A) = A * (c • 1)
  rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem sum_det_updateRow_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n K) : ∑ i, (A.updateRow i (B i)).det = (adjugate A * B).trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, trace,
    diag_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_comm
theorem sum_det_updateCol_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n K) : ∑ j, (A.updateCol j fun i ↦ B i j).det = (adjugate A * B).trace := by
  simp only [← cramer_apply, cramer_eq_adjugate_mulVec, trace, diag_apply, Matrix.mul_apply, mulVec,
    dotProduct]
end Matrix
end
end

-- TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
section
section
namespace Matrix
variable {K : Type*} [CommRing K]
@[simp]
theorem adjugate_fin_two_eq_trace_smul_one_sub (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix.adjugate A = Matrix.trace A • 1 - A := by
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
noncomputable def adjugateFinTwoLinearMap :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
  (Matrix.traceLinearMap (Fin 2) K K).smulRight (1 : Matrix (Fin 2) (Fin 2) K) -
    LinearMap.id
@[simp] theorem adjugateFinTwoLinearMap_apply (A : Matrix (Fin 2) (Fin 2) K) :
    adjugateFinTwoLinearMap A = Matrix.adjugate A := by
  simp [adjugateFinTwoLinearMap, adjugate_fin_two_eq_trace_smul_one_sub]
noncomputable def starAdjugateFinTwoAlgHom :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := star (Matrix.adjugate A)
  map_zero' := by
    rw [← Matrix.adjugateFinTwoLinearMap_apply, map_zero, star_zero]
  map_add' A B := by
    rw [← Matrix.adjugateFinTwoLinearMap_apply, map_add,
      Matrix.adjugateFinTwoLinearMap_apply, Matrix.adjugateFinTwoLinearMap_apply, star_add]
  map_one' := by simp
  map_mul' A B := by simp [Matrix.adjugate_mul_distrib, star_mul]
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one] <;> ring
theorem starAdjugateFinTwoAlgHom_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    starAdjugateFinTwoAlgHom A = star (Matrix.adjugate A) := by rfl
private theorem map_single_eq_neg_of_ne {R : Type*} [NonAssocRing R]
    (f : Matrix (Fin 2) (Fin 2) R → Matrix (Fin 2) (Fin 2) R)
    (hmul : ∀ A B, f (A * B) = f B * f A)
    (hscalar : ∀ A, ∃ r : R, A + f A = r • 1)
    (i j : Fin 2) (hij : i ≠ j) :
    f (Matrix.single i j 1) = -(Matrix.single i j 1) := by
  obtain ⟨r, hr⟩ := hscalar (Matrix.single i j 1)
  obtain ⟨s, hs⟩ := hscalar (Matrix.single j i 1)
  obtain ⟨t, ht⟩ := hscalar (Matrix.single i i 1)
  have hf := eq_sub_of_add_eq' hr
  have hg := eq_sub_of_add_eq' hs
  have hd := eq_sub_of_add_eq' ht
  have hp := hmul (Matrix.single i j 1) (Matrix.single j i 1)
  simp only [single_mul_single_same, mul_one] at hp
  rw [hf, hg, hd] at hp
  have hr0 : r = 0 := by
    have h := congrArg (fun A => A j i) hp
    simpa [sub_mul, mul_sub, smul_one_eq_diagonal, hij, Ne.symm hij] using h
  simp [hf, hr0, smul_one_eq_diagonal]
theorem eq_adjugate_of_antimultiplicative_of_exists_add_eq_smul_one
    (f : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K)
    (hmul : ∀ A B, f (A * B) = f B * f A)
    (hscalar : ∀ A, ∃ r : K, A + f A = r • 1)
    (A : Matrix (Fin 2) (Fin 2) K) : f A = adjugate A := by
  obtain ⟨r, hr⟩ := hscalar A
  have hf := eq_sub_of_add_eq' hr
  obtain ⟨s, hs⟩ := hscalar (A * Matrix.single 0 1 1)
  have hp := hmul A (Matrix.single 0 1 1)
  rw [map_single_eq_neg_of_ne f hmul hscalar 0 1 (by decide),
    eq_sub_of_add_eq' hs, hf] at hp
  have h : -A 0 0 = -r + A 1 1 := by
    simpa [neg_mul, mul_sub] using congrArg (fun B => B 0 1) hp
  have hr : r = trace A := by
    rw [trace_fin_two]
    apply neg_injective
    simpa [neg_add, sub_eq_add_neg, add_assoc, add_comm] using
      (congrArg (· - A 1 1) h).symm
  rw [hf, hr, adjugate_fin_two_eq_trace_smul_one_sub]
theorem eq_adjugate_prod_of_antimultiplicative_of_exists_add_eq_smul_one
    (f : (Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K) →+
      Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K)
    (hmul : ∀ A B, f (A * B) = f B * f A)
    (hscalar : ∀ A, ∃ r s : K, A + f A = (r • 1, s • 1))
    (A : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K) :
    f A = (adjugate A.1, adjugate A.2) := by
  have hfirst (B : Matrix (Fin 2) (Fin 2) K) : (f (B, 0)).1 = adjugate B := by
    apply eq_adjugate_of_antimultiplicative_of_exists_add_eq_smul_one
      (fun C => (f (C, 0)).1)
    · intro C D
      simpa only [Prod.mk_mul_mk, zero_mul, Prod.fst_mul] using
        congrArg Prod.fst (hmul (C, 0) (D, 0))
    · intro C
      obtain ⟨r, s, h⟩ := hscalar (C, 0)
      exact ⟨r, congrArg Prod.fst h⟩
  have hsecond (B : Matrix (Fin 2) (Fin 2) K) : (f (0, B)).2 = adjugate B := by
    apply eq_adjugate_of_antimultiplicative_of_exists_add_eq_smul_one
      (fun C => (f (0, C)).2)
    · intro C D
      simpa only [Prod.mk_mul_mk, zero_mul, Prod.snd_mul] using
        congrArg Prod.snd (hmul (0, C) (0, D))
    · intro C
      obtain ⟨r, s, h⟩ := hscalar (0, C)
      exact ⟨s, congrArg Prod.snd h⟩
  have hzero1 (B : Matrix (Fin 2) (Fin 2) K) : (f (0, B)).1 = 0 := by
    have h := congrArg Prod.fst (hmul (1, 0) (0, B))
    simpa [Prod.mk_mul_mk, ← Prod.zero_eq_mk, hfirst] using h.symm
  have hzero2 (B : Matrix (Fin 2) (Fin 2) K) : (f (B, 0)).2 = 0 := by
    have h := congrArg Prod.snd (hmul (0, 1) (B, 0))
    simpa [Prod.mk_mul_mk, ← Prod.zero_eq_mk, hsecond] using h.symm
  have h := f.map_add (A.1, 0) (0, A.2)
  simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] at h
  rw [h]
  exact Prod.ext (by simp [hfirst, hzero1]) (by simp [hsecond, hzero2])
end Matrix
end
end

-- TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
section
section
namespace Matrix
section CommRing
variable {R : Type*} [CommRing R]
theorem sq_eq_trace_smul_sub_det_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 = A.trace • A - A.det • 1 := by
  have h := A.mul_adjugate
  rw [adjugate_fin_two_eq_trace_smul_one_sub, mul_sub, Matrix.mul_smul, mul_one] at h
  rw [sq, ← h, sub_sub_cancel]
theorem pow_add_two_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    A ^ (n + 2) = A.trace • A ^ (n + 1) - A.det • A ^ n := by
  rw [pow_add, sq_eq_trace_smul_sub_det_smul_one_fin_two, mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, mul_one, pow_succ]
theorem trace_pow_add_two_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    (A ^ (n + 2)).trace = A.trace * (A ^ (n + 1)).trace - A.det * (A ^ n).trace := by
  rw [pow_add_two_fin_two, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
theorem exists_pow_eq_smul_sub_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    ∃ a b : R, A ^ n = a • A - b • 1 := by
  induction n with
  | zero => exact ⟨0, -1, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨a * A.trace - b, a * A.det, ?_⟩
    rw [pow_succ, h, sub_mul, smul_mul_assoc, ← sq, sq_eq_trace_smul_sub_det_smul_one_fin_two,
      smul_mul_assoc, one_mul]
    module
theorem discr_smul_sub_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) (a b : R) :
    (a • A - b • 1).discr = a ^ 2 * A.discr := by
  simp only [discr_fin_two, TauCeti.Matrix.det_smul_sub_smul_one_fin_two, trace_sub, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring
theorem exists_discr_pow_eq_sq_mul_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    ∃ a : R, (A ^ n).discr = a ^ 2 * A.discr := by
  obtain ⟨a, b, h⟩ := exists_pow_eq_smul_sub_smul_one_fin_two A n
  exact ⟨a, by rw [h, discr_smul_sub_smul_one_fin_two]⟩
end CommRing
section Ordered
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
theorem two_lt_trace_pow {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) (htr : 2 < A.trace)
    {n : ℕ} (hn : n ≠ 0) : 2 < (A ^ n).trace := by
  have key (m : ℕ) : 2 ≤ (A ^ m).trace ∧ (A ^ m).trace < (A ^ (m + 1)).trace := by
    induction m with
    | zero => simpa using htr
    | succ m ih =>
      refine ⟨ih.1.trans ih.2.le, ?_⟩
      rw [trace_pow_add_two_fin_two, hdet, one_mul]
      nlinarith [ih.1, ih.2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (key m).1.trans_lt (key m).2
theorem two_lt_abs_trace_pow {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : 2 < |A.trace|) {n : ℕ} (hn : n ≠ 0) : 2 < |(A ^ n).trace| := by
  rcases lt_abs.mp htr with h | h
  · exact (two_lt_trace_pow hdet h hn).trans_le (le_abs_self _)
  ·
    have h' := two_lt_trace_pow (A := -A) (by simp [det_neg, hdet]) (by simpa using h) hn
    rcases n.even_or_odd with hn' | hn'
    · rw [hn'.neg_pow] at h'
      exact h'.trans_le (le_abs_self _)
    · rw [hn'.neg_pow, trace_neg] at h'
      exact h'.trans_le (neg_le_abs _)
theorem isHyperbolic_iff_two_lt_abs_trace {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) :
    A.IsHyperbolic ↔ 2 < |A.trace| := by
  rw [IsHyperbolic, discr_fin_two, hdet, mul_one, sub_pos, show (4 : R) = 2 ^ 2 by norm_num,
    sq_lt_sq, abs_two]
theorem isElliptic_iff_abs_trace_lt_two {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) :
    A.IsElliptic ↔ |A.trace| < 2 := by
  rw [IsElliptic, discr_fin_two, hdet, mul_one, sub_neg, show (4 : R) = 2 ^ 2 by norm_num,
    sq_lt_sq, abs_two]
theorem abs_trace_pow_le_two {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : |A.trace| ≤ 2) (n : ℕ) : |(A ^ n).trace| ≤ 2 := by
  obtain ⟨a, ha⟩ := exists_discr_pow_eq_sq_mul_fin_two A n
  rw [discr_fin_two, discr_fin_two, det_pow, hdet, one_pow] at ha
  have hA : A.trace ^ 2 ≤ 2 ^ 2 := sq_le_sq.2 (by rwa [abs_two])
  have hle : (A ^ n).trace ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg a]
  simpa using sq_le_sq.1 hle
theorem det_one_sub_pow_neg_of_two_lt_trace {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : 2 < A.trace) {n : ℕ} (hn : n ≠ 0) : (1 - A ^ n).det < 0 := by
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  linarith [two_lt_trace_pow hdet htr hn]
theorem det_one_sub_pow_neg_of_trace_lt_neg_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : A.trace < -2) {n : ℕ} (hn : Even n) (hn₀ : n ≠ 0) :
    (1 - A ^ n).det < 0 := by
  rw [← hn.neg_pow]
  exact det_one_sub_pow_neg_of_two_lt_trace (by simp [det_neg, hdet])
    (by rw [trace_neg]; linarith) hn₀
theorem det_one_sub_pow_pos_of_trace_lt_neg_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : A.trace < -2) {n : ℕ} (hn : Odd n) : 0 < (1 - A ^ n).det := by
  have h := two_lt_trace_pow (A := -A) (by simp [det_neg, hdet]) (by rw [trace_neg]; linarith)
    (n := n) (by rintro rfl; simp at hn)
  rw [hn.neg_pow, trace_neg] at h
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  linarith
theorem det_one_sub_pow_nonneg_of_abs_trace_le_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : |A.trace| ≤ 2) (n : ℕ) : 0 ≤ (1 - A ^ n).det := by
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  linarith [(abs_le.1 (abs_trace_pow_le_two hdet htr n)).2]
end Ordered
open scoped commutatorElement MatrixGroups in
theorem SpecialLinearGroup.trace_commutatorElement_fin_two {R : Type*} [CommRing R]
    (A B : SL(2, R)) :
    ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 + (B : Matrix (Fin 2) (Fin 2) R).trace ^ 2 +
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ^ 2 -
        (A : Matrix (Fin 2) (Fin 2) R).trace * (B : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace - 2 := by
  have hA := A.det_coe
  have hB := B.det_coe
  rw [det_fin_two] at hA hB
  simp only [commutatorElement_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    adjugate_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linear_combination ((B 0 0 + B 1 1) ^ 2 - 2) * hA +
    (A 0 0 ^ 2 + 2 * A 0 1 * A 1 0 + A 1 1 ^ 2) * hB
open scoped commutatorElement MatrixGroups in
theorem SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two {R : Type*} [CommRing R]
    (A B : SL(2, R)) :
    ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace - 2 =
      -((A : Matrix (Fin 2) (Fin 2) R) * B - B * A).det := by
  have hA := A.det_coe
  have hB := B.det_coe
  rw [det_fin_two] at hA hB
  simp only [commutatorElement_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    adjugate_fin_two, trace_fin_two, det_fin_two, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linear_combination 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * hB + 2 * hA
end Matrix
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
section
private theorem transportOneAt1075 {M N H : Type*} [One M] [One N] [FunLike H M N] [OneHomClass H M N]
    (f : H) : f 1 = 1 := map_one f
private theorem transportSubAt1075 {M N H : Type*} [FunLike H M N] [AddGroup M] [SubtractionMonoid N]
    [AddMonoidHomClass H M N] (f : H) (a b : M) : f (a-b) = f a - f b := map_sub f a b
private theorem transportPowAt1075 {M N H : Type*} [FunLike H M N] [Monoid M] [Monoid N]
    [MonoidHomClass H M N] (f : H) (a : M) (n : ℕ) : f (a ^ n) = f a ^ n := map_pow f a n
section
open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]
noncomputable def frobeniusPowTrace (n : ℕ) : ℤ :=
  (Nat.card F : ℤ) ^ n + 1 - (1 - Hom.ofIsogeny (frobeniusIsogeny W) ^ n).degree
theorem frobeniusPowTrace_def (n : ℕ) :
    W.frobeniusPowTrace n =
      (Nat.card F : ℤ) ^ n + 1 - (1 - Hom.ofIsogeny (frobeniusIsogeny W) ^ n).degree :=
  (rfl)
@[simp]
theorem frobeniusPowTrace_zero : W.frobeniusPowTrace 0 = 2 := by
  rw [frobeniusPowTrace_def, pow_zero, pow_zero, sub_self, Hom.degree_zero]
  norm_num
@[simp]
theorem frobeniusPowTrace_one : W.frobeniusPowTrace 1 = W.frobeniusTrace := by
  rw [frobeniusPowTrace_def, pow_one, pow_one, ← ofIsogeny_oneSubFrobeniusIsogeny,
    Hom.degree_ofIsogeny, degree_oneSubFrobeniusIsogeny_eq_pointCount, frobeniusTrace_def]
theorem frobeniusPowTrace_eq_degree_baseChange (K : Type*) [Field K] [Algebra F K] (n : ℕ) :
    W.frobeniusPowTrace n = (Nat.card F : ℤ) ^ n + 1 -
      (1 - Hom.ofIsogeny (baseChangeFrobenius K W) ^ n).degree := by
  rw [frobeniusPowTrace_def, ← Hom.degree_map _ (algebraMap F K), Hom.map_sub, Hom.map_one,
    Hom.map_pow, Hom.ofIsogeny_map, ← baseChangeFrobenius_def]
  rfl
theorem frobeniusPowTrace_finrank (E : Type*) [Field E] [Finite E] [Algebra F E] :
    W.frobeniusPowTrace (Module.finrank F E) = (W⁄E).frobeniusTrace := by
  rw [frobeniusPowTrace_eq_degree_baseChange W (AlgebraicClosure E),
    Hom.degree_one_sub_pow_ofIsogeny_baseChangeFrobenius_eq_pointCount (E := E) W,
    frobeniusTrace_def, Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.cast_pow]
end WeierstrassCurve
namespace TauCeti.Isogeny.Hom
variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] [IsSepClosed K]
  [DecidableEq K] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
  {N : ℕ} [NeZero N]
private theorem trace_toMatrix_pow_eq_frobeniusPowTrace (hN : (N : K) ≠ 0)
    (b : Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy (W⁄K).toAffine.Point (N : ℤ)))
    (n : ℕ) :
    (LinearMap.toMatrix b b ((ofIsogeny (baseChangeFrobenius K W)).torsionLinearMap N) ^ n).trace =
      W.frobeniusPowTrace n := by
  set π := ofIsogeny (baseChangeFrobenius K W)
  set M := LinearMap.toMatrix b b (π.torsionLinearMap N)
  have hdet : (M ^ n).det = (Nat.card F : ZMod N) ^ n := by
    rw [Matrix.det_pow, LinearMap.det_toMatrix,
      det_torsionLinearMap_ofIsogeny_baseChangeFrobenius W hN]
  have hdetOneSub : (1 - M ^ n).det = ((1 - π ^ n).degree : ZMod N) := by
    have hM : 1 - M ^ n = LinearMap.toMatrix b b ((1 - π ^ n).torsionLinearMap N) := by
      rw [← torsionRepresentation_apply, transportSubAt1075, transportOneAt1075, transportPowAt1075,
        torsionRepresentation_apply, transportSubAt1075, LinearMap.toMatrix_one,
        ← LinearMap.toMatrix_pow]
    rw [hM, LinearMap.det_toMatrix, det_torsionLinearMap hN]
  have h := Matrix.det_one_sub_fin_two (M ^ n)
  rw [hdetOneSub, hdet] at h
  rw [W.frobeniusPowTrace_eq_degree_baseChange K]
  push_cast
  linear_combination h
theorem trace_torsionLinearMap_pow_ofIsogeny_baseChangeFrobenius (hN : (N : K) ≠ 0) (n : ℕ) :
    LinearMap.trace (ZMod N) _
        ((ofIsogeny (baseChangeFrobenius K W) ^ n).torsionLinearMap N) =
      W.frobeniusPowTrace n := by
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy (W⁄K) N hN
  rw [LinearMap.trace_eq_matrix_trace (ZMod N) b, ← torsionRepresentation_apply, transportPowAt1075,
    torsionRepresentation_apply, ← LinearMap.toMatrix_pow,
    trace_toMatrix_pow_eq_frobeniusPowTrace W hN]
end TauCeti.Isogeny.Hom
namespace WeierstrassCurve
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]
theorem frobeniusPowTrace_add_two (n : ℕ) :
    W.frobeniusPowTrace (n + 2) =
      W.frobeniusTrace * W.frobeniusPowTrace (n + 1) - Nat.card F * W.frobeniusPowTrace n := by
  classical
  set X := W.frobeniusPowTrace (n + 2) -
    (W.frobeniusTrace * W.frobeniusPowTrace (n + 1) - Nat.card F * W.frobeniusPowTrace n)
  suffices hX : X = 0 from sub_eq_zero.mp hX
  set N := Nat.card F * X.natAbs + 1
  let K := AlgebraicClosure F
  have hq : (Nat.card F : K) = 0 := by
    cases nonempty_fintype F
    rw [Nat.card_eq_fintype_card, ← map_natCast (algebraMap F K), FiniteField.cast_card_eq_zero,
      map_zero]
  have hN : (N : K) ≠ 0 := by
    rw [Nat.cast_add, Nat.cast_mul, hq, zero_mul, zero_add, Nat.cast_one]
    exact one_ne_zero
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy (W⁄K) N hN
  set M := LinearMap.toMatrix b b
    ((Hom.ofIsogeny (baseChangeFrobenius K W)).torsionLinearMap N)
  have ht (m : ℕ) : (W.frobeniusPowTrace m : ZMod N) = (M ^ m).trace :=
    (Hom.trace_toMatrix_pow_eq_frobeniusPowTrace W hN b m).symm
  have htr : M.trace = W.frobeniusTrace := by
    rw [← pow_one M, ← ht, frobeniusPowTrace_one]
  have hdet : M.det = Nat.card F := by
    rw [LinearMap.det_toMatrix, Hom.det_torsionLinearMap_ofIsogeny_baseChangeFrobenius W hN]
  have hXN : (X : ZMod N) = 0 := by
    have h := Matrix.trace_pow_add_two_fin_two M n
    rw [← ht, ← ht, ← ht, htr, hdet] at h
    simp only [X]
    push_cast
    linear_combination h
  refine Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd X N).mp hXN) ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ Nat.card_pos)
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
section
section
namespace TauCeti
open WeierstrassCurve
section CommRing
variable {R : Type*} [CommRing R]
def freyCurve (A B : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := B - A
  a₃ := 0
  a₄ := -(A * B)
  a₆ := 0
variable (A B : R)
@[simp] theorem freyCurve_a₁ : (freyCurve A B).a₁ = 0 := (rfl)
@[simp] theorem freyCurve_a₂ : (freyCurve A B).a₂ = B - A := (rfl)
@[simp] theorem freyCurve_a₃ : (freyCurve A B).a₃ = 0 := (rfl)
@[simp] theorem freyCurve_a₄ : (freyCurve A B).a₄ = -(A * B) := (rfl)
@[simp] theorem freyCurve_a₆ : (freyCurve A B).a₆ = 0 := (rfl)
@[simp]
theorem freyCurve_b₂ : (freyCurve A B).b₂ = 4 * (B - A) := by
  simp [b₂]
@[simp]
theorem freyCurve_b₄ : (freyCurve A B).b₄ = -2 * A * B := by
  simp [b₄]
  ring
@[simp]
theorem freyCurve_b₆ : (freyCurve A B).b₆ = 0 := by
  simp [b₆]
@[simp]
theorem freyCurve_b₈ : (freyCurve A B).b₈ = -(A ^ 2 * B ^ 2) := by
  simp [b₈]
  ring
@[simp]
theorem freyCurve_c₄ : (freyCurve A B).c₄ = 16 * (A ^ 2 + A * B + B ^ 2) := by
  simp [c₄]
  ring
@[simp]
theorem freyCurve_c₆ : (freyCurve A B).c₆ = -32 * (B - A) * (2 * A + B) * (A + 2 * B) := by
  simp [c₆]
  ring
@[simp]
theorem freyCurve_Δ : (freyCurve A B).Δ = 16 * A ^ 2 * B ^ 2 * (A + B) ^ 2 := by
  simp [Δ]
  ring
theorem freyCurve_Δ_eq_mul_sq : (freyCurve A B).Δ = 16 * (A * B * (A + B)) ^ 2 := by
  rw [freyCurve_Δ]
  ring
@[simp]
theorem map_freyCurve {S : Type*} [CommRing S] (f : R →+* S) :
    (freyCurve A B).map f = freyCurve (f A) (f B) := by
  ext <;> simp
theorem isElliptic_freyCurve_iff :
    (freyCurve A B).IsElliptic ↔ IsUnit (2 : R) ∧ IsUnit A ∧ IsUnit B ∧ IsUnit (A + B) := by
  rw [isElliptic_iff, freyCurve_Δ, show (16 : R) = 2 ^ 4 by norm_num]
  simp only [IsUnit.mul_iff, isUnit_pow_iff (by norm_num : (4 : ℕ) ≠ 0),
    isUnit_pow_iff (by norm_num : (2 : ℕ) ≠ 0), and_assoc]
end CommRing
section Field
variable {F : Type*} [Field F]
theorem isElliptic_freyCurve_iff_ne_zero (h2 : (2 : F) ≠ 0) (A B : F) :
    (freyCurve A B).IsElliptic ↔ A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 := by
  simp [isElliptic_freyCurve_iff, h2]
@[simp]
theorem freyCurve_j (A B : F) [(freyCurve A B).IsElliptic] :
    (freyCurve A B).j = 256 * (A ^ 2 + A * B + B ^ 2) ^ 3 / (A ^ 2 * B ^ 2 * (A + B) ^ 2) := by
  obtain ⟨h2, hA, hB, hAB⟩ := (isElliptic_freyCurve_iff A B).mp ‹_›
  have := h2.ne_zero
  have := hA.ne_zero
  have := hB.ne_zero
  have := hAB.ne_zero
  rw [j_eq, freyCurve_Δ, freyCurve_c₄]
  field_simp
  ring
end Field
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
section
section
open WeierstrassCurve
namespace TauCeti.Isogeny
section FiniteField
variable {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]
theorem degree_one_sub_frobenius_pow_eq (φ : Isogeny W₁ W₂) (n : ℕ) :
    (1 - Hom.ofIsogeny (frobeniusIsogeny W₁) ^ n).degree =
      (1 - Hom.ofIsogeny (frobeniusIsogeny W₂) ^ n).degree := by
  have h := congrArg Hom.degree <| show
      (1 - Hom.ofIsogeny (frobeniusIsogeny W₂) ^ n).comp (Hom.ofIsogeny φ) =
        (Hom.ofIsogeny φ).comp (1 - Hom.ofIsogeny (frobeniusIsogeny W₁) ^ n) by
    rw [Hom.sub_comp, Hom.comp_sub, Hom.frobenius_pow_comp, Hom.one_def, Hom.one_def,
      Hom.id_comp, Hom.comp_id]
  rw [Hom.degree_comp, Hom.degree_comp, Hom.degree_ofIsogeny, mul_comm] at h
  exact (Nat.eq_of_mul_eq_mul_left φ.degree_pos h).symm
theorem pointCount_eq (φ : Isogeny W₁ W₂) : W₁.pointCount = W₂.pointCount := by
  simpa only [pow_one, ← ofIsogeny_oneSubFrobeniusIsogeny, Hom.degree_ofIsogeny,
    degree_oneSubFrobeniusIsogeny_eq_pointCount] using φ.degree_one_sub_frobenius_pow_eq 1
theorem frobeniusTrace_eq (φ : Isogeny W₁ W₂) : W₁.frobeniusTrace = W₂.frobeniusTrace := by
  rw [frobeniusTrace_def, frobeniusTrace_def, φ.pointCount_eq]
end FiniteField
end TauCeti.Isogeny
end
end
