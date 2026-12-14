import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.End
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Ring.Parity
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Localization.Integer
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T30

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
omit [DecidableEq F] in
theorem zsmul_map_sub_map_genericPoint_eq_zero {Ω : Type*} [Field Ω] [DecidableEq Ω]
    [Algebra F Ω] {n : ℤ} (hn : psiFunctionField W n ≠ 0)
    (σ τ : W.FunctionField →ₐ[F] Ω)
    (h : ∀ z ∈ (mulByIntIsogeny W hn).fieldPullback.fieldRange, σ z = τ z) :
    n • (Point.map σ (genericPoint W) - Point.map τ (genericPoint W)) = 0 := by
  have hmem : ∀ x : W.CoordinateRing,
      (mulByIntIsogeny W hn).pullback x ∈ (mulByIntIsogeny W hn).fieldPullback.fieldRange := fun x ↦
    AlgHom.mem_fieldRange.2 ⟨algebraMap W.CoordinateRing W.FunctionField x,
      (mulByIntIsogeny W hn).fieldPullback_algebraMap x⟩
  have key := CoordinatePullback.map_tautologicalPoint_eq_of_apply_eq
    (mulByIntIsogeny W hn).pullback σ τ (h _ (hmem _)) (h _ (hmem _))
  rw [mulByIntIsogeny_pullback, tautologicalPoint_mulByIntPullback, map_zsmul, map_zsmul] at key
  rw [zsmul_sub, key, sub_self]
omit [DecidableEq F] [W.IsElliptic] in
private theorem ne_zero_of_psiFunctionField_ne_zero {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    n ≠ 0 := by
  rintro rfl
  exact hn (by simp [psiFunctionField_def, WeierstrassCurve.ψ_zero])
private theorem mem_range_baseChange_sub_map_genericPoint_mulByInt
    {Ω : Type*} [Field Ω] [DecidableEq Ω] [Algebra F Ω] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0)
    (hrat : ∀ P : (W.baseChange Ω).toAffine.Point, n • P = 0 →
      P ∈ Set.range (Point.baseChange (W' := W) F Ω))
    (σ τ : W.FunctionField →ₐ[F] Ω)
    (h : ∀ z ∈ (mulByIntIsogeny W hn).fieldPullback.fieldRange, σ z = τ z) :
    Point.map σ (genericPoint W) - Point.map τ (genericPoint W) ∈
      Set.range (Point.baseChange (W' := W) F Ω) :=
  hrat _ (zsmul_map_sub_map_genericPoint_eq_zero W hn σ τ h)
open scoped Classical in
private theorem card_emb_mulByIntIsogeny_le_card_ker {n : ℤ}
    (hn : psiFunctionField W n ≠ 0)
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point, n • P = 0 →
      P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField))) :
    Nat.card (Field.Emb (mulByIntIsogeny W hn).fieldPullback.fieldRange W.FunctionField) ≤
      Nat.card (mulByIntIsogeny W hn).ker := by
  classical
  set L := (mulByIntIsogeny W hn).fieldPullback.fieldRange
  have hagree : ∀ σ τ : Field.Emb L W.FunctionField, ∀ z ∈ L,
      (σ.restrictScalars F) z = (τ.restrictScalars F) z := by
    intro σ τ z hz
    simpa using (σ.commutes ⟨z, hz⟩).trans (τ.commutes ⟨z, hz⟩).symm
  obtain ⟨σ₀⟩ : Nonempty (Field.Emb L W.FunctionField) := inferInstance
  choose f hf using fun σ : Field.Emb L W.FunctionField ↦
    mem_range_baseChange_sub_map_genericPoint_mulByInt W hn hrat (σ.restrictScalars F)
      (σ₀.restrictScalars F) (hagree σ σ₀)
  have hker : ∀ σ : Field.Emb L W.FunctionField, f σ ∈ (mulByIntIsogeny W hn).ker := by
    intro σ
    refine (mem_ker_mulByIntIsogeny_iff W hn).2 ?_
    have hz : (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)) (n • f σ) = 0 := by
      rw [map_zsmul, hf σ]
      exact zsmul_map_sub_map_genericPoint_eq_zero W hn _ _ (hagree σ σ₀)
    exact Point.map_injective (W' := W) (f := Algebra.ofId F (AlgebraicClosure W.FunctionField))
      (hz.trans (map_zero _).symm)
  refine Nat.card_le_card_of_injective (fun σ ↦ (⟨f σ, hker σ⟩ : (mulByIntIsogeny W hn).ker)) ?_
  intro σ τ hst
  exact AlgHom.restrictScalars_injective F
    (eq_of_baseChange_eq_sub_map_genericPoint W (fun σ : Field.Emb L W.FunctionField ↦
      σ.restrictScalars F) (σ₀.restrictScalars F) hf (congrArg Subtype.val hst))
open scoped Classical in
theorem card_ker_mulByIntIsogeny_of_torsion_rational {n : ℤ} {hn : psiFunctionField W n ≠ 0}
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point, n • P = 0 →
      P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)))
    (hchar : (n : F) ≠ 0) :
    Nat.card (mulByIntIsogeny W hn).ker = n.natAbs ^ 2 := by
  have hge : (mulByIntIsogeny W hn).separableDegree ≤ Nat.card (mulByIntIsogeny W hn).ker := by
    rw [separableDegree_def, Field.finSepDegree]
    exact card_emb_mulByIntIsogeny_le_card_ker W hn hrat
  have hle := card_ker_le_separableDegree (mulByIntIsogeny W hn)
  have := le_antisymm hle hge
  rw [this, separableDegree_mulByIntIsogeny W hchar]
open scoped Classical in
theorem card_ker_mulByIntIsogeny_of_isAlgClosed [IsAlgClosed F] {n : ℤ}
    {hn : psiFunctionField W n ≠ 0} (hchar : (n : F) ≠ 0) :
    Nat.card (mulByIntIsogeny W hn).ker = n.natAbs ^ 2 :=
  card_ker_mulByIntIsogeny_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isAlgClosed
      (ne_zero_of_psiFunctionField_ne_zero W hn) hP) hchar
end TauCeti.Isogeny
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
open scoped Classical in
theorem natCard_torsionBy_of_torsion_rational {n : ℤ}
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point,
      n • P = 0 →
        P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)))
    (hchar : (n : F) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) = n.natAbs ^ 2 := by
  rw [← TauCeti.Isogeny.ker_mulByIntIsogeny_eq_torsionBy W
      (TauCeti.Isogeny.psiFunctionField_ne_zero W hchar),
    TauCeti.Isogeny.card_ker_mulByIntIsogeny_of_torsion_rational W hrat hchar]
open scoped Classical in
theorem finite_torsionBy {n : ℤ} (hn : n ≠ 0) :
    Finite (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) := by
  rw [← TauCeti.Isogeny.ker_mulByIntIsogeny_eq_torsionBy W
    (TauCeti.Isogeny.psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero hn)]
  infer_instance
end WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
theorem finite_torsionBy [DecidableEq K] {n : ℤ} (hn : n ≠ 0) :
    Finite (AddSubgroup.torsionBy W.toAffine.Point n) := by
  have h := W.toAffine.finite_torsionBy hn
  rwa [Affine.baseChange_self] at h
end WeierstrassCurve
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
open scoped Classical in
theorem card_ker_mulByPrimeIsogeny_of_torsion_rational {l : ℕ} [hl : Fact l.Prime]
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point,
      (l : ℤ) • P = 0 →
        P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)))
    (hchar : (l : F) ≠ 0) :
    Nat.card (mulByPrimeIsogeny W l).ker = l ^ 2 := by
  rw [card_ker_mulByIntIsogeny_of_torsion_rational W hrat (by simpa using hchar),
    Int.natAbs_natCast]
end TauCeti.Isogeny
end
end

-- TauCeti.GroupTheory.Coset.Fiber
section
section
def AddMonoidHom.subtypeFiberEquivKer {G H : Type*} [AddGroup G] [AddZeroClass H]
    (f : G →+ H) {b : H} {a : G} (ha : f a = b) : {x : G // f x = b} ≃ f.ker where
  toFun x := ⟨-a + x, by
    rw [AddMonoidHom.mem_ker, map_add, x.2, ← ha, ← map_add, neg_add_cancel, map_zero]⟩
  invFun t := ⟨a + t, by rw [map_add, AddMonoidHom.mem_ker.mp t.2, add_zero, ha]⟩
  left_inv _ := Subtype.ext (add_neg_cancel_left a _)
  right_inv _ := Subtype.ext (neg_add_cancel_left a _)
theorem AddMonoidHom.card_fiber_eq_card_ker {G H : Type*} [AddGroup G] [AddZeroClass H]
    (f : G →+ H) {b : H} {a : G} (ha : f a = b) :
    Nat.card {x : G // f x = b} = Nat.card f.ker :=
  Nat.card_congr (f.subtypeFiberEquivKer ha)
namespace TauCeti
theorem card_zsmul_fiber_eq_card_zsmul_eq_zero {G : Type*} [AddCommGroup G] {n : ℤ} {T P₀ : G}
    (hP₀ : n • P₀ = T) :
    Nat.card {P : G // n • P = T} = Nat.card {P : G // n • P = 0} :=
  ((smulAddHom ℤ G n).card_fiber_eq_card_ker hP₀).trans <|
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ by simp
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Fiber
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]
theorem card_zsmul_fiber_eq_card_ker {n : ℤ} (hn : psiFunctionField W n ≠ 0)
    {T P₀ : (W⁄F).toAffine.Point} (hP₀ : n • P₀ = T) :
    Nat.card {P : (W⁄F).toAffine.Point // n • P = T} =
      Nat.card (mulByIntIsogeny W hn).ker := by
  rw [card_zsmul_fiber_eq_card_zsmul_eq_zero hP₀]
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ (mem_ker_mulByIntIsogeny_iff W hn).symm)
theorem card_zsmul_fiber [IsAlgClosed F] {n : ℤ} (hchar : (n : F) ≠ 0)
    {T P₀ : (W⁄F).toAffine.Point} (hP₀ : n • P₀ = T) :
    Nat.card {P : (W⁄F).toAffine.Point // n • P = T} = n.natAbs ^ 2 := by
  rw [card_zsmul_fiber_eq_card_ker W (psiFunctionField_ne_zero W hchar) hP₀,
    card_ker_mulByIntIsogeny_of_isAlgClosed W hchar]
end TauCeti.Isogeny
end
end

-- TauCeti.FieldTheory.Separable.OfRootCount
section
section
namespace Polynomial
open Finset
theorem separable_of_natDegree_le_card_roots {F : Type*} [Field F] [DecidableEq F]
    {p : F[X]} (hp : p ≠ 0) (h : p.natDegree ≤ Finset.card p.roots.toFinset) : p.Separable := by
  have hroots : p.roots = p.roots.toFinset.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero
      (fun _ hx ↦ (mem_roots hp).mp (Multiset.mem_toFinset.mp hx)) h hp
  have hcard : p.roots.card = p.natDegree :=
    le_antisymm (card_roots' p) (by rw [hroots]; exact h)
  exact (nodup_roots_iff_of_splits hp (splits_iff_card_roots.mpr hcard)).mp
    (by rw [hroots]; exact p.roots.toFinset.nodup)
theorem separable_of_natDegree_le_card_rootSet {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : F[X]} (hp : p ≠ 0) (h : p.natDegree ≤ Fintype.card (p.rootSet E)) : p.Separable := by
  classical
  exact (separable_map (algebraMap F E)).mp
    (separable_of_natDegree_le_card_roots (map_ne_zero hp)
      (by simpa [rootSet_def] using h))
theorem separable_of_rootSet_equiv_fin {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : F[X]} {n : ℕ} (hp : p ≠ 0) (hdeg : p.natDegree = n) (e : p.rootSet E ≃ Fin n) :
    p.Separable :=
  separable_of_natDegree_le_card_rootSet hp (by simpa [hdeg] using (Fintype.card_congr e).ge)
end Polynomial
end
end

-- TauCeti.Algebra.Ring.Parity
section
section
namespace TauCeti
theorem one_sub_neg_pow_odd {R : Type*} [Ring R] (x : R) (n : ℕ) :
    1 - (-x) ^ (2 * n + 1) = 1 + x ^ (2 * n + 1) := by
  rw [Odd.neg_pow (by simp), sub_neg_eq_add]
section NegOnePow
variable {α : Type*} [Monoid α] [HasDistribNeg α]
@[simp]
theorem neg_one_pow_add_two_mul (a b : ℕ) : (-1 : α) ^ (a + 2 * b) = (-1) ^ a := by
  rw [pow_add, (even_two_mul b).neg_one_pow, mul_one]
@[simp]
theorem neg_one_pow_mul_neg_one_pow_mul (a : ℕ) (x : α) :
    (-1 : α) ^ a * ((-1) ^ a * x) = x := by
  rw [← mul_assoc, ← pow_add, ← two_mul, (even_two_mul a).neg_one_pow, one_mul]
theorem neg_one_pow_mul_eq_or {μ : α} (hμ : μ = 1 ∨ μ = -1) (n : ℕ) :
    (-1 : α) ^ n * μ = 1 ∨ (-1 : α) ^ n * μ = -1 := by
  rcases neg_one_pow_eq_or α n with h | h <;> rcases hμ with rfl | rfl <;> simp [h]
end NegOnePow
end TauCeti
theorem Even.two_ne_zero_of_ne_zero {R : Type*} [NonAssocSemiring R] {x : R} (hx : Even x)
    (h : x ≠ 0) : (2 : R) ≠ 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact fun h₂ ↦ h (by rw [← two_mul, h₂, zero_mul])
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
section
section
open Finset Polynomial WeierstrassCurve.Affine TauCeti.Isogeny
namespace WeierstrassCurve
variable {F : Type*} [Field F]
section Torsion
variable [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
omit [W.IsElliptic] in
private theorem eval_preΨ_eq_zero_of_odd {n : ℤ} (hodd : ¬ Even n) {x y : F}
    (hns : (W⁄F).toAffine.Nonsingular x y) (h : n • (Affine.Point.some x y hns) = 0) :
    ((W⁄F).preΨ n).eval x = 0 := by
  have hsq := (eval_ΨSq_eq_zero_iff_zsmul_eq_zero (W⁄F) hns n).mpr
    (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr h)
  simp only [WeierstrassCurve.ΨSq, hodd, ite_false, mul_one, eval_pow] at hsq
  exact pow_eq_zero_iff two_ne_zero |>.mp hsq
omit [W.IsElliptic] in
private theorem eval_preΨ_eq_zero_of_even {n : ℤ} (heven : Even n) {x y : F}
    (hns : (W⁄F).toAffine.Nonsingular x y) (h : n • (Affine.Point.some x y hns) = 0)
    (h2 : (2 : ℤ) • (Affine.Point.some x y hns) ≠ 0) :
    ((W⁄F).preΨ n).eval x = 0 := by
  have hsq := (eval_ΨSq_eq_zero_iff_zsmul_eq_zero (W⁄F) hns n).mpr
    (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr h)
  simp only [WeierstrassCurve.ΨSq, heven, ite_true, eval_mul, eval_pow, mul_eq_zero,
    pow_eq_zero_iff (two_ne_zero)] at hsq
  exact hsq.resolve_right fun hΨ₂ ↦ eval_ΨSq_ne_zero_of_zsmul_ne_zero (W⁄F) hns h2
    (by simpa [WeierstrassCurve.ΨSq_two] using hΨ₂)
end Torsion
section IsAlgClosed
variable [IsAlgClosed F]
omit [IsAlgClosed F] in
private theorem card_filter_xRep_le_two [DecidableEq F] {V : WeierstrassCurve.Affine F}
    (s : Finset V.Point) (b : Fin 2 → F) : #{P ∈ s | P.xRep = b} ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty {P ∈ s | P.xRep = b} with h | ⟨Q, hQ⟩
  · simp [h]
  · have hsub : {P ∈ s | P.xRep = b} ⊆ {Q, -Q} := by
      intro P hP
      have hb : P.xRep = Q.xRep := by
        rw [(Finset.mem_filter.mp hP).2, (Finset.mem_filter.mp hQ).2]
      rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hb with h | h <;> simp [h]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]
private theorem exists_finset_zsmul_eq_zero [DecidableEq F] {n : ℤ} (hchar : (n : F) ≠ 0) :
    ∃ T : Finset (W⁄F).toAffine.Point,
      Finset.card T = n.natAbs ^ 2 ∧ ∀ P, P ∈ T ↔ n • P = 0 := by
  have hcard : Nat.card ↥{P : (W⁄F).toAffine.Point | n • P = 0} = n.natAbs ^ 2 :=
    card_zsmul_fiber W hchar (P₀ := 0) (smul_zero n)
  have hfin : {P : (W⁄F).toAffine.Point | n • P = 0}.Finite := by
    refine Set.finite_coe_iff.mp (Nat.card_ne_zero.mp ?_).2
    rw [hcard]
    exact pow_ne_zero 2 (Int.natAbs_ne_zero.mpr (by rintro rfl; exact hchar (by simp)))
  exact ⟨hfin.toFinset,
    by rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq, hcard],
    fun _ ↦ hfin.mem_toFinset⟩
omit [IsAlgClosed F] [W.IsElliptic] in
private theorem mem_image_xRep [DecidableEq F] {p : F[X]} {T : Finset (W⁄F).toAffine.Point}
    (h : ∀ P ∈ T, ∃ x y, ∃ hns : (W⁄F).toAffine.Nonsingular x y,
      P = Affine.Point.some x y hns ∧ p.eval x = 0) (hp : p ≠ 0) :
    ∀ P ∈ T, P.xRep ∈ p.roots.toFinset.image (fun x : F ↦ ![x, 1]) := by
  intro P hP
  obtain ⟨x, y, hns, rfl, hx⟩ := h P hP
  exact Finset.mem_image.mpr
    ⟨x, Multiset.mem_toFinset.mpr (mem_roots'.mpr ⟨hp, hx⟩), (Point.xRep_some hns).symm⟩
private theorem separable_preΨ_of_odd_of_isAlgClosed {n : ℤ} (hodd : ¬ Even n)
    (hchar : (n : F) ≠ 0) : ((W⁄F).preΨ n).Separable := by
  classical
  obtain ⟨T, hTcard, hTmem⟩ := exists_finset_zsmul_eq_zero W hchar
  set S : Finset F := ((W⁄F).preΨ n).roots.toFinset with hS
  have hmaps : ∀ P ∈ T.erase 0, P.xRep ∈ S.image (fun x : F ↦ ![x, 1]) := by
    refine mem_image_xRep W (fun P hP ↦ ?_) (preΨ_ne_zero _ hchar)
    obtain ⟨hP0, hPT⟩ := Finset.mem_erase.mp hP
    rcases hQ : P with _ | ⟨x, y, hns⟩
    · exact absurd hQ hP0
    · exact ⟨x, y, hns, rfl, eval_preΨ_eq_zero_of_odd W hodd hns (hQ ▸ (hTmem P).mp hPT)⟩
  have hcount : #(T.erase 0) ≤ 2 * #(S.image (fun x : F ↦ ![x, 1])) :=
    Finset.card_le_mul_card_image_of_maps_to hmaps 2 fun b _ ↦ card_filter_xRep_le_two _ b
  have hEr : #(T.erase 0) = n.natAbs ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem ((hTmem 0).mpr (by simp)), hTcard]
  have himg : #(S.image (fun x : F ↦ ![x, 1])) ≤ Finset.card S := Finset.card_image_le
  have hdeg : ((W⁄F).preΨ n).natDegree = (n.natAbs ^ 2 - 1) / 2 := by
    rw [natDegree_preΨ _ hchar]; simp [hodd]
  have hdvd : 2 ∣ n.natAbs ^ 2 - 1 :=
    (Nat.Odd.sub_odd (((Int.natAbs_odd).mpr (Int.not_even_iff_odd.mp hodd)).pow) odd_one).two_dvd
  exact separable_of_natDegree_le_card_roots (preΨ_ne_zero _ hchar) (by rw [hdeg, ← hS]; omega)
private theorem card_filter_two_zsmul_eq_zero_le [DecidableEq F] (hchar : ((2 : ℤ) : F) ≠ 0)
    (T : Finset (W⁄F).toAffine.Point) : #{P ∈ T | (2 : ℤ) • P = 0} ≤ 4 := by
  obtain ⟨T₂, hT₂card, hT₂mem⟩ := exists_finset_zsmul_eq_zero W hchar
  refine (Finset.card_le_card fun P hP ↦ (hT₂mem P).mpr (Finset.mem_filter.mp hP).2).trans ?_
  rw [hT₂card]
  norm_num
private theorem separable_preΨ_of_even_of_isAlgClosed {n : ℤ} (heven : Even n)
    (hchar : (n : F) ≠ 0) : ((W⁄F).preΨ n).Separable := by
  classical
  have h2F : ((2 : ℤ) : F) ≠ 0 := by exact_mod_cast heven.intCast.two_ne_zero_of_ne_zero hchar
  obtain ⟨T, hTcard, hTmem⟩ := exists_finset_zsmul_eq_zero W hchar
  set s : Finset (W⁄F).toAffine.Point := {P ∈ T | ¬ ((2 : ℤ) • P = 0)} with hs
  have hscard : n.natAbs ^ 2 - 4 ≤ Finset.card s := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := T) (p := fun P : (W⁄F).toAffine.Point ↦ (2 : ℤ) • P = 0)
    have htor := card_filter_two_zsmul_eq_zero_le W h2F T
    rw [hTcard, ← hs] at hsplit
    omega
  set S : Finset F := ((W⁄F).preΨ n).roots.toFinset with hS
  have hmaps : ∀ P ∈ s, P.xRep ∈ S.image (fun x : F ↦ ![x, 1]) := by
    refine mem_image_xRep W (fun P hP ↦ ?_) (preΨ_ne_zero _ hchar)
    obtain ⟨hPT, hP2⟩ := Finset.mem_filter.mp hP
    rcases hQ : P with _ | ⟨x, y, hns⟩
    · exact absurd (hQ ▸ (by simp : (2 : ℤ) • (0 : (W⁄F).toAffine.Point) = 0)) hP2
    · exact ⟨x, y, hns, rfl, eval_preΨ_eq_zero_of_even W heven hns (hQ ▸ (hTmem P).mp hPT)
        (hQ ▸ hP2)⟩
  have hcount : Finset.card s ≤ 2 * #(S.image (fun x : F ↦ ![x, 1])) :=
    Finset.card_le_mul_card_image_of_maps_to hmaps 2 fun b _ ↦ card_filter_xRep_le_two _ b
  have himg : #(S.image (fun x : F ↦ ![x, 1])) ≤ Finset.card S := Finset.card_image_le
  have hdeg : ((W⁄F).preΨ n).natDegree = (n.natAbs ^ 2 - 4) / 2 := by
    rw [natDegree_preΨ _ hchar]; simp [heven]
  have hdvd : 2 ∣ n.natAbs ^ 2 - 4 := by
    obtain ⟨m, rfl⟩ := heven
    have hsq : (m + m).natAbs ^ 2 = 4 * m.natAbs ^ 2 := by
      rw [← two_mul, Int.natAbs_mul]
      ring
    omega
  exact separable_of_natDegree_le_card_roots (preΨ_ne_zero _ hchar) (by rw [hdeg, ← hS]; omega)
private theorem separable_ΨSq_two_of_isAlgClosed (hchar : ((2 : ℤ) : F) ≠ 0) :
    ((W⁄F).ΨSq 2).Separable := by
  classical
  have hne : ((W⁄F).ΨSq 2) ≠ 0 := ΨSq_ne_zero_of_Δ_ne_zero _ W.isUnit_Δ.ne_zero two_ne_zero
  obtain ⟨T, hTcard, hTmem⟩ := exists_finset_zsmul_eq_zero W hchar
  set S : Finset F := ((W⁄F).ΨSq 2).roots.toFinset with hS
  have hmaps : ∀ P ∈ T.erase 0, P.xRep ∈ S.image (fun x : F ↦ ![x, 1]) := by
    refine mem_image_xRep W (fun P hP ↦ ?_) hne
    obtain ⟨hP0, hPT⟩ := Finset.mem_erase.mp hP
    rcases hQ : P with _ | ⟨x, y, hns⟩
    · exact absurd hQ hP0
    · exact ⟨x, y, hns, rfl, (eval_ΨSq_eq_zero_iff_zsmul_eq_zero (W⁄F) hns 2).mpr
        (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr (hQ ▸ (hTmem P).mp hPT))⟩
  have hinj : Set.InjOn (fun P : (W⁄F).toAffine.Point ↦ P.xRep) (T.erase 0) := by
    intro P _ Q hQ hPQ
    obtain ⟨-, hQT⟩ := Finset.mem_erase.mp hQ
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hPQ with h | h
    · exact h
    · rw [h, neg_eq_iff_add_eq_zero, ← two_zsmul, (hTmem Q).mp hQT]
  have hEr : #(T.erase 0) = 3 := by
    rw [Finset.card_erase_of_mem ((hTmem 0).mpr (by simp)), hTcard]
    norm_num
  have hle : #(T.erase 0) ≤ #(S.image (fun x : F ↦ ![x, 1])) :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have himg : #(S.image (fun x : F ↦ ![x, 1])) ≤ Finset.card S := Finset.card_image_le
  have hdeg : ((W⁄F).ΨSq 2).natDegree = 3 := by rw [natDegree_ΨSq _ hchar]; norm_num
  exact separable_of_natDegree_le_card_roots hne (by rw [hdeg, ← hS]; omega)
end IsAlgClosed
variable (W : WeierstrassCurve F) [W.IsElliptic]
theorem separable_preΨ {n : ℤ} (hchar : (n : F) ≠ 0) : (W.preΨ n).Separable := by
  have hchar' : ((n : ℤ) : AlgebraicClosure F) ≠ 0 := by
    simpa only [map_intCast, map_zero] using
      (FaithfulSMul.algebraMap_injective F (AlgebraicClosure F)).ne hchar
  rw [← Polynomial.separable_map (algebraMap F (AlgebraicClosure F)), ← map_preΨ]
  by_cases heven : Even n
  · exact separable_preΨ_of_even_of_isAlgClosed (W⁄(AlgebraicClosure F)).toAffine heven hchar'
  · exact separable_preΨ_of_odd_of_isAlgClosed (W⁄(AlgebraicClosure F)).toAffine heven hchar'
theorem separable_Ψ₂Sq (hchar : ((2 : ℤ) : F) ≠ 0) : W.Ψ₂Sq.Separable := by
  have hchar' : ((2 : ℤ) : AlgebraicClosure F) ≠ 0 := by
    simpa only [map_intCast, map_zero] using
      (FaithfulSMul.algebraMap_injective F (AlgebraicClosure F)).ne hchar
  rw [← Polynomial.separable_map (algebraMap F (AlgebraicClosure F)), ← ΨSq_two, ← map_ΨSq]
  exact separable_ΨSq_two_of_isAlgClosed (W⁄(AlgebraicClosure F)).toAffine hchar'
theorem separable_minpoly_of_aeval_ΨSq_eq_zero {Ω : Type*} [Ring Ω] [IsDomain Ω] [Algebra F Ω]
    {n : ℤ}
    (hchar : (n : F) ≠ 0) {x : Ω} (hroot : aeval x (W.ΨSq n) = 0) :
    (minpoly F x).Separable := by
  have hn : n ≠ 0 := by rintro rfl; exact hchar (by simp)
  have hne : W.ΨSq n ≠ 0 := ΨSq_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero hn
  have halg : IsAlgebraic F x := ⟨W.ΨSq n, hne, hroot⟩
  have hprime : Prime (minpoly F x) := (minpoly.irreducible halg.isIntegral).prime
  have hdvd : minpoly F x ∣ W.ΨSq n := minpoly.dvd F x hroot
  rw [WeierstrassCurve.ΨSq] at hdvd
  rcases hprime.dvd_mul.mp hdvd with hd | hd
  · exact (separable_preΨ W hchar).of_dvd (hprime.dvd_of_dvd_pow hd)
  · by_cases he : Even n
    · exact (separable_Ψ₂Sq W (by exact_mod_cast he.intCast.two_ne_zero_of_ne_zero hchar)).of_dvd
        (by simpa [he] using hd)
    · exact Polynomial.separable_one.of_dvd (by simpa [he] using hd)
theorem separable_minpoly_of_zsmul_eq_zero {Ω : Type*} [Field Ω] [Algebra F Ω] {n : ℤ}
    (hchar : (n : F) ≠ 0) {x y : Ω} (hns : (W.baseChange Ω).toAffine.Nonsingular x y)
    (htors : n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0) :
    (minpoly F x).Separable :=
  separable_minpoly_of_aeval_ΨSq_eq_zero W hchar <| by
    have hΨSq := (eval_ΨSq_eq_zero_iff_zsmul_eq_zero (W.baseChange Ω) hns n).mpr htors
    rwa [baseChange, map_ΨSq, eval_map, ← aeval_def] at hΨSq
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.IsSepClosed
section
section
namespace WeierstrassCurve
variable {F : Type*} [Field F] [IsSepClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
  {Ω : Type*} [Field Ω] [Algebra F Ω]
theorem mem_range_x_of_zsmul_eq_zero_of_isSepClosed {n : ℤ} (hchar : (n : F) ≠ 0) {x y : Ω}
    (hns : (W.baseChange Ω).toAffine.Nonsingular x y)
    (htors : n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0) :
    x ∈ Set.range (algebraMap F Ω) := by
  have hn : n ≠ 0 := by rintro rfl; exact hchar (by simp)
  refine (isIntegral_x_of_zsmul_eq_zero W hn hns htors).mem_range_algebraMap_of_minpoly_splits ?_
  simpa using IsSepClosed.splits_of_separable _
    (separable_minpoly_of_zsmul_eq_zero W hchar hns htors)
variable [DecidableEq F] [DecidableEq Ω]
omit [IsSepClosed F] [W.IsElliptic] [DecidableEq F] in
private theorem two_ne_zero_or_add_ne_zero_of_zsmul_eq_zero {n : ℤ} (hchar : (n : F) ≠ 0)
    {x y : Ω} (hns : (W.baseChange Ω).toAffine.Nonsingular x y)
    (h : n • Affine.Point.some x y hns = 0) {x₀ : F} (hx₀ : algebraMap F Ω x₀ = x) :
    (2 : F) ≠ 0 ∨ W.a₁ * x₀ + W.a₃ ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨h2, hb⟩ := hcon
  have hzero : (2 : Ω) = 0 := by rw [← map_ofNat (algebraMap F Ω) 2, h2, map_zero]
  have hab : (W.baseChange Ω).a₁ * x + (W.baseChange Ω).a₃ = 0 := by
    rw [← hx₀]
    simp only [baseChange, map_a₁, map_a₃]
    rw [← map_mul, ← map_add, hb, map_zero]
  have hself : -Affine.Point.some x y hns = Affine.Point.some x y hns := by
    rw [Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq, Affine.negY, true_and]
    linear_combination -hab - y * hzero
  have htwo : (2 : ℤ) • Affine.Point.some x y hns = 0 := by
    rw [two_zsmul]
    calc Affine.Point.some x y hns + Affine.Point.some x y hns
        = Affine.Point.some x y hns + -Affine.Point.some x y hns := by rw [hself]
      _ = 0 := add_neg_cancel _
  obtain ⟨k, hk⟩ : Odd n := Int.not_even_iff_odd.mp fun heven ↦
    heven.intCast.two_ne_zero_of_ne_zero hchar h2
  refine Affine.Point.some_ne_zero hns ?_
  rwa [hk, add_smul, one_smul, mul_comm (2 : ℤ) k, mul_smul, htwo, smul_zero, zero_add] at h
theorem mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed {n : ℤ} (hchar : (n : F) ≠ 0)
    {P : (W.baseChange Ω).toAffine.Point} (h : n • P = 0) :
    P ∈ Set.range (Affine.Point.baseChange (W' := W) F Ω) := by
  rcases P with _ | ⟨x, y, hns⟩
  · exact ⟨0, Affine.Point.map_zero _⟩
  · have hJac : n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0 := by
      have h' := congrArg (Jacobian.Point.toAffineAddEquiv (W.baseChange Ω)).symm h
      rw [map_zsmul, map_zero] at h'
      simpa using h'
    obtain ⟨x₀, hx₀⟩ := W.mem_range_x_of_zsmul_eq_zero_of_isSepClosed hchar hns hJac
    obtain ⟨y₀, hy₀⟩ := W.mem_range_y_of_equation_of_mem_range_x_of_isSepClosed hns.left hx₀
      (W.two_ne_zero_or_add_ne_zero_of_zsmul_eq_zero hchar hns h hx₀)
    subst hx₀
    subst hy₀
    refine ⟨Affine.Point.some x₀ y₀ ((W.toAffine.baseChange_nonsingular
      (f := Algebra.ofId F Ω) (FaithfulSMul.algebraMap_injective F Ω) x₀ y₀).mp hns), ?_⟩
    rw [Affine.Point.map_some]
    simp only [Algebra.ofId_apply]
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Rank
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
  {l : ℕ} [hl : Fact l.Prime]
private theorem finrank_ker_of_card_eq
    (hcard : Nat.card (mulByPrimeIsogeny W l).ker = l ^ 2) :
    Module.finrank (ZMod l) (mulByPrimeIsogeny W l).ker = 2 := by
  have : Module.Finite (ZMod l) (mulByPrimeIsogeny W l).ker := Module.Finite.of_finite
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod l) (V := (mulByPrimeIsogeny W l).ker)
  rw [hcard, Nat.card_zmod] at hpow
  exact (Nat.pow_right_injective hl.out.two_le hpow).symm
private theorem nonempty_linearEquiv_of_finrank_eq
    (h : Module.finrank (ZMod l) (mulByPrimeIsogeny W l).ker = 2) :
    Nonempty ((mulByPrimeIsogeny W l).ker ≃ₗ[ZMod l] (Fin 2 → ZMod l)) := by
  have : Module.Finite (ZMod l) (mulByPrimeIsogeny W l).ker := Module.Finite.of_finite
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simpa using h)
open scoped Classical in
theorem finrank_ker_mulByPrimeIsogeny_of_torsion_rational
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point,
      (l : ℤ) • P = 0 →
        P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)))
    (hchar : (l : F) ≠ 0) :
    Module.finrank (ZMod l) (mulByPrimeIsogeny W l).ker = 2 :=
  finrank_ker_of_card_eq W (card_ker_mulByPrimeIsogeny_of_torsion_rational W hrat hchar)
open scoped Classical in
theorem nonempty_linearEquiv_ker_mulByPrimeIsogeny_of_torsion_rational
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point,
      (l : ℤ) • P = 0 →
        P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)))
    (hchar : (l : F) ≠ 0) :
    Nonempty ((mulByPrimeIsogeny W l).ker ≃ₗ[ZMod l] (Fin 2 → ZMod l)) :=
  nonempty_linearEquiv_of_finrank_eq W
    (finrank_ker_mulByPrimeIsogeny_of_torsion_rational W hrat hchar)
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Surjective
section
section
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
def zsmulTorsionSqHom (n : ℤ) :
    AddSubgroup.torsionBy ((W⁄F).toAffine.Point) (n ^ 2) →+
      AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n :=
  ((zsmulAddGroupHom (α := (W⁄F).toAffine.Point) n).domRestrict
    (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) (n ^ 2))).codRestrict
      (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) fun P ↦
    (Submodule.mem_torsionBy_iff _ _).mpr <| by
    have hP : (n ^ 2 : ℤ) • (P : (W⁄F).toAffine.Point) = 0 :=
      (Submodule.mem_torsionBy_iff _ _).mp P.2
    have hnn : n • (n • (P : (W⁄F).toAffine.Point)) = 0 := by
      simpa only [smul_smul, sq] using hP
    exact hnn
omit [W.IsElliptic] in
@[simp]
theorem zsmulTorsionSqHom_apply (n : ℤ)
    (P : AddSubgroup.torsionBy ((W⁄F).toAffine.Point) (n ^ 2)) :
    ((zsmulTorsionSqHom W n P : AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) :
      (W⁄F).toAffine.Point) = n • (P : (W⁄F).toAffine.Point) := by
  simp only [zsmulTorsionSqHom, AddMonoidHom.codRestrict_apply,
    AddMonoidHom.domRestrict_apply, zsmulAddGroupHom_apply]
open scoped Classical in
private theorem natCard_ker_zsmulTorsionSqHom_le {n : ℤ}
    (hn : n ≠ 0) :
    Nat.card (zsmulTorsionSqHom W n).ker ≤
      Nat.card (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) := by
  have hfin : Finite (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) :=
    finite_torsionBy W hn
  refine Nat.card_le_card_of_injective
    (fun P ↦ (⟨P.val.val, (Submodule.mem_torsionBy_iff _ _).mpr
      (by
        have hP := congrArg Subtype.val (AddMonoidHom.mem_ker.mp P.2)
        rw [zsmulTorsionSqHom_apply] at hP
        exact hP)⟩ :
        AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n)) ?_
  intro a b h
  have h' := Subtype.ext_iff.mp h
  exact Subtype.ext (Subtype.ext h')
open scoped Classical in
theorem zsmulTorsionSqHom_surjective_of_torsion_rational {n : ℤ}
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point,
      (n ^ 2 : ℤ) • P = 0 →
        P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)))
    (hchar : (n : F) ≠ 0) :
    Function.Surjective (zsmulTorsionSqHom W n) := by
  have hne : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by rintro rfl; exact hchar (by simp))
  have hn2 : ((n ^ 2 : ℤ) : F) ≠ 0 := by push_cast; exact pow_ne_zero 2 hchar
  have hratn : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point,
      n • P = 0 →
        P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)) := by
    intro P hP
    apply hrat P
    rw [pow_two, mul_smul, hP]
    exact zsmul_zero n
  have hfin : Finite (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) :=
    finite_torsionBy W (by rintro rfl; exact hchar (by simp))
  have hfin2 : Finite (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) (n ^ 2)) :=
    finite_torsionBy W (pow_ne_zero 2 (by rintro rfl; exact hchar (by simp)))
  refine AddMonoidHom.surjective_of_card_ker_le_div _ ?_
  have hdiv : Nat.card (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) (n ^ 2)) /
      Nat.card (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) = n.natAbs ^ 2 := by
    rw [natCard_torsionBy_of_torsion_rational W hratn hchar,
      natCard_torsionBy_of_torsion_rational W hrat hn2, Int.natAbs_pow, pow_two]
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (pow_ne_zero 2 hne))
  rw [hdiv, ← natCard_torsionBy_of_torsion_rational W hratn hchar]
  exact natCard_ker_zsmulTorsionSqHom_le W (by rintro rfl; exact hchar (by simp))
open scoped Classical in
theorem exists_zsmul_eq_of_zsmul_eq_zero_of_torsion_rational {n : ℤ}
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point,
      (n ^ 2 : ℤ) • P = 0 →
        P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)))
    (hchar : (n : F) ≠ 0) {T : (W⁄F).toAffine.Point} (hT : n • T = 0) :
    ∃ P : (W⁄F).toAffine.Point, n • P = T ∧ (n ^ 2 : ℤ) • P = 0 := by
  obtain ⟨P, hP⟩ := zsmulTorsionSqHom_surjective_of_torsion_rational W hrat hchar
    ⟨T, (Submodule.mem_torsionBy_iff _ _).mpr hT⟩
  have hPval := congrArg Subtype.val hP
  rw [zsmulTorsionSqHom_apply] at hPval
  exact ⟨P.val, hPval, (Submodule.mem_torsionBy_iff _ _).mp P.2⟩
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]
open scoped Classical in
theorem card_ker_mulByIntIsogeny {n : ℤ} {hn : psiFunctionField W n ≠ 0} (hchar : (n : F) ≠ 0) :
    Nat.card (mulByIntIsogeny W hn).ker = n.natAbs ^ 2 :=
  card_ker_mulByIntIsogeny_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed hchar hP) hchar
theorem card_ker_mulByPrimeIsogeny {l : ℕ} [hl : Fact l.Prime] (hchar : (l : F) ≠ 0) :
    Nat.card (mulByPrimeIsogeny W l).ker = l ^ 2 := by
  rw [card_ker_mulByIntIsogeny W (by simpa using hchar), Int.natAbs_natCast]
open scoped Classical in
@[simp]
theorem finrank_ker_mulByPrimeIsogeny {l : ℕ} [hl : Fact l.Prime] (hchar : (l : F) ≠ 0) :
    Module.finrank (ZMod l) (mulByPrimeIsogeny W l).ker = 2 :=
  finrank_ker_mulByPrimeIsogeny_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed
      (by simpa using hchar) hP) hchar
open scoped Classical in
theorem nonempty_linearEquiv_ker_mulByPrimeIsogeny {l : ℕ} [hl : Fact l.Prime]
    (hchar : (l : F) ≠ 0) :
    Nonempty ((mulByPrimeIsogeny W l).ker ≃ₗ[ZMod l] (Fin 2 → ZMod l)) :=
  nonempty_linearEquiv_ker_mulByPrimeIsogeny_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed
      (by simpa using hchar) hP) hchar
end TauCeti.Isogeny
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] (W : Affine F) [W.IsElliptic]
open scoped Classical in
theorem natCard_torsionBy {n : ℤ} (hchar : (n : F) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) = n.natAbs ^ 2 :=
  natCard_torsionBy_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed hchar hP) hchar
open scoped Classical in
theorem zsmulTorsionSqHom_surjective {n : ℤ} (hchar : (n : F) ≠ 0) :
    Function.Surjective (zsmulTorsionSqHom W n) :=
  zsmulTorsionSqHom_surjective_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed
      (by push_cast; exact pow_ne_zero 2 hchar) hP) hchar
open scoped Classical in
theorem exists_zsmul_eq_of_zsmul_eq_zero {n : ℤ} (hchar : (n : F) ≠ 0)
    {T : (W⁄F).toAffine.Point} (hT : n • T = 0) :
    ∃ P : (W⁄F).toAffine.Point, n • P = T ∧ (n ^ 2 : ℤ) • P = 0 :=
  exists_zsmul_eq_of_zsmul_eq_zero_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed
      (by push_cast; exact pow_ne_zero 2 hchar) hP) hchar hT
theorem exists_point_zsmul_eq_of_zsmul_eq_zero {n : ℤ} (hchar : (n : F) ≠ 0) {T : W.Point}
    (hT : n • T = 0) : ∃ R : W.Point, n • R = T := by
  obtain ⟨P, hP, -⟩ := W.exists_zsmul_eq_of_zsmul_eq_zero hchar
    (T := Point.equivBaseChangeSelf W T) (by rw [← map_zsmul, hT, map_zero])
  exact ⟨(Point.equivBaseChangeSelf W).symm P, by rw [← map_zsmul, hP, AddEquiv.symm_apply_apply]⟩
open scoped Classical in
theorem natCard_setOf_zsmul_eq_zero {n : ℤ} (hchar : (n : F) ≠ 0) :
    Nat.card {R : W.Point | n • R = 0} = n.natAbs ^ 2 := by
  rw [← W.natCard_torsionBy hchar]
  refine Nat.card_congr ((Point.equivBaseChangeSelf W).toEquiv.subtypeEquiv fun R ↦ ?_)
  simp only [Set.mem_ofPred_eq, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  refine ⟨fun h ↦ (Submodule.mem_torsionBy_iff _ _).mpr ?_, fun h ↦ ?_⟩
  · rw [← map_zsmul, h, map_zero]
  · have := (Submodule.mem_torsionBy_iff _ _).mp h
    rwa [← map_zsmul, AddEquiv.map_eq_zero_iff] at this
end WeierstrassCurve.Affine
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] [IsSepClosed F] (W : Affine F) [W.IsElliptic]
instance infinite_point : Infinite W.Point := by
  classical
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes (Nat.card W.Point + ringChar F + 1)
  have hchar : ((p : ℤ) : F) ≠ 0 := fun h0 ↦ by
    rw [Int.cast_natCast] at h0
    have := CharP.ringChar_of_prime_eq_zero hp h0
    omega
  have hle : Nat.card {R : W.Point | (p : ℤ) • R = 0} ≤ Nat.card W.Point :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [W.natCard_setOf_zsmul_eq_zero hchar, Int.natAbs_natCast] at hle
  have := Nat.le_self_pow two_ne_zero p
  omega
end WeierstrassCurve.Affine
namespace WeierstrassCurve
variable {K : Type*} [Field K] [IsSepClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
open scoped Classical in
theorem natCard_torsionBy {n : ℤ} (hn : (n : K) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point n) = n.natAbs ^ 2 := by
  have h := W.toAffine.natCard_torsionBy hn
  rwa [Affine.baseChange_self] at h
section MapAlong
variable {F : Type*} [Field F] [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
  [W.IsElliptic] (f : F →+* K)
theorem torsionMapAlong_bijective_of_natCard {N : ℤ} (hN : (N : F) ≠ 0)
    (hF : Nat.card (AddSubgroup.torsionBy W.toAffine.Point N) = N.natAbs ^ 2) :
    Function.Bijective (W.torsionMapAlong f N) := by
  have hK : Nat.card (Submodule.torsionBy ℤ (W.map f).toAffine.Point N) = N.natAbs ^ 2 := by
    convert (W.map f).natCard_torsionBy (by rwa [← map_intCast f, map_ne_zero] : (N : K) ≠ 0) with P
    simp only [Submodule.mem_torsionBy_iff, AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup]
    convert Iff.rfl
  have : Finite (Submodule.torsionBy ℤ (W.map f).toAffine.Point N) :=
    Nat.finite_of_card_ne_zero (by
      rw [hK]
      exact pow_ne_zero 2 (Int.natAbs_ne_zero.mpr (by rintro rfl; exact hN Int.cast_zero)))
  exact (W.torsionMapAlong_injective f N).bijective_of_nat_card_le (hK.trans hF.symm).le
theorem torsionMapAlong_bijective [IsSepClosed F] {N : ℤ} (hN : (N : F) ≠ 0) :
    Function.Bijective (W.torsionMapAlong f N) :=
  W.torsionMapAlong_bijective_of_natCard f hN <| by
    convert W.natCard_torsionBy hN
end MapAlong
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
section
section
open WeierstrassCurve.Affine
namespace TauCeti.Isogeny.Hom
variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]
noncomputable def pointMap (f : Hom W₁ W₂) (P : W₁.Point) : W₂.Point :=
  (Point.equivBaseChangeSelf W₂).symm
    (reductionOfDegreeEqOne W₂ (W₁.pointEquivDegreeOnePlace P).2 f.tautologicalPoint)
theorem pointMap_eq_iff {f : Hom W₁ W₂} {P : W₁.Point} {Q : W₂.Point} :
    f.pointMap P = Q ↔
      f.tautologicalPoint - Point.baseChange (W' := W₂) F W₁.FunctionField
          (Point.equivBaseChangeSelf W₂ Q) ∈
        polePoints W₂ (W₁.pointEquivDegreeOnePlace P).1 := by
  rw [pointMap, AddEquiv.symm_apply_eq, reductionOfDegreeEqOne_eq_iff]
@[simp]
theorem zero_pointMap (P : W₁.Point) : (0 : Hom W₁ W₂).pointMap P = 0 := by
  rw [pointMap, tautologicalPoint_zero, map_zero, map_zero]
@[simp]
theorem add_pointMap (f g : Hom W₁ W₂) (P : W₁.Point) :
    (f + g).pointMap P = f.pointMap P + g.pointMap P := by
  rw [pointMap, tautologicalPoint_add, map_add, map_add, pointMap, pointMap]
@[simp]
theorem neg_pointMap (f : Hom W₁ W₂) (P : W₁.Point) : (-f).pointMap P = -f.pointMap P := by
  rw [pointMap, tautologicalPoint_neg, map_neg, map_neg, pointMap]
@[simp]
theorem sub_pointMap (f g : Hom W₁ W₂) (P : W₁.Point) :
    (f - g).pointMap P = f.pointMap P - g.pointMap P := by
  rw [sub_eq_add_neg, add_pointMap, neg_pointMap, sub_eq_add_neg]
@[simp]
theorem zsmul_pointMap (n : ℤ) (f : Hom W₁ W₂) (P : W₁.Point) :
    (n • f).pointMap P = n • f.pointMap P := by
  rw [pointMap, tautologicalPoint_zsmul, map_zsmul, map_zsmul, pointMap]
@[simp]
theorem nsmul_pointMap (n : ℕ) (f : Hom W₁ W₂) (P : W₁.Point) :
    (n • f).pointMap P = n • f.pointMap P := by
  rw [pointMap, tautologicalPoint_nsmul, map_nsmul, map_nsmul, pointMap]
@[simp]
theorem pointMap_zero (f : Hom W₁ W₂) : f.pointMap 0 = 0 := by
  have h0 : (W₁.pointEquivDegreeOnePlace 0).1 = Place.infinity W₁ :=
    coe_pointEquivDegreeOnePlace_zero W₁
  rw [pointMap_eq_iff, h0, (Point.equivBaseChangeSelf W₂).map_zero, map_zero, sub_zero]
  exact tautologicalPoint_mem_polePoints f
@[simp]
theorem id_pointMap (P : W₁.Point) : (id W₁).pointMap P = P := by
  rw [pointMap, id_def, tautologicalPoint_ofIsogeny, Isogeny.id_pullback,
    CoordinatePullback.tautologicalPoint_id, reductionOfDegreeEqOne_genericPoint,
    AddEquiv.symm_apply_apply]
section Isogeny
variable (φ : Isogeny W₁ W₂)
theorem pointMap_ofIsogeny_of_isEquiv {P : W₁.Point} {Q : W₂.Point}
    (h : (((W₁.pointEquivDegreeOnePlace P).1.valuation).comap
      (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
        (W₂.pointEquivDegreeOnePlace Q).1.valuation) :
    (ofIsogeny φ).pointMap P = Q := by
  rw [pointMap_eq_iff, tautologicalPoint_ofIsogeny, Isogeny.tautologicalPoint_eq_map_genericPoint,
    genericPoint_eq_some, Point.map_some]
  rcases Q with _ | ⟨a, b, hQ⟩
  · rw [← Point.zero_def, map_zero, map_zero, sub_zero, mem_polePoints_iff, Point.xCoord_some]
    refine Or.inr ?_
    rw [coe_pointEquivDegreeOnePlace_zero] at h
    have hx : 1 < (Place.infinity W₂).valuation (genericX W₂) := by
      rw [Place.valuation_infinity, genericX_eq_algebraMap]
      exact one_lt_infinityPlace_X W₂
    rwa [← not_le, ← Valuation.isEquiv_iff_val_le_one.mp h, not_le] at hx
  · rw [Point.equivBaseChangeSelf_some, some_sub_baseChange_mem_polePoints_iff]
    rw [coe_pointEquivDegreeOnePlace_some] at h
    have hx := valuation_pointPlace_genericX_sub_lt_one W₂ hQ.1
    have hy := valuation_pointPlace_genericY_sub_lt_one W₂ hQ.1
    rw [← Valuation.isEquiv_iff_val_lt_one.mp h, Valuation.comap_apply] at hx hy
    rw [RingHom.coe_coe, map_sub, AlgHom.commutes] at hx hy
    exact ⟨hx, hy⟩
theorem isEquiv_comap_pointMap_ofIsogeny (P : W₁.Point) :
    (((W₁.pointEquivDegreeOnePlace P).1.valuation).comap
      (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
        (W₂.pointEquivDegreeOnePlace ((ofIsogeny φ).pointMap P)).1.valuation := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  let v := (W₁.pointEquivDegreeOnePlace P).1
  have hv : (v.restrict F W₂.FunctionField).degree = 1 := by
    have hle := Place.degree_restrict_le F W₂.FunctionField v
    have hpos := (v.restrict F W₂.FunctionField).one_le_degree_of_isFunctionField
      W₂.isFunctionField
    have hdeg : v.degree = 1 := (W₁.pointEquivDegreeOnePlace P).2
    omega
  let Q := (W₂.pointEquivDegreeOnePlace).symm ⟨v.restrict F W₂.FunctionField, hv⟩
  have hQ : (W₂.pointEquivDegreeOnePlace Q).1 = v.restrict F W₂.FunctionField := by simp [Q]
  have he : (v.valuation.comap (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
      (W₂.pointEquivDegreeOnePlace Q).1.valuation :=
    (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField v _).mp hQ.symm
  rwa [pointMap_ofIsogeny_of_isEquiv φ he]
theorem pointMap_ofIsogeny_eq_iff {P : W₁.Point} {Q : W₂.Point} :
    (ofIsogeny φ).pointMap P = Q ↔
      (((W₁.pointEquivDegreeOnePlace P).1.valuation).comap
        (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
          (W₂.pointEquivDegreeOnePlace Q).1.valuation :=
  ⟨fun h ↦ h ▸ isEquiv_comap_pointMap_ofIsogeny φ P, pointMap_ofIsogeny_of_isEquiv φ⟩
theorem pointMap_ofIsogeny_eq_iff_restrict {P : W₁.Point} {Q : W₂.Point} :
    letI := φ.fieldPullback.toRingHom.toAlgebra
    letI := φ.finiteDimensional_functionField fun _ ↦ rfl
    (ofIsogeny φ).pointMap P = Q ↔
      (W₁.pointEquivDegreeOnePlace P).1.restrict F W₂.FunctionField =
        (W₂.pointEquivDegreeOnePlace Q).1 := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  exact (pointMap_ofIsogeny_eq_iff φ).trans
    (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField _ _).symm
theorem pointMap_ofIsogeny_eq_toPointHom [IsSepClosed F]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] (P : W₁.Point) :
    (ofIsogeny φ).pointMap P = φ.toPointHom P := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  exact pointMap_ofIsogeny_of_isEquiv φ <|
    (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField _ _).mp
      (φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl) P).symm
end Isogeny
@[simp]
theorem comp_pointMap [W₃.IsElliptic] (g : Hom W₂ W₃) (f : Hom W₁ W₂) (P : W₁.Point) :
    (g.comp f).pointMap P = g.pointMap (f.pointMap P) := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [comp_zero, zero_pointMap, zero_pointMap, pointMap_zero]
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · rw [zero_comp, zero_pointMap, zero_pointMap]
  rw [ofIsogeny_comp_ofIsogeny, pointMap_ofIsogeny_eq_iff, Isogeny.comp_fieldPullback,
    AlgHom.comp_toRingHom, Valuation.comap_comp]
  exact ((isEquiv_comap_pointMap_ofIsogeny φ P).comap
    (ψ.fieldPullback : W₃.FunctionField →+* W₂.FunctionField)).trans
      (isEquiv_comap_pointMap_ofIsogeny ψ _)
theorem pow_pointMap (f : Hom W₁ W₁) (n : ℕ) (P : W₁.Point) :
    (f ^ n).pointMap P = f.pointMap^[n] P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_def, comp_pointMap, ih, Function.iterate_succ_apply']
theorem finite_setOf_pointMap_eq {f : Hom W₁ W₂} (hf : f ≠ 0) (Q : W₂.Point) :
    {P | f.pointMap P = Q}.Finite := by
  obtain ⟨φ, rfl⟩ := (eq_zero_or_exists_ofIsogeny f).resolve_left hf
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  let place : W₁.Point → Place F W₁.FunctionField := fun P ↦ (W₁.pointEquivDegreeOnePlace P).1
  have hplace : Set.InjOn place {P | (ofIsogeny φ).pointMap P = Q} := fun _ _ _ _ h ↦
    (W₁.pointEquivDegreeOnePlace).injective (Subtype.ext h)
  refine Set.Finite.of_finite_image (Set.Finite.subset
    (Place.finite_setOf_restrict_eq F W₂.FunctionField (W₂.pointEquivDegreeOnePlace Q).1) ?_)
    hplace
  rintro _ ⟨P, hP, rfl⟩
  exact (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField _ _).mpr
    ((pointMap_ofIsogeny_eq_iff φ).mp hP)
theorem eq_of_infinite_setOf_pointMap_eq {f g : Hom W₁ W₂}
    (h : {P | f.pointMap P = g.pointMap P}.Infinite) : f = g := by
  by_contra hfg
  refine h (Set.Finite.subset (finite_setOf_pointMap_eq (sub_ne_zero.mpr hfg) 0) fun P hP ↦ ?_)
  rw [Set.mem_ofPred_eq, sub_pointMap, hP, sub_self]
theorem ext_pointMap [Infinite W₁.Point] {f g : Hom W₁ W₂}
    (h : ∀ P, f.pointMap P = g.pointMap P) : f = g :=
  eq_of_infinite_setOf_pointMap_eq (by simpa [h] using Set.infinite_univ)
theorem ext_pointMap_of_prime_zsmul_eq_zero [IsSepClosed F] {f g : Hom W₁ W₂}
    (h : ∀ p : ℕ, p.Prime → (p : F) ≠ 0 →
      ∀ P : W₁.Point, (p : ℤ) • P = 0 → f.pointMap P = g.pointMap P) :
    f = g := by
  refine eq_of_infinite_setOf_pointMap_eq fun hfin ↦ ?_
  obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes (hfin.toFinset.card + ringChar F + 1)
  have hchar : (p : F) ≠ 0 := fun h0 ↦ by
    have := CharP.ringChar_of_prime_eq_zero hp h0
    omega
  have hle : Nat.card {P : W₁.Point | (p : ℤ) • P = 0} ≤ hfin.toFinset.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_eq_toFinset_card _ hfin]
    exact Set.ncard_le_ncard (fun P hP ↦ h p hp hchar P hP) hfin
  rw [W₁.natCard_setOf_zsmul_eq_zero (by exact_mod_cast hchar), Int.natAbs_natCast] at hle
  have := Nat.le_self_pow two_ne_zero p
  omega
theorem comp_add_of_pointMap_add [W₃.IsElliptic] [Infinite W₁.Point]
    (h : Hom W₂ W₃) (hadd : ∀ P Q, h.pointMap (P + Q) = h.pointMap P + h.pointMap Q)
    (f g : Hom W₁ W₂) : h.comp (f + g) = h.comp f + h.comp g := by
  refine ext_pointMap fun P ↦ ?_
  simp only [comp_pointMap, add_pointMap, hadd]
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
section
section
open WeierstrassCurve.Affine
open scoped nonZeroDivisors
namespace TauCeti.Isogeny
variable {F K : Type*} [Field F] [Field K] {W₁ W₂ : WeierstrassCurve.Affine F}
private theorem fieldPullback_map_algebraMap (φ : Isogeny W₁ W₂) (f : F →+* K)
    (z : (W₂.map f).CoordinateRing) :
    (φ.map f).fieldPullback (algebraMap _ _ z) =
      ((CoordinateRing.basisMonomials (W₂.map f)).repr z).sum fun j c ↦
        c • FunctionField.map W₁ f
          (φ.fieldPullback (algebraMap _ _ (CoordinateRing.basisMonomials W₂ j))) := by
  conv_lhs => rw [← (CoordinateRing.basisMonomials (W₂.map f)).linearCombination_repr z,
    Finsupp.linearCombination_apply]
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, AlgHom.commutes,
    Algebra.smul_def, ← CoordinateRing.map_basisMonomials,
    ← FunctionField.map_algebraMap_coordinateRing, map_fieldPullback_map]
private theorem linearIndependent_pulledBackMonomials (φ : Isogeny W₁ W₂) :
    LinearIndependent F fun j : ℕ × Fin 2 ↦ (⟨φ.fieldPullback
      (algebraMap _ _ (CoordinateRing.basisMonomials W₂ j)), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩ :
        φ.fieldPullback.fieldRange) :=
  LinearIndependent.of_comp (φ.fieldPullback.fieldRange.val.toLinearMap) <|
    (CoordinateRing.basisMonomials W₂).linearIndependent.map' ((φ.fieldPullback.toLinearMap).comp
      (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField).toLinearMap)
      (LinearMap.ker_eq_bot.2 (φ.fieldPullback.injective.comp
        (FaithfulSMul.algebraMap_injective _ _)))
private theorem linearIndependent_functionFieldMap_basis (φ : Isogeny W₁ W₂) (f : F →+* K)
    {ι : Type*} [Finite ι] (b : Module.Basis ι φ.fieldPullback.fieldRange W₁.FunctionField) :
    LinearIndependent (φ.map f).fieldPullback.fieldRange (FunctionField.map W₁ f ∘ b) := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose h hh using fun i ↦ AlgHom.mem_fieldRange.1 (g i).2
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (W₂.map f).CoordinateRing⁰
    Finset.univ h
  choose r hr using fun i ↦ hs i (Finset.mem_univ i)
  set B := CoordinateRing.basisMonomials W₂ with hB
  set B' := CoordinateRing.basisMonomials (W₂.map f) with hB'
  let m : ℕ × Fin 2 → φ.fieldPullback.fieldRange := fun j ↦
    ⟨φ.fieldPullback (algebraMap _ _ (B j)), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩
  have hK := FunctionField.linearIndependent_map W₁ f
    (linearIndependent_smul (linearIndependent_pulledBackMonomials φ) b.linearIndependent)
  set T := Finset.univ.biUnion fun i ↦ (B'.repr (r i)).support
  have hT (i) : (B'.repr (r i)).support ⊆ T :=
    Finset.subset_biUnion_of_mem (fun i ↦ (B'.repr (r i)).support) (Finset.mem_univ i)
  have key : ∑ p ∈ T ×ˢ Finset.univ,
      B'.repr (r p.2) p.1 • FunctionField.map W₁ f (m p.1 • b p.2) = 0 := by
    have := congrArg
      ((φ.map f).fieldPullback (algebraMap _ _ (s : (W₂.map f).CoordinateRing)) * ·) hg
    simp only [mul_zero, Finset.mul_sum] at this
    rw [Finset.sum_product, Finset.sum_comm, ← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : (φ.map f).fieldPullback (algebraMap _ _ (s : (W₂.map f).CoordinateRing)) *
        (g i : (W₁.map f).FunctionField) = (φ.map f).fieldPullback (algebraMap _ _ (r i)) := by
      rw [hr i, Algebra.smul_def, map_mul, hh]
    rw [Function.comp_apply, IntermediateField.smul_def, smul_eq_mul, ← mul_assoc, hgi,
      fieldPullback_map_algebraMap, ← hB, ← hB', Finsupp.sum_of_support_subset _ (hT i)
        (fun j c ↦ c • FunctionField.map W₁ f (m j)) (fun _ _ ↦ zero_smul _ _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, Algebra.smul_def (m j), map_mul, IntermediateField.algebraMap_apply]
  have hc := linearIndependent_iff'.1 hK _ _ key
  have hr0 : r i = 0 := by
    refine B'.repr.injective (Finsupp.ext fun j ↦ ?_)
    by_cases hj : j ∈ T
    · simpa using hc (j, i) (Finset.mk_mem_product hj (Finset.mem_univ i))
    · simpa using Finsupp.notMem_support_iff.1 fun h ↦ hj (hT i h)
  have hs0 : algebraMap (W₂.map f).CoordinateRing (W₂.map f).FunctionField s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  have hh0 : h i = 0 := by
    have := hr i
    rw [hr0, map_zero, Algebra.smul_def, eq_comm, mul_eq_zero] at this
    exact this.resolve_left hs0
  exact Subtype.ext (by rw [← hh, hh0, map_zero, ZeroMemClass.coe_zero])
private theorem span_functionFieldMap_basis (φ : Isogeny W₁ W₂) (f : F →+* K) {ι : Type*}
    [Finite ι] (b : Module.Basis ι φ.fieldPullback.fieldRange W₁.FunctionField) :
    Submodule.span (φ.map f).fieldPullback.fieldRange
      (Set.range (FunctionField.map W₁ f ∘ b)) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  set M' := (φ.map f).fieldPullback.fieldRange
  set V := Submodule.span M' (Set.range (FunctionField.map W₁ f ∘ b))
  have hM (c : φ.fieldPullback.fieldRange) : FunctionField.map W₁ f c ∈ M' := by
    obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.1 c.2
    exact AlgHom.mem_fieldRange.2 ⟨FunctionField.map W₂ f z, by rw [map_fieldPullback_map, hz]⟩
  have hE (e : W₁.FunctionField) : FunctionField.map W₁ f e ∈ V := by
    rw [← b.sum_repr e, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have : FunctionField.map W₁ f (b.repr e i • b i) =
        (⟨_, hM (b.repr e i)⟩ : M') • FunctionField.map W₁ f (b i) := by
      rw [IntermediateField.smul_def, smul_eq_mul, IntermediateField.smul_def, smul_eq_mul,
        map_mul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmul (x y) (hx : x ∈ V) (hy : y ∈ V) : x * y ∈ V := by
    have hle : V * V ≤ V := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      simp only [Function.comp_apply, ← map_mul]
      exact hE _
    exact hle (Submodule.mul_mem_mul hx hy)
  let S : Subalgebra M' (W₁.map f).FunctionField := V.toSubalgebra (by simpa using hE 1) hmul
  have hfg : (Subalgebra.toSubmodule S).FG :=
    ⟨Finset.univ.image (FunctionField.map W₁ f ∘ b), by simp [S, V, Function.comp_def]⟩
  have hcoord (z : (W₁.map f).CoordinateRing) :
      algebraMap _ (W₁.map f).FunctionField z ∈ S := by
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin K _ ≤ S.restrictScalars K)
      (algebraMap_mem_adjoin_genericX_genericY (W₁.map f) z)
    rintro _ (rfl | rfl)
    · rw [← FunctionField.map_genericX]
      exact hE _
    · rw [← FunctionField.map_genericY]
      exact hE _
  rw [eq_top_iff]
  intro ω _
  obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := (W₁.map f).CoordinateRing) ω
  have hinv : (algebraMap _ (W₁.map f).FunctionField c)⁻¹ ∈ S :=
    S.inv_mem_of_algebraic (x := ⟨_, hcoord c⟩)
      (IsIntegral.of_mem_of_fg S hfg _ (hcoord c)).isAlgebraic
  rw [div_eq_mul_inv]
  exact S.mul_mem (hcoord a) hinv
@[simp]
theorem degree_map (φ : Isogeny W₁ W₂) (f : F →+* K) : (φ.map f).degree = φ.degree := by
  let b := Module.finBasis φ.fieldPullback.fieldRange W₁.FunctionField
  rw [degree_def, degree_def, Module.finrank_eq_card_basis
    (Module.Basis.mk (linearIndependent_functionFieldMap_basis φ f b)
      (span_functionFieldMap_basis φ f b).ge), Fintype.card_fin]
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
section
section
open Polynomial WeierstrassCurve.Affine
private theorem sumViaHom {A B H : Type*} [Add A] [Add B] [FunLike H A B]
    [AddHomClass H A B] (g : H) (a b : A) : g (a+b) = g a + g b := map_add g a b
private theorem diffViaHom {A B : Type*} [Field A] [Field B]
    (g : A →+* B) (a b : A) : g (a-b) = g a - g b := map_sub g a b
private theorem liftPole {A B : Type*} [Field A] [Field B]
    {v : Valuation A (WithZero (Multiplicative ℤ))} {w : Valuation B (WithZero (Multiplicative ℤ))}
    {g : A →+* B} (e : (w.comap g).IsEquiv v) {x : A} (h : 1 < v x) : 1 < w (g x) := by
  change 1 < (w.comap g) x
  exact e.one_lt_iff_one_lt.mpr h
open scoped Classical in
private theorem mapOnCoordinates {L M : Type*} [Field L] [Field M]
    {U : WeierstrassCurve L} {V : WeierstrassCurve M}
    (f : L →+* M) (e : U.map f = V)
    (P : U.toAffine.Point) (Q : V.toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : Point.xCoord Q = f (Point.xCoord P)) (hy : Point.yCoord Q = f (Point.yCoord P)) :
    Q = AddEquiv.cast (M := fun W : WeierstrassCurve M => W.toAffine.Point) e
      (Point.mapAlong f f.injective P) := by
  subst V
  rw [← Point.some_coords hp, Point.mapAlong_some, AddEquiv.cast_apply]
  exact Point.eq_of_coords hq (Point.some_ne_zero _) hx hy
namespace TauCeti.Isogeny.Hom
variable {F K L : Type*} [Field F] [Field K] [Field L]
  {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
open scoped Classical in
noncomputable def map (h : Hom W₁ W₂) (f : F →+* K) : Hom (W₁.map f) (W₂.map f) :=
  if hh : h = 0 then 0 else ofIsogeny ((toIsogeny hh).map f)
@[simp]
theorem zero_map (f : F →+* K) : (0 : Hom W₁ W₂).map f = 0 := by
  classical
  simp [map]
@[simp]
theorem ofIsogeny_map (φ : Isogeny W₁ W₂) (f : F →+* K) :
    (ofIsogeny φ).map f = ofIsogeny (φ.map f) := by
  classical
  simp [map]
@[simp]
theorem map_coordinateRingMap (h : Hom W₁ W₂) (f : F →+* K) (z : W₂.CoordinateRing) :
    (h.map f).toNonUnitalAlgHom (CoordinateRing.map W₂ f z) =
      FunctionField.map W₁ f (h.toNonUnitalAlgHom z) := by
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩ <;> simp
theorem map_injective (f : F →+* K) :
    Function.Injective (fun h : Hom W₁ W₂ ↦ h.map f) := by
  intro h h' hh
  apply Hom.ext
  apply NonUnitalAlgHom.ext
  intro z
  apply (FunctionField.map W₁ f).injective
  simpa using congrArg
    (fun g : Hom (W₁.map f) (W₂.map f) ↦
      g.toNonUnitalAlgHom (CoordinateRing.map W₂ f z)) hh
@[simp]
theorem map_inj (f : F →+* K) {h h' : Hom W₁ W₂} : h.map f = h'.map f ↔ h = h' :=
  (map_injective f).eq_iff
@[simp]
theorem map_eq_zero_iff (h : Hom W₁ W₂) (f : F →+* K) : h.map f = 0 ↔ h = 0 := by
  rw [← zero_map f, map_inj]
@[simp]
theorem comp_map (g : Hom W₂ W₃) (h : Hom W₁ W₂) (f : F →+* K) :
    (g.comp h).map f = (g.map f).comp (h.map f) := by
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · simp
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩ <;> simp
@[simp]
theorem degree_map (h : Hom W₁ W₂) (f : F →+* K) : (h.map f).degree = h.degree := by
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩ <;> simp
@[simp]
theorem id_map (W : WeierstrassCurve.Affine F) (f : F →+* K) :
    (id W).map f = id (W.map f) := by
  simp [id_def]
@[simp]
theorem map_id (h : Hom W₁ W₂) : h.map (RingHom.id F) = h := by
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩
  · exact zero_map _
  · rw [ofIsogeny_map]
    exact congrArg ofIsogeny (Isogeny.map_id φ)
@[simp]
theorem map_map (h : Hom W₁ W₂) (f : F →+* K) (g : K →+* L) :
    (h.map f).map g = h.map (g.comp f) := by
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩
  · rw [zero_map]
    exact (zero_map g).trans (zero_map (g.comp f)).symm
  · simp only [ofIsogeny_map]
    exact congrArg ofIsogeny (Isogeny.map_map φ f g)
section Additive
variable [W₂.IsElliptic]
open scoped Classical in
@[simp]
theorem tautologicalPoint_map (h : Hom W₁ W₂) (f : F →+* K) :
    (h.map f).tautologicalPoint =
      AddEquiv.cast (M := fun V : WeierstrassCurve (W₁.map f).FunctionField ↦ V.toAffine.Point)
        (i := (W₂⁄W₁.FunctionField).map (FunctionField.map W₁ f))
        (j := (W₂.map f)⁄(W₁.map f).FunctionField)
        (FunctionField.map_map_algebraMap W₁ f W₂)
        (Point.mapAlong (W := W₂⁄W₁.FunctionField)
          (FunctionField.map W₁ f) (FunctionField.map W₁ f).injective
          h.tautologicalPoint) := by
  classical
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩
  · rw [zero_map, tautologicalPoint_zero, tautologicalPoint_zero, Point.mapAlong_zero,
      map_zero]
  rw [ofIsogeny_map, tautologicalPoint_ofIsogeny, tautologicalPoint_ofIsogeny]
  refine mapOnCoordinates (FunctionField.map W₁ f) (FunctionField.map_map_algebraMap W₁ f W₂)
    φ.pullback.tautologicalPoint (φ.map f).pullback.tautologicalPoint
    (CoordinatePullback.tautologicalPoint_ne_zero _) (CoordinatePullback.tautologicalPoint_ne_zero _) ?_ ?_
  · exact (CoordinatePullback.xCoord_tautologicalPoint (φ.map f).pullback).trans
      ((φ.pullback.map_of_X f).trans (congrArg (FunctionField.map W₁ f)
        (CoordinatePullback.xCoord_tautologicalPoint φ.pullback).symm))
  · exact (CoordinatePullback.yCoord_tautologicalPoint (φ.map f).pullback).trans
      ((φ.pullback.map_root f).trans (congrArg (FunctionField.map W₁ f)
        (CoordinatePullback.yCoord_tautologicalPoint φ.pullback).symm))
@[simp]
theorem map_add (h h' : Hom W₁ W₂) (f : F →+* K) :
    (h + h').map f = h.map f + h'.map f := by
  classical
  let := (FunctionField.map W₁ f).toAlgebra
  apply tautologicalPoint_injective
  simp only [tautologicalPoint_map, tautologicalPoint_add]
  erw [Point.mapAlong_eq_map (F := W₁.FunctionField) (K := (W₁.map f).FunctionField),
    Point.mapAlong_eq_map (F := W₁.FunctionField) (K := (W₁.map f).FunctionField),
    Point.mapAlong_eq_map (F := W₁.FunctionField) (K := (W₁.map f).FunctionField),
    sumViaHom, sumViaHom]
noncomputable def mapAddHom (f : F →+* K) : Hom W₁ W₂ →+ Hom (W₁.map f) (W₂.map f) where
  toFun h := h.map f
  map_zero' := zero_map f
  map_add' h h' := map_add h h' f
@[simp]
theorem mapAddHom_apply (f : F →+* K) (h : Hom W₁ W₂) : mapAddHom f h = h.map f := (rfl)
@[simp]
theorem map_neg (h : Hom W₁ W₂) (f : F →+* K) : (-h).map f = -(h.map f) :=
  (mapAddHom f).map_neg h
@[simp]
theorem map_sub (h h' : Hom W₁ W₂) (f : F →+* K) :
    (h - h').map f = h.map f - h'.map f :=
  (mapAddHom f).map_sub h h'
@[simp]
theorem map_zsmul (n : ℤ) (h : Hom W₁ W₂) (f : F →+* K) :
    (n • h).map f = n • h.map f :=
  (mapAddHom f).map_zsmul n h
@[simp]
theorem map_nsmul (n : ℕ) (h : Hom W₁ W₂) (f : F →+* K) :
    (n • h).map f = n • h.map f :=
  (mapAddHom f).map_nsmul n h
end Additive
section PointMap
variable [DecidableEq F] [DecidableEq K] [W₁.IsElliptic] [W₂.IsElliptic]
@[simp]
theorem pointMap_map (h : Hom W₁ W₂) (f : F →+* K) (P : W₁.Point) :
    (h.map f).pointMap (P.mapAlong f f.injective) = (h.pointMap P).mapAlong f f.injective := by
  rcases P with _ | ⟨a, b, hP⟩
  · rw [← Point.zero_def, Point.mapAlong_zero, pointMap_zero, pointMap_zero, Point.mapAlong_zero]
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩
  · rw [zero_map, zero_pointMap, zero_pointMap, Point.mapAlong_zero]
  have he := W₁.isEquiv_comap_pointPlace_map f hP.1
  have hQ := (pointMap_eq_iff (f := ofIsogeny φ) (P := .some a b hP)).mp rfl
  generalize (ofIsogeny φ).pointMap (.some a b hP) = Q at hQ ⊢
  rw [ofIsogeny_map, pointMap_eq_iff, Point.mapAlong_some, tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _),
    coe_pointEquivDegreeOnePlace_some]
  rw [tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _),
    coe_pointEquivDegreeOnePlace_some] at hQ
  rcases Q with _ | ⟨c, d, hc⟩
  · rw [← Point.zero_def, Point.mapAlong_zero, map_zero, map_zero, sub_zero, mem_polePoints_iff,
      Point.xCoord_some]
    rw [← Point.zero_def, map_zero, map_zero, sub_zero, mem_polePoints_iff,
      Point.xCoord_some] at hQ
    simp only [CoordinatePullback.xCoord_tautologicalPoint, Isogeny.map_pullback,
      CoordinatePullback.map_of_X] at hQ ⊢
    exact Or.inr (liftPole he (hQ.resolve_left (Point.some_ne_zero _)))
  · rw [Point.mapAlong_some, Point.equivBaseChangeSelf_some,
      some_sub_baseChange_mem_polePoints_iff]
    rw [Point.equivBaseChangeSelf_some, some_sub_baseChange_mem_polePoints_iff] at hQ
    simp only [CoordinatePullback.xCoord_tautologicalPoint,
      CoordinatePullback.yCoord_tautologicalPoint, Isogeny.map_pullback,
      CoordinatePullback.map_of_X, CoordinatePullback.map_root] at hQ ⊢
    have h₁ := he.lt_one_iff_lt_one.mpr hQ.1
    have h₂ := he.lt_one_iff_lt_one.mpr hQ.2
    rw [Valuation.comap_apply, diffViaHom, FunctionField.map_algebraMap] at h₁ h₂
    exact ⟨h₁, h₂⟩
theorem pointMap_cast {V₁ V₁' V₂ V₂' : WeierstrassCurve K} [V₁.IsElliptic]
    [V₂.IsElliptic] [V₁'.IsElliptic] [V₂'.IsElliptic] (e₁ : V₁ = V₁') (e₂ : V₂ = V₂')
    {h : Hom V₁.toAffine V₂.toAffine} {h' : Hom V₁'.toAffine V₂'.toAffine} (hh : HEq h h')
    (P : V₁.toAffine.Point) :
    h'.pointMap (cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₁) P) =
      cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₂) (h.pointMap P) := by
  subst e₁ e₂
  cases eq_of_heq hh
  rfl
omit [DecidableEq F] in
theorem pointMap_map_algebraMap_map {L M : Type*} [Field L] [Field M] [Algebra F L] [Algebra F M]
    [DecidableEq L] [DecidableEq M] (h : Hom W₁ W₂) (σ : L →ₐ[F] M)
    (P : (W₁⁄L).toAffine.Point) :
    (h.map (algebraMap F M)).pointMap (Point.map σ P) =
      Point.map σ ((h.map (algebraMap F L)).pointMap P) := by
  classical
  refine (congrArg _ (Point.map_eq_cast_mapAlong σ P)).trans ?_
  refine (pointMap_cast (W₁.map_baseChange σ) (W₂.map_baseChange σ)
    (h := (h.map (algebraMap F L)).map (σ : L →+* M)) ?_ _).trans ?_
  · rw [map_map]
    exact congr_arg_heq (fun g ↦ h.map g) σ.comp_algebraMap
  · exact (congrArg _ (pointMap_map _ _ P)).trans (Point.map_eq_cast_mapAlong σ _).symm
end PointMap
end TauCeti.Isogeny.Hom
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
@[simp]
theorem ncard_fiber_toPointHom_eq_degree (Q : W₂.Point) :
    {P : W₁.Point | φ.toPointHom P = Q}.ncard = φ.degree := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  let vQ := (pointEquivDegreeOnePlace W₂ Q).1
  let f := fun P : W₁.Point ↦ (pointEquivDegreeOnePlace W₁ P).1
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (pointEquivDegreeOnePlace W₁).injective
  have hbij : Set.BijOn f {P | φ.toPointHom P = Q}
      {v : Place F W₁.FunctionField | v.restrict F W₂.FunctionField = vQ} := by
    refine ⟨?_, hf.injOn, ?_⟩
    · intro P hP
      rw [Set.mem_ofPred_eq, ← φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl), hP]
    · intro v hv
      have hdeg : v.degree = 1 := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree F W₂.FunctionField v, hv,
          (pointEquivDegreeOnePlace W₂ Q).2, one_mul]
        exact (φ.isSplitCompletely (fun _ ↦ rfl) vQ).relativeDegree_eq_one hv
      let P := (pointEquivDegreeOnePlace W₁).symm ⟨v, hdeg⟩
      have hP : f P = v := by simp [f, P]
      refine ⟨P, ?_, hP⟩
      apply (pointEquivDegreeOnePlace W₂).injective
      apply Subtype.ext
      rw [φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl)]
      dsimp only [f] at hP
      rw [hP]
      exact hv
  exact hbij.ncard_eq.trans (φ.ncard_setOf_restrict_eq_degree (fun _ ↦ rfl) vQ)
theorem finite_setOf_toPointHom_eq (Q : W₂.Point) : {P : W₁.Point | φ.toPointHom P = Q}.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [φ.ncard_fiber_toPointHom_eq_degree Q]; exact φ.degree_ne_zero)
theorem toPointHom_surjective : Function.Surjective φ.toPointHom := by
  intro Q
  exact Set.nonempty_of_ncard_ne_zero (s := {P : W₁.Point | φ.toPointHom P = Q}) (by
    rw [φ.ncard_fiber_toPointHom_eq_degree Q]
    exact φ.degree_pos.ne')
@[simp] theorem card_ker_toPointHom_eq_degree : Nat.card φ.toPointHom.ker = φ.degree := by
  rw [← φ.ncard_fiber_toPointHom_eq_degree 0, ← Nat.card_coe_set_eq]
  exact (φ.toPointHom.card_fiber_eq_card_ker (map_zero φ.toPointHom)).symm
instance finite_ker_toPointHom : Finite φ.toPointHom.ker :=
  Nat.finite_of_card_ne_zero (φ.card_ker_toPointHom_eq_degree ▸ φ.degree_ne_zero)
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
section
section
open Polynomial WeierstrassCurve.Affine
namespace TauCeti
variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
namespace Isogeny
private theorem towerValuations {A B C : Type*} [Field A] [Field B] [Field C]
    (v : Valuation A (WithZero (Multiplicative ℤ)))
    (w : Valuation B (WithZero (Multiplicative ℤ)))
    (u : Valuation C (WithZero (Multiplicative ℤ)))
    (f : B →+* A) (g : C →+* B) (j : C →+* A)
    (hv : (v.comap f).IsEquiv w) (hu : (v.comap j).IsEquiv u)
    (hc : ∀ z, f (g z) = j z) : (w.comap g).IsEquiv u := by
  have h : (v.comap f).comap g = v.comap j :=
    Valuation.ext fun z => congrArg v (hc z)
  exact (Valuation.IsEquiv.comap g hv.symm).trans (h.symm ▸ hu)
theorem existsUnique_comp_eq_iff_fieldRange_le (φ : Isogeny W₁ W₂) (ψ : Isogeny W₁ W₃) :
    (∃! χ : Isogeny W₂ W₃, χ.comp φ = ψ) ↔
      ψ.fieldPullback.fieldRange ≤ φ.fieldPullback.fieldRange := by
  constructor
  · rintro ⟨χ, rfl, -⟩
    rintro z ⟨w, rfl⟩
    exact ⟨χ.fieldPullback w, by simp⟩
  · intro hle
    set σ : W₃.FunctionField →ₐ[F] W₂.FunctionField :=
      (AlgEquiv.ofInjectiveField φ.fieldPullback).symm.toAlgHom.comp
        (ψ.fieldPullback.codRestrict φ.fieldPullback.fieldRange.toSubalgebra
          fun z ↦ hle ⟨z, rfl⟩)
    have hcomp : ∀ z, φ.fieldPullback (σ z) = ψ.fieldPullback z := fun z ↦ by
      have := (AlgEquiv.ofInjectiveField φ.fieldPullback).apply_symm_apply
        ⟨ψ.fieldPullback z, hle ⟨z, rfl⟩⟩
      exact congrArg Subtype.val this
    have hplace : ((infinityPlace W₂).comap σ.toRingHom).IsEquiv (infinityPlace W₃) := by
      exact towerValuations (infinityPlace W₁) (infinityPlace W₂) (infinityPlace W₃)
        φ.fieldPullback.toRingHom σ.toRingHom ψ.fieldPullback.toRingHom
        (Isogeny.isEquiv_comap_infinityPlace φ) (Isogeny.isEquiv_comap_infinityPlace ψ) hcomp
    set χ : Isogeny W₂ W₃ :=
      ⟨σ.comp (IsScalarTower.toAlgHom F W₃.CoordinateRing W₃.FunctionField),
        (CoordinatePullback.mapsInfinity_iff_isEquiv_comap_infinityPlace σ).2 hplace⟩
    have hfactor : χ.comp φ = ψ := by
      refine Isogeny.ext (AlgHom.ext fun c ↦ ?_)
      rw [comp_pullback]
      exact (hcomp _).trans (fieldPullback_algebraMap ψ c)
    exact ⟨χ, hfactor, fun _ h ↦ comp_right_injective φ (h.trans hfactor.symm)⟩
theorem existsUnique_comp_eq_iff_ker_le [DecidableEq F] [W₁.IsElliptic]
    {φ : Isogeny W₁ W₂} (hφ : Nat.card φ.ker = φ.degree) (ψ : Isogeny W₁ W₃) :
    (∃! χ : Isogeny W₂ W₃, χ.comp φ = ψ) ↔ φ.ker ≤ ψ.ker := by
  rw [existsUnique_comp_eq_iff_fieldRange_le]
  refine ⟨fun h ↦ by rw [ker_def, ker_def]; exact translationFixingSubgroup_antitone W₁ h,
    fun h ↦ ?_⟩
  calc ψ.fieldPullback.fieldRange ≤ translationFixedField W₁ ψ.ker :=
        by rw [ker_def]; exact le_translationFixedField_translationFixingSubgroup W₁ _
    _ ≤ translationFixedField W₁ φ.ker := translationFixedField_antitone W₁ h
    _ ≤ φ.fieldPullback.fieldRange := (card_ker_eq_degree_iff φ).1 hφ
theorem exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one
    (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1) :
    ∃ χ : Isogeny W₂ W₁, χ.comp φ = id W₁ ∧ φ.comp χ = id W₂ := by
  have htop : φ.fieldPullback.fieldRange = ⊤ :=
    AlgHom.fieldRange_eq_top.2 ((degree_eq_one_iff φ).1 hφ)
  obtain ⟨χ, hχ, -⟩ :=
    (existsUnique_comp_eq_iff_fieldRange_le φ (id W₁)).2 (le_trans le_top htop.ge)
  refine ⟨χ, hχ, comp_right_injective φ ?_⟩
  simp [comp_assoc, hχ]
end Isogeny
end TauCeti
end
end
