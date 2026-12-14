import Mathlib.Algebra.Ring.Subgroup
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.PurelyInseparable.Tower
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Relrank
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.ComputeDegree

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.Algebra.Ring.Subgroup
section
section
open scoped Pointwise
section
namespace TauCeti
end TauCeti
open TauCeti
variable {R : Type*} [NonUnitalNonAssocRing R]
theorem AddSubgroup.closure_mul_closure (S T : Set R) :
    AddSubgroup.closure S * AddSubgroup.closure T = AddSubgroup.closure (S * T) := by
  apply AddSubgroup.toAddSubmonoid_injective
  simp only [AddSubgroup.mul_toAddSubmonoid, AddSubgroup.closure_toAddSubmonoid,
    AddSubmonoid.closure_union, AddSubmonoid.closure_neg,
    AddSubmonoid.sup_mul, AddSubmonoid.mul_sup, AddSubmonoid.closure_mul_closure,
    neg_mul, mul_neg, AddSubmonoid.neg_sup, neg_neg, sup_idem, sup_comm]
theorem TauCeti.AddSubgroup.mul_mem_closure_of_mul_mem {R : Type*} [NonUnitalNonAssocRing R] {s : Set R}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ AddSubgroup.closure s) {x y : R}
    (hx : x ∈ AddSubgroup.closure s) (hy : y ∈ AddSubgroup.closure s) :
    x * y ∈ AddSubgroup.closure s := by
  induction hx, hy using AddSubgroup.closure_induction₂ with
  | mem x y hx hy => exact hs x hx y hy
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hx hy => simpa [add_mul] using AddSubgroup.add_mem _ hx hy
  | add_right _ _ _ _ _ _ hx hy => simpa [mul_add] using AddSubgroup.add_mem _ hx hy
  | neg_left _ _ _ _ hx => simpa [neg_mul] using AddSubgroup.neg_mem _ hx
  | neg_right _ _ _ _ hx => simpa [mul_neg] using AddSubgroup.neg_mem _ hx
theorem Subring.toAddSubgroup_closure_of_one_mem_of_mul_mem {R : Type*} [NonAssocRing R]
    {s : Set R}
    (h1 : (1 : R) ∈ AddSubgroup.closure s)
    (hmul : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ AddSubgroup.closure s) :
    (Subring.closure s).toAddSubgroup = AddSubgroup.closure s := by
  refine le_antisymm (fun x hx => ?_) ((AddSubgroup.closure_le _).2 fun x hx => ?_)
  · rw [Subring.mem_toAddSubgroup] at hx
    induction hx using Subring.closure_induction with
    | mem x hx => exact AddSubgroup.subset_closure hx
    | zero => exact zero_mem _
    | one => exact h1
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | neg _ _ hx => exact neg_mem hx
    | mul _ _ _ _ hx hy => exact AddSubgroup.mul_mem_closure_of_mul_mem hmul hx hy
  · exact Subring.mem_toAddSubgroup.2 (Subring.subset_closure hx)
theorem Subring.toAddSubgroup_sup_eq_mul {R : Type*} [Ring R] (S T : Subring R)
    (hcomm : ∀ s ∈ S, ∀ t ∈ T, Commute s t) :
    (S ⊔ T).toAddSubgroup = S.toAddSubgroup * T.toAddSubgroup := by
  have hclosure : Subring.closure ((S : Set R) * (T : Set R)) = S ⊔ T := by
    refine le_antisymm (Subring.closure_le.2 ?_) (sup_le ?_ ?_)
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      have hS : S ≤ S ⊔ T := le_sup_left
      have hT : T ≤ S ⊔ T := le_sup_right
      exact (S ⊔ T).mul_mem (hS hs) (hT ht)
    · intro s hs
      exact Subring.subset_closure ⟨s, hs, 1, T.one_mem, mul_one s⟩
    · intro t ht
      exact Subring.subset_closure ⟨1, S.one_mem, t, ht, one_mul t⟩
  rw [← hclosure, ← AddSubgroup.closure_eq S.toAddSubgroup,
    ← AddSubgroup.closure_eq T.toAddSubgroup, AddSubgroup.closure_mul_closure]
  apply Subring.toAddSubgroup_closure_of_one_mem_of_mul_mem
  · exact AddSubgroup.subset_closure ⟨1, S.one_mem, 1, T.one_mem, one_mul 1⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    apply AddSubgroup.subset_closure
    refine ⟨s * s', S.mul_mem hs hs', t * t', T.mul_mem ht ht', ?_⟩
    calc
      (s * s') * (t * t') = s * (s' * t) * t' := by simp only [mul_assoc]
      _ = s * (t * s') * t' := by rw [(hcomm s' hs' t ht).eq]
      _ = (s * t) * (s' * t') := by simp only [mul_assoc]
def AddSubgroup.multiplierRing {R : Type*} [Ring R] (W : AddSubgroup R) : Subring R :=
  { carrier := {x | ∀ z ∈ W, x * z ∈ W}, add_mem' hx hy z hz := by
      rw [add_mul]
      exact add_mem (hx z hz) (hy z hz)
    one_mem' z hz := by rwa [one_mul]
    mul_mem' hx hy z hz := by
      rw [mul_assoc]
      exact hx _ (hy z hz)
    zero_mem' z _ := by
      rw [zero_mul]
      exact zero_mem W
    neg_mem' hx z hz := by
      rw [neg_mul]
      exact neg_mem (hx z hz)
  }
@[simp]
theorem AddSubgroup.mem_multiplierRing {R : Type*} [Ring R] {W : AddSubgroup R} {x : R} :
    x ∈ W.multiplierRing ↔ ∀ z ∈ W, x * z ∈ W :=
  Iff.rfl
theorem Subring.toAddSubgroup_closure_eq_of_one_mem_of_subset_of_left_mul_mem
    {R : Type*} [Ring R] {s t : Set R}
    (h1 : (1 : R) ∈ AddSubgroup.closure t) (ht : t ⊆ Subring.closure s)
    (hmul : ∀ x ∈ s, ∀ y ∈ t, x * y ∈ AddSubgroup.closure t) :
    (Subring.closure s).toAddSubgroup = AddSubgroup.closure t := by
  have hstable {x y : R} (hx : x ∈ s) (hy : y ∈ AddSubgroup.closure t) :
      x * y ∈ AddSubgroup.closure t := by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact hmul x hx y hy
    | zero => simp
    | add y z _ _ hy hz => simpa only [mul_add] using add_mem hy hz
    | neg y _ hy => simpa only [mul_neg] using neg_mem hy
  have hle : Subring.closure s ≤ (AddSubgroup.closure t).multiplierRing :=
    Subring.closure_le.2 fun _ hx => AddSubgroup.mem_multiplierRing.2 fun _ hy => hstable hx hy
  refine le_antisymm (fun x hx => ?_)
    ((AddSubgroup.closure_le _).2 fun _ hx => Subring.mem_toAddSubgroup.2 (ht hx))
  simpa only [mul_one] using AddSubgroup.mem_multiplierRing.mp (hle hx) 1 h1
end
end
end

-- TauCeti.RingTheory.Ideal.Operations
section
section
open scoped Pointwise
namespace Ideal
variable {R : Type*} [Ring R] {I J : Ideal R} {S T : Set R}
theorem toAddSubgroup_mul_eq_closure_mul
    (hI : I.toAddSubgroup = AddSubgroup.closure S)
    (hJ : J.toAddSubgroup = AddSubgroup.closure T) :
    (I * J).toAddSubgroup = AddSubgroup.closure (S * T) := by
  apply AddSubgroup.toAddSubmonoid_injective
  rw [Submodule.toAddSubgroup_toAddSubmonoid, Submodule.mul_toAddSubmonoid,
    ← Submodule.toAddSubgroup_toAddSubmonoid I, ← Submodule.toAddSubgroup_toAddSubmonoid J,
    hI, hJ, ← AddSubgroup.mul_toAddSubmonoid,
    AddSubgroup.closure_mul_closure]
section Mul
variable {R : Type*} [Semiring R] {I J : Ideal R}
theorem eq_one_of_mul_eq_one [I.IsTwoSided] (h : I * J = 1) : I = 1 := by
  rw [Ideal.one_eq_top] at h ⊢
  exact eq_top_mono Ideal.mul_le_left h
end Mul
section CommSemiring
variable {R : Type*} [CommSemiring R]
theorem smul_top_eq_comap_mul (I J : Ideal R) :
    J • (⊤ : Submodule R I) = Submodule.comap I.subtype (I * J) := by
  ext x
  simp only [Submodule.mem_smul_top_iff, Submodule.mem_comap, Submodule.coe_subtype,
    Ideal.smul_eq_mul, mul_comm J I]
theorem smul_top_eq_top_of_isIdempotentElem {I : Ideal R} (hI : IsIdempotentElem I) :
    I • (⊤ : Submodule R I) = ⊤ := by
  apply Submodule.map_injective_of_injective I.injective_subtype
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul, hI.eq]
theorem span_range_fin_two_eq_top_iff (v : Fin 2 → R) :
    span (Set.range v) = ⊤ ↔ IsCoprime (v 0) (v 1) := by
  have hv : Set.range v = {v 0, v 1} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [hv, span_insert, sup_eq_top_iff_isCoprime]
theorem mem_span_pair_sq {u v f : R} :
    f ∈ span {u, v} ^ 2 ↔ ∃ a b c, a * u ^ 2 + b * u * v + c * v ^ 2 = f := by
  rw [sq, span_pair_mul_span_pair]
  constructor
  · intro hf
    obtain ⟨p, z₁, hz₁, h₁⟩ := mem_span_insert.1 hf
    obtain ⟨q, z₂, hz₂, h₂⟩ := mem_span_insert.1 hz₁
    obtain ⟨r, z₃, hz₃, h₃⟩ := mem_span_insert.1 hz₂
    obtain ⟨t, h₄⟩ := mem_span_singleton'.1 hz₃
    exact ⟨p, q + r, t, by rw [h₁, h₂, h₃, ← h₄]; ring⟩
  · rintro ⟨a, b, c, rfl⟩
    refine add_mem (add_mem ?_ ?_) ?_
    · rw [sq]
      exact mul_mem_left _ _ (subset_span (by simp))
    · rw [mul_assoc]
      exact mul_mem_left _ _ (subset_span (by simp))
    · rw [sq]
      exact mul_mem_left _ _ (subset_span (by simp))
theorem mem_span_range_fin_two_sq_iff (v : Fin 2 → R) {x : R} :
    x ∈ span (Set.range v) ^ 2 ↔ ∃ a b c : R, x = a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2 := by
  have hv : Set.range v = {v 0, v 1} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [hv, sq, span_pair_mul_span_pair, mul_comm (v 1) (v 0), Set.insert_idem,
    Submodule.mem_span_triple]
  simp only [smul_eq_mul, sq, mul_assoc, eq_comm (a := x)]
end CommSemiring
section Pi
variable {R : Type*} [Semiring R] {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)]
theorem smul_top_eq_top_of_pi (I : Ideal R) (h : I • (⊤ : Submodule R (∀ i, M i)) = ⊤) (i : ι) :
    I • (⊤ : Submodule R (M i)) = ⊤ := by
  have := congrArg (Submodule.map (LinearMap.proj (R := R) (φ := M) i)) h
  rwa [Submodule.map_smul'', Submodule.map_top,
    LinearMap.range_eq_top.mpr (Function.surjective_eval i)] at this
end Pi
end Ideal
namespace Submodule
variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V]
  [Module R V] [Module A V] [IsScalarTower R A V]
theorem mem_span_algebraMap_smul_iff (N : Submodule A V) (x : R) {v : V} :
    v ∈ Ideal.span {algebraMap R A x} • N ↔ ∃ w ∈ N, x • w = v := by
  constructor
  · intro hv
    refine Submodule.smul_induction_on hv (fun r hr w hw ↦ ?_)
      fun _ _ ⟨w, hw, h⟩ ⟨w', hw', h'⟩ ↦
        ⟨w + w', N.add_mem hw hw', by rw [smul_add, h, h']⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    exact ⟨a • w, N.smul_mem a hw, by rw [mul_smul, algebraMap_smul, smul_comm]⟩
  · rintro ⟨w, hw, rfl⟩
    rw [← algebraMap_smul A]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hw
end Submodule
namespace Submodule
variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]
theorem mem_span_range_smul_top_iff_exists_fun {f : ι → R} {x : M} :
    x ∈ Ideal.span (Set.range f) • (⊤ : Submodule R M) ↔ ∃ m : ι → M, ∑ i, f i • m i = x := by
  rw [span_smul_eq, ← LinearMap.range_id, ← range_lsum_smul, LinearMap.mem_range,
    Finsupp.equivFunOnFinite.exists_congr_left]
  simp [Finsupp.sum_fintype]
end Submodule
namespace IsSMulRegular
variable {R : Type*} [Semiring R] {a b : R}
theorem of_span_singleton_le (hb : IsSMulRegular R b) (h : Ideal.span {b} ≤ Ideal.span {a}) :
    IsSMulRegular R a := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self b))
  rw [← hr] at hb
  exact hb.of_mul
theorem span_singleton_mul_right_mono {R : Type*} [CommSemiring R] {a : R}
    (ha : IsSMulRegular R a) {I J : Ideal R} :
    Ideal.span {a} * I ≤ Ideal.span {a} * J ↔ I ≤ J := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, hyx⟩ := (Submodule.mem_span_algebraMap_smul_iff J a).mp (by
      simpa only [Algebra.algebraMap_self_apply, Ideal.smul_eq_mul] using
        h (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hx))
    exact ha hyx ▸ hy
  · exact Ideal.mul_mono_right
theorem span_singleton_mul_right_inj {R : Type*} [CommSemiring R] {a : R}
    (ha : IsSMulRegular R a) {I J : Ideal R} :
    Ideal.span {a} * I = Ideal.span {a} * J ↔ I = J := by
  simp only [le_antisymm_iff, ha.span_singleton_mul_right_mono]
end IsSMulRegular
namespace Ideal
section Span
variable {R : Type*} [Semiring R] {a : R} {S S' : Set R}
theorem span_insert_eq_top_of_subset (hsub : S ⊆ insert a S')
    (hspan : Ideal.span (insert a S) = ⊤) : Ideal.span (insert a S') = ⊤ :=
  eq_top_mono (Ideal.span_mono <| Set.insert_subset (Set.mem_insert _ _) hsub) hspan
theorem span_singleton_pow_sup_span_singleton_pow (a : R) (j m : ℕ) :
    span {a ^ j} ⊔ span {a ^ m} = span {a ^ min j m} := by
  rcases le_total j m with h | h
  · rw [min_eq_left h, sup_eq_left, span_singleton_le_iff_mem, mem_span_singleton']
    exact ⟨a ^ (m - j), pow_sub_mul_pow a h⟩
  · rw [min_eq_right h, sup_eq_right, span_singleton_le_iff_mem, mem_span_singleton']
    exact ⟨a ^ (j - m), pow_sub_mul_pow a h⟩
theorem coe_span_subset_of_forall_mul_mem {U : AddSubmonoid R} (h : ∀ x ∈ S, ∀ r : R, r * x ∈ U) :
    (span S : Set R) ⊆ U := by
  intro y hy
  have hy' : y ∈ (Submodule.span R S).toAddSubmonoid := hy
  rw [Submodule.span_eq_closure] at hy'
  refine (AddSubmonoid.closure_le (S := U)).mpr ?_ hy'
  rintro _ ⟨r, -, x, hx, rfl⟩
  exact h x hx r
variable {A : Type*} [Semiring A] {s : Set A}
theorem isTwoSided_span_of_subset_center (hs : s ⊆ Set.center A) :
    (Ideal.span s).IsTwoSided where
  mul_mem_of_left b hz := by
    refine Submodule.span_induction (p := fun z _ ↦ z * b ∈ Ideal.span s)
      (fun z hz ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ ?_)
      (fun c x _ hx ↦ ?_) hz
    · rw [← (Semigroup.mem_center_iff.mp (hs hz) b)]
      exact Ideal.mul_mem_left _ b (Ideal.subset_span hz)
    · rw [add_mul]
      exact Ideal.add_mem _ hx hy
    · rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ c hx
end Span
end Ideal
namespace LinearMap
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
theorem apply_mem_of_mem_smul_top (f : M →ₗ[R] R) {I : Ideal R} [I.IsTwoSided] {x : M}
    (hx : x ∈ I • (⊤ : Submodule R M)) : f x ∈ I := by
  have := Submodule.smul_top_le_comap_smul_top I f hx
  rwa [Submodule.mem_comap, smul_eq_mul, Ideal.mul_top] at this
end LinearMap
namespace Module.Basis
variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
theorem mem_smul_top_iff (b : Basis ι R M) {I : Ideal R} [I.IsTwoSided] {x : M} :
    x ∈ I • (⊤ : Submodule R M) ↔ ∀ i, b.repr x i ∈ I := by
  refine ⟨fun hx i ↦ LinearMap.apply_mem_of_mem_smul_top (b.coord i) hx, fun hx ↦ ?_⟩
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hx i) Submodule.mem_top
end Module.Basis
universe u
instance (priority := low) Ideal.isTwoSided_sup {R : Type u} [Semiring R] (I J : Ideal R)
    [I.IsTwoSided] [J.IsTwoSided] : (I ⊔ J).IsTwoSided where
  mul_mem_of_left b ha := by
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul]
    exact Submodule.add_mem _ (Ideal.mem_sup_left (I.mul_mem_right b hi))
      (Ideal.mem_sup_right (J.mul_mem_right b hj))
theorem Ideal.sup_pow_le_sup_pow_right {R : Type u} [Semiring R] (I J : Ideal R)
    [I.IsTwoSided] (n : ℕ) :
    (I ⊔ J) ^ n ≤ I ⊔ J ^ n := by
  induction n with
  | zero =>
      rw [Submodule.pow_zero, Submodule.pow_zero]
      exact le_sup_right
  | succ n ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      refine (Ideal.mul_mono_left ih).trans ?_
      rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      exact sup_le
        (sup_le (Ideal.mul_le_left.trans le_sup_left)
          (Ideal.mul_le_left.trans le_sup_left))
        (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)
theorem Ideal.span_pair_pow_eq_span_singleton {R : Type u} [Ring R] {x z t : R} {n : ℕ}
    [(Ideal.span {x, z}).IsTwoSided] [(Ideal.span {z}).IsTwoSided]
    (hz : z * (1 - t) = x ^ n) (ht : t ∈ Ideal.span {x, z}) :
    Ideal.span {x, z} ^ n = Ideal.span {z} := by
  refine le_antisymm ?_ ?_
  · have hpow (k : ℕ) : Ideal.span {x, z} ^ k ≤ Ideal.span {x ^ k} ⊔ Ideal.span {z} := by
      induction k with
      | zero => simp [Submodule.pow_zero]
      | succ k ih =>
        calc Ideal.span {x, z} ^ (k + 1) =
            Ideal.span {x, z} ^ k * (Ideal.span {x} ⊔ Ideal.span {z}) := by
              rw [Submodule.pow_succ, ← Ideal.span_insert]
          _ = Ideal.span {x, z} ^ k * Ideal.span {x} ⊔
              Ideal.span {x, z} ^ k * Ideal.span {z} := Ideal.mul_sup _ _ _
          _ ≤ Ideal.span {x ^ (k + 1)} ⊔ Ideal.span {z} := by
            refine sup_le ?_ (Ideal.mul_le_right.trans le_sup_right)
            intro y hy
            obtain ⟨a, ha, rfl⟩ := Ideal.mem_mul_span_singleton.mp hy
            obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp (ih ha)
            obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
            rw [add_mul, mul_assoc, ← pow_succ]
            exact add_mem
              (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
              (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hc))
    refine (hpow n).trans (sup_le ?_ le_rfl)
    rw [Ideal.span_singleton_le_iff_mem, ← hz]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z)
  · have hz' : x ^ n * ∑ i ∈ Finset.range n, t ^ i + z * t ^ n = z := by
      rw [← hz, mul_assoc, mul_neg_geom_sum]
      simp [mul_sub]
    have hxm : x ∈ Ideal.span {x, z} := Ideal.subset_span (Set.mem_insert x _)
    rw [Ideal.span_singleton_le_iff_mem]
    suffices x ^ n * ∑ i ∈ Finset.range n, t ^ i + z * t ^ n ∈ Ideal.span {x, z} ^ n by
      rwa [hz'] at this
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxm n))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ht n))
theorem Ideal.span_pair_sq_eq_span_singleton_of_isCoprime {R : Type u} [CommSemiring R]
    {z x m : R} (hx : x ^ 2 = z * m) (hm : IsCoprime z m) :
    Ideal.span {z, x} ^ 2 = Ideal.span {z} := by
  refine le_antisymm ?_ ?_
  · rw [sq, Ideal.span_pair_mul_span_pair, Ideal.span_le]
    rintro y (rfl | rfl | rfl | rfl)
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z)
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z)
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self z)
    · rw [← sq, hx]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z)
  · obtain ⟨u, v, huv⟩ := hm
    have hz : z = u * z ^ 2 + v * x ^ 2 := by
      rw [hx]
      calc z = z * (u * z + v * m) := by rw [huv, mul_one]
        _ = u * z ^ 2 + v * (z * m) := by ring
    have hzI : z ∈ Ideal.span {z, x} := Ideal.subset_span (Set.mem_insert z _)
    have hxI : x ∈ Ideal.span {z, x} := Ideal.subset_span (by simp)
    have h := add_mem (Ideal.mul_mem_left _ u (Ideal.pow_mem_pow hzI 2))
      (Ideal.mul_mem_left _ v (Ideal.pow_mem_pow hxI 2))
    rwa [← hz, ← Ideal.span_singleton_le_iff_mem] at h
namespace Subalgebra
variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
theorem toSubmodule_sup_pow_restrictScalars_eq_top {T : Subalgebra R S} {I : Ideal S} {π : S}
    (hπ : Ideal.span {π} = I) (hπT : π ∈ T)
    (h : T.toSubmodule ⊔ I.restrictScalars R = ⊤) (n : ℕ) :
    T.toSubmodule ⊔ (I ^ n).restrictScalars R = ⊤ := by
  subst I
  induction n with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    refine eq_top_iff.mpr fun s _ => ?_
    obtain ⟨t, ht, m, hm, rfl⟩ := Submodule.mem_sup.mp (h.ge Submodule.mem_top : s ∈ _)
    obtain ⟨u, rfl⟩ : ∃ u, u * π = m := by
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton'] at hm
      exact hm
    obtain ⟨t', ht', m', hm', rfl⟩ := Submodule.mem_sup.mp (ih.ge Submodule.mem_top : u ∈ _)
    refine Submodule.mem_sup.mpr ⟨t + t' * π, ?_, m' * π, ?_, by
      simp only [add_mul, add_assoc]⟩
    · rw [Subalgebra.mem_toSubmodule] at ht ht' ⊢
      exact add_mem ht (mul_mem ht' hπT)
    · rw [Submodule.restrictScalars_mem, Submodule.pow_succ]
      exact Ideal.mul_mem_mul hm' (Ideal.mem_span_singleton_self _)
end Subalgebra
end
end

-- TauCeti.RingTheory.AdjoinRoot.Basic
section
section
open Polynomial
namespace AdjoinRoot
variable {R S : Type*} [CommRing R] [CommRing S]
@[simp]
lemma map_mk {f : R →+* S} {p : R[X]} {q : S[X]} (h : q ∣ p.map f) (x : R[X]) :
    map f p q h (mk p x) = mk q (x.map f) := by
  rw [map, lift_mk, ← Polynomial.eval₂_map]
  exact aeval_eq (x.map f)
lemma map_surjective {f : R →+* S} (hf : Function.Surjective f) {p : R[X]} {q : S[X]}
    (h : q ∣ p.map f) : Function.Surjective (map f p q h) := fun y => by
  obtain ⟨t, rfl⟩ := mk_surjective y
  obtain ⟨u, rfl⟩ := Polynomial.map_surjective f hf t
  exact ⟨mk p u, map_mk h u⟩
theorem algHom_mk {g : R[X]} {B F : Type*} [Semiring B] [Algebra R B] [FunLike F (AdjoinRoot g) B]
    [AlgHomClass F R (AdjoinRoot g) B] (φ : F) (p : R[X]) :
    φ (mk g p) = aeval (φ (root g)) p := by
  rw [← aeval_eq, aeval_algHom_apply]
@[simp]
theorem root_X_pow_sub_one_pow (n : ℕ) : root (X ^ n - 1 : R[X]) ^ n = 1 := by
  rw [← sub_eq_zero, ← mk_X, ← map_pow, ← map_one (mk _), ← map_sub, mk_self]
@[simp]
theorem root_X_pow_sub_C_pow (n : ℕ) (a : R) : root (X ^ n - C a) ^ n = of _ a := by
  rw [← sub_eq_zero, ← eval₂_root, eval₂_sub, eval₂_C, eval₂_pow, eval₂_X]
theorem isUnit_root_X_pow_sub_C {n : ℕ} {a : R} (ha : IsUnit a) (hn : n ≠ 0) :
    IsUnit (root (X ^ n - C a)) :=
  (isUnit_pow_iff hn).mp (by rw [root_X_pow_sub_C_pow]; exact ha.map _)
@[simp]
lemma mk_modByMonic {g : R[X]} (p : R[X]) : mk g (p %ₘ g) = mk g p := by
  rw [Polynomial.modByMonic_eq_sub_mul_div, map_sub, map_mul, mk_self]
  simp
lemma exists_degree_lt_mk_eq [Nontrivial R] {g : R[X]} (hg : g.Monic) (a : AdjoinRoot g) :
    ∃ p, p.degree < g.degree ∧ a = mk g p := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  exact ⟨q %ₘ g, degree_modByMonic_lt q hg, by simp⟩
lemma mk_eq_mk_iff_of_degree_lt [Nontrivial R] {g : R[X]} (hg : g.Monic) {p q : R[X]}
    (hp : p.degree < g.degree) (hq : q.degree < g.degree) : mk g p = mk g q ↔ p = q :=
  ⟨fun h ↦ sub_eq_zero.mp <|
    ((modByMonic_eq_self_iff hg).mpr <| (degree_sub_le p q).trans_lt (max_lt hp hq)).symm.trans <|
      (modByMonic_eq_zero_iff_dvd hg).mpr (mk_eq_mk.mp h), fun h ↦ h ▸ rfl⟩
theorem eq_mulRight_of_root_mul {g : R[X]} (hg : g.Monic) {f : AdjoinRoot g →ₗ[R] AdjoinRoot g}
    (hf : ∀ x, f (root g * x) = root g * f x) :
    f = LinearMap.mulRight R (f 1) := by
  have hpow : ∀ i : ℕ, f (root g ^ i) = root g ^ i * f 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' (root g) i, hf, ih, ← mul_assoc, ← pow_succ' (root g) i]
  refine (powerBasis' hg).basis.ext fun i ↦ ?_
  rw [PowerBasis.coe_basis]
  simpa using hpow i
theorem root_X_pow_pow_mul_eq_zero_iff {n i : ℕ} (hi : i ≤ n) (c : AdjoinRoot (X ^ n : R[X])) :
    root (X ^ n : R[X]) ^ i * c = 0 ↔ root (X ^ n : R[X]) ^ (n - i) ∣ c := by
  constructor
  · obtain ⟨p, rfl⟩ := mk_surjective c
    intro h
    rw [← mk_X, ← map_pow, ← map_mul, mk_eq_zero, ← pow_mul_pow_sub X hi] at h
    obtain ⟨q, hq⟩ := h
    rw [mul_assoc] at hq
    obtain rfl := (isRegular_X_pow i).left hq
    exact ⟨mk _ q, by rw [map_mul, map_pow, mk_X]⟩
  · rintro ⟨d, rfl⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi, ← mk_X, ← map_pow, mk_self, zero_mul]
theorem root_X_pow_sub_pow_mul_eq_zero_iff {n i : ℕ} (hi : i ≤ n)
    (c : AdjoinRoot (X ^ n : R[X])) :
    root (X ^ n : R[X]) ^ (n - i) * c = 0 ↔ root (X ^ n : R[X]) ^ i ∣ c := by
  simpa only [Nat.sub_sub_self hi] using root_X_pow_pow_mul_eq_zero_iff (Nat.sub_le n i) c
theorem finrank_quotient_span_root_X_pow_pow [Nontrivial R] {n p : ℕ} (hp : p ≤ n) :
    Module.finrank R (AdjoinRoot (X ^ n : R[X]) ⧸ Ideal.span {root (X ^ n : R[X]) ^ p}) = p := by
  let φ := algHomOfDvd R (X ^ n : R[X]) (X ^ p) (pow_dvd_pow X hp)
  have hφ (q : R[X]) : φ (mk _ q) = mk _ q := by
    simp [φ, algHomOfDvd]
  have hker : RingHom.ker φ = Ideal.span {root (X ^ n : R[X]) ^ p} := by
    ext c
    obtain ⟨q, rfl⟩ := mk_surjective c
    rw [RingHom.mem_ker, hφ, mk_eq_zero, Ideal.mem_span_singleton, ← mk_X, ← map_pow]
    refine ⟨map_dvd _, fun ⟨d, hd⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := mk_surjective d
    rw [← map_mul, mk_eq_mk] at hd
    simpa using dvd_add ((pow_dvd_pow X hp).trans hd) (dvd_mul_right (X ^ p) r)
  have hsurj : Function.Surjective φ := fun c ↦ by
    obtain ⟨q, rfl⟩ := mk_surjective c
    exact ⟨mk _ q, hφ q⟩
  rw [← (Ideal.quotientEquivAlgOfEq R hker).toLinearEquiv.finrank_eq,
    (Ideal.quotientKerAlgEquivOfSurjective hsurj).toLinearEquiv.finrank_eq,
    (powerBasis' (monic_X_pow p)).finrank, powerBasis'_dim, natDegree_X_pow]
open MulOpposite in
theorem finrank_quotient_span_op_root_X_pow_pow [Nontrivial R] {n p : ℕ} (hp : p ≤ n) :
    Module.finrank R ((AdjoinRoot (X ^ n : R[X]))ᵐᵒᵖ ⧸
      Ideal.span {op (root (X ^ n : R[X]) ^ p)}) = p := by
  let e := Ideal.quotientEquivAlg (Ideal.span {root (X ^ n : R[X]) ^ p})
    (Ideal.span {op (root (X ^ n : R[X]) ^ p)}) (AlgEquiv.toOpposite R _)
    (by simp [Ideal.map_span])
  rw [← e.toLinearEquiv.finrank_eq, finrank_quotient_span_root_X_pow_pow hp]
open MulOpposite in
theorem finrank_quotient_map_mkQ_span_op_root_X_pow_pow [Nontrivial R] {n j : ℕ} (hj : j ≤ n)
    (m : ℕ) :
    Module.finrank R (((AdjoinRoot (X ^ n : R[X]))ᵐᵒᵖ ⧸
        Ideal.span {op (root (X ^ n : R[X]) ^ j)}) ⧸
      (Submodule.map (Ideal.span {op (root (X ^ n : R[X]) ^ j)}).mkQ
        (Ideal.span {op (root (X ^ n : R[X]) ^ m)})).restrictScalars R) = min j m := by
  rw [(Submodule.Quotient.restrictScalarsEquiv R _).finrank_eq,
    ((Submodule.quotientQuotientEquivQuotientSup _ _).restrictScalars R).finrank_eq, op_pow,
    op_pow, Ideal.span_singleton_pow_sup_span_singleton_pow, ← op_pow,
    finrank_quotient_span_op_root_X_pow_pow ((min_le_left j m).trans hj)]
section TensorProduct
open TensorProduct
variable (T : Type*) [CommRing T] [Algebra R T] (g : R[X])
noncomputable def algebraTensorAlgEquiv :
    T ⊗[R] AdjoinRoot g ≃ₐ[T] AdjoinRoot (g.map (algebraMap R T)) :=
  (tensorAlgEquiv g (g.map Algebra.TensorProduct.includeRight.toRingHom) rfl).trans
    (mapAlgEquiv (Algebra.TensorProduct.rid R T T) _ _ (.of_eq (by
      rw [Polynomial.map_map]
      congr 1
      ext x
      simp [Algebra.algebraMap_eq_smul_one])))
@[simp]
theorem algebraTensorAlgEquiv_one_tmul_root :
    algebraTensorAlgEquiv T g (1 ⊗ₜ root g) = root (g.map (algebraMap R T)) := by
  rw [algebraTensorAlgEquiv, AlgEquiv.trans_apply, tensorAlgEquiv_root, coe_mapAlgEquiv, map_root]
@[simp]
theorem algebraTensorAlgEquiv_one_tmul_mk (p : R[X]) :
    algebraTensorAlgEquiv T g (1 ⊗ₜ mk g p) =
      mk (g.map (algebraMap R T)) (p.map (algebraMap R T)) := by
  rw [← aeval_eq (p.map (algebraMap R T)), aeval_map_algebraMap]
  exact (algHom_mk (((algebraTensorAlgEquiv T g).toAlgHom.restrictScalars R).comp
    Algebra.TensorProduct.includeRight) p).trans (by simp)
@[simp]
theorem algebraTensorAlgEquiv_symm_root :
    (algebraTensorAlgEquiv T g).symm (root (g.map (algebraMap R T))) = 1 ⊗ₜ root g := by
  rw [AlgEquiv.symm_apply_eq, algebraTensorAlgEquiv_one_tmul_root]
end TensorProduct
end AdjoinRoot
namespace Polynomial
variable {R : Type*} [CommRing R]
noncomputable def quotientSpanEquivAdjoinRoot (f : R[X]) :
    (R[X] ⧸ R[X] ∙ f) ≃ₗ[R] AdjoinRoot f :=
  (Submodule.Quotient.restrictScalarsEquiv R (R[X] ∙ f)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (by
        ext g
        simp only [Submodule.restrictScalars_mem, Submodule.mem_span_singleton, smul_eq_mul,
          LinearMap.mem_ker, AlgHom.toLinearMap_apply, AdjoinRoot.coe_mkₐ,
          AdjoinRoot.mk_eq_zero, dvd_iff_exists_eq_mul_left]
        exact exists_congr fun _ => eq_comm)).trans
      ((AdjoinRoot.mkₐ f).toLinearMap.quotKerEquivOfSurjective (by
        rw [AlgHom.coe_toLinearMap, AdjoinRoot.coe_mkₐ]
        exact AdjoinRoot.mk_surjective)))
@[simp]
theorem quotientSpanEquivAdjoinRoot_mk (f g : R[X]) :
    quotientSpanEquivAdjoinRoot f (Ideal.Quotient.mk (R[X] ∙ f) g) = AdjoinRoot.mk f g := (rfl)
@[simp]
theorem quotientSpanEquivAdjoinRoot_smul (f g : R[X]) (y : R[X] ⧸ R[X] ∙ f) :
    quotientSpanEquivAdjoinRoot f (g • y) =
      AdjoinRoot.mk f g * quotientSpanEquivAdjoinRoot f y := by
  induction y using Submodule.Quotient.induction_on with
  | H h =>
    rw [← Submodule.Quotient.mk_smul]
    simp only [smul_eq_mul, Ideal.Quotient.mk_eq_mk, quotientSpanEquivAdjoinRoot_mk]
    exact map_mul _ _ _
end Polynomial
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRingMap
section
section
open Polynomial
open scoped Polynomial.Bivariate
namespace WeierstrassCurve.Affine.CoordinateRing
variable {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve.Affine R)
theorem ringHom_ext {T : Type*} [Semiring T] {f g : W.CoordinateRing →+* T}
    (hc : ∀ a : R, f (algebraMap R W.CoordinateRing a) = g (algebraMap R W.CoordinateRing a))
    (hx : f (AdjoinRoot.of W.polynomial X) = g (AdjoinRoot.of W.polynomial X))
    (hy : f (AdjoinRoot.root W.polynomial) = g (AdjoinRoot.root W.polynomial)) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      simpa only [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq] using
        hc a
    · exact hx
  · exact hy
lemma map_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map W f) :=
  AdjoinRoot.map_surjective (Polynomial.map_surjective f hf)
    (dvd_of_eq (WeierstrassCurve.Affine.map_polynomial (W := W) (f := f)))
lemma map_bijective {f : R →+* S} (hf : Function.Bijective f) :
    Function.Bijective (map W f) :=
  ⟨map_injective hf.1, map_surjective W hf.2⟩
@[simp]
lemma map_XClass (f : R →+* S) (x : R) :
    map W f (XClass W x) = XClass (W.map f) (f x) := by
  rw [XClass, map_mk]
  congr 1
  simp [Polynomial.map_C, Polynomial.map_sub]
@[simp]
lemma map_YClass (f : R →+* S) (y : R[X]) :
    map W f (YClass W y) = YClass (W.map f) (y.map f) := by
  rw [YClass, map_mk]
  congr 1
  simp [Polynomial.map_sub]
@[simp]
lemma map_XYIdeal (f : R →+* S) (x : R) (y : R[X]) :
    Ideal.map (map W f) (XYIdeal W x y) = XYIdeal (W.map f) (f x) (y.map f) := by
  rw [XYIdeal, XYIdeal, Ideal.map_span]
  congr 1
  rw [Set.image_insert_eq, Set.image_singleton, map_XClass, map_YClass]
private theorem map_eq_adjoinRootMap (f : R →+* S) :
    map W f = AdjoinRoot.map (mapRingHom f) W.polynomial (W.map f).polynomial
      (dvd_of_eq (WeierstrassCurve.Affine.map_polynomial W f)) :=
  rfl
@[simp]
lemma map_of_X (f : R →+* S) :
    map W f (AdjoinRoot.of W.polynomial X) = AdjoinRoot.of (W.map f).polynomial X := by
  rw [map_eq_adjoinRootMap, AdjoinRoot.map_of]
  simp
@[simp]
lemma map_root (f : R →+* S) :
    map W f (AdjoinRoot.root W.polynomial) = AdjoinRoot.root (W.map f).polynomial := by
  rw [map_eq_adjoinRootMap, AdjoinRoot.map_root]
@[simp]
lemma map_algebraMap (f : R →+* S) (r : R) :
    map W f (algebraMap R W.CoordinateRing r) = algebraMap S (W.map f).CoordinateRing (f r) := by
  rw [IsScalarTower.algebraMap_apply R R[X] W.CoordinateRing,
    IsScalarTower.algebraMap_apply S S[X] (W.map f).CoordinateRing,
    AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq, map, AdjoinRoot.lift_of]
  simp
@[simp]
lemma map_id : map W (RingHom.id R) = RingHom.id W.CoordinateRing :=
  RingHom.ext fun z ↦ by
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      have h : p.map (mapRingHom (RingHom.id R)) = p := by simp
      rw [map_mk, h]
      rfl
lemma map_comp_map {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (map (W.map f) g).comp (map W f) = map W (g.comp f) :=
  by
    rw [map_eq_adjoinRootMap, map_eq_adjoinRootMap, map_eq_adjoinRootMap]
    simpa only [Polynomial.mapRingHom_comp, WeierstrassCurve.map_map] using
      AdjoinRoot.map_comp_map (mapRingHom f) (mapRingHom g) W.polynomial
        (W.map f).polynomial ((W.map f).map g).polynomial
        (dvd_of_eq (WeierstrassCurve.Affine.map_polynomial W f))
        (dvd_of_eq (WeierstrassCurve.Affine.map_polynomial (W.map f) g))
@[simp]
lemma map_map {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T)
    (z : W.CoordinateRing) :
    map (W.map f) g (map W f z) = map W (g.comp f) z :=
  RingHom.congr_fun (map_comp_map W f g) z
end WeierstrassCurve.Affine.CoordinateRing
namespace WeierstrassCurve
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (W : WeierstrassCurve R)
noncomputable def coordinateRingGaloisAction :
    (A ≃ₐ[R] A) →* ((W⁄A).toAffine.CoordinateRing ≃+* (W⁄A).toAffine.CoordinateRing) where
  toFun σ := AdjoinRoot.mapRingEquiv (mapEquiv σ.toRingEquiv) (W⁄A).toAffine.polynomial
    (W⁄A).toAffine.polynomial
    (.of_eq (Affine.baseChange_polynomial (W := W) σ.toAlgHom).symm)
  map_one' := by
    apply RingEquiv.toRingHom_injective
    apply Affine.CoordinateRing.ringHom_ext
    · intro a
      rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
      simp [mapEquiv]
    · simp [mapEquiv]
    · simp
  map_mul' σ τ := by
    apply RingEquiv.toRingHom_injective
    apply Affine.CoordinateRing.ringHom_ext
    · intro a
      rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
      simp [mapEquiv]
    · simp [mapEquiv]
    · simp
@[simp]
theorem coordinateRingGaloisAction_mk (σ : A ≃ₐ[R] A) (p : A[X][Y]) :
    coordinateRingGaloisAction W σ (Affine.CoordinateRing.mk _ p) =
      Affine.CoordinateRing.mk _ (p.map (mapRingHom σ)) := by
  rw [coordinateRingGaloisAction, MonoidHom.coe_mk, OneHom.coe_mk, AdjoinRoot.coe_mapRingEquiv,
    AdjoinRoot.map_mk]
  rfl
@[simp]
theorem coordinateRingGaloisAction_of (σ : A ≃ₐ[R] A) (p : A[X]) :
    coordinateRingGaloisAction W σ (AdjoinRoot.of (W⁄A).toAffine.polynomial p) =
      AdjoinRoot.of (W⁄A).toAffine.polynomial (p.map σ) := by
  rw [coordinateRingGaloisAction, MonoidHom.coe_mk, OneHom.coe_mk,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  rfl
@[simp]
theorem coordinateRingGaloisAction_root (σ : A ≃ₐ[R] A) :
    coordinateRingGaloisAction W σ (AdjoinRoot.root (W⁄A).toAffine.polynomial) =
      AdjoinRoot.root (W⁄A).toAffine.polynomial := by
  rw [coordinateRingGaloisAction, MonoidHom.coe_mk, OneHom.coe_mk,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root]
@[simp]
theorem coordinateRingGaloisAction_algebraMap (σ : A ≃ₐ[R] A) (a : A) :
    coordinateRingGaloisAction W σ (algebraMap A (W⁄A).toAffine.CoordinateRing a) =
      algebraMap A (W⁄A).toAffine.CoordinateRing (σ a) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, RingHom.comp_apply,
    coordinateRingGaloisAction_of, Polynomial.algebraMap_eq, Polynomial.map_C, RingHom.coe_coe]
end WeierstrassCurve
end
end

-- TauCeti.FieldTheory.SeparableDegree
section
section
variable {K L : Type*} [Field K] [Field L]
theorem Field.finSepDegree_eq_of_surjective {E : Type*} [Field E] [Algebra K L] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] (hsurj : Function.Surjective (algebraMap K E)) :
    Field.finSepDegree E L = Field.finSepDegree K L := by
  unfold Field.finSepDegree
  exact Nat.card_congr (AlgHom.extendScalarsOfSurjective hsurj).symm
theorem Field.finInsepDegree_eq_of_surjective {E : Type*} [Field E] [Algebra K L] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] (hsurj : Function.Surjective (algebraMap K E)) :
    Field.finInsepDegree E L = Field.finInsepDegree K L := by
  have := Algebra.isIntegral_of_surjective hsurj
  rw [← Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic K E L,
    ← Field.finInsepDegree_eq_of_equiv K K E
      (.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hsurj⟩),
    Field.finInsepDegree_self, one_mul]
end
end

-- TauCeti.FieldTheory.IntermediateField.FieldRange
section
section
namespace AlgHom
variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
theorem finrank_fieldRange (f : K →ₐ[F] L) [Algebra K L] (h : ∀ z, algebraMap K L z = f z) :
    Module.finrank f.fieldRange L = Module.finrank K L := by
  have hsquare : (algebraMap f.fieldRange L).comp f.equivFieldRange.toRingEquiv.toRingHom =
      (RingEquiv.refl L).toRingHom.comp (algebraMap K L) := by
    ext z
    exact (AlgHom.equivFieldRange_apply_coe f z).trans (h z).symm
  exact (Algebra.finrank_eq_of_equiv_equiv f.equivFieldRange.toRingEquiv (RingEquiv.refl L)
    hsquare).symm
theorem finiteDimensional_of_fieldRange (f : K →ₐ[F] L) [Algebra K L]
    (h : ∀ z, algebraMap K L z = f z) [FiniteDimensional f.fieldRange L] :
    FiniteDimensional K L :=
  Module.Finite.of_equiv_equiv f.equivFieldRange.toRingEquiv.symm (RingEquiv.refl L) <| by
    ext z
    simpa [h] using (AlgHom.equivFieldRange_apply_coe f (f.equivFieldRange.symm z)).symm
theorem finSepDegree_fieldRange (f : K →ₐ[F] L) [Algebra K L] (h : ∀ z, algebraMap K L z = f z) :
    Field.finSepDegree f.fieldRange L = Field.finSepDegree K L := by
  let _ : Algebra K f.fieldRange := (f.equivFieldRange).toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K f.fieldRange L :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      rw [RingHom.algebraMap_toAlgebra]
      exact (h z).trans (AlgHom.equivFieldRange_apply_coe f z).symm
  exact Field.finSepDegree_eq_of_surjective fun r ↦
    ⟨f.equivFieldRange.symm r, by
      rw [RingHom.algebraMap_toAlgebra]; exact f.equivFieldRange.apply_symm_apply r⟩
theorem finInsepDegree_fieldRange (f : K →ₐ[F] L) [Algebra K L] (h : ∀ z, algebraMap K L z = f z) :
    Field.finInsepDegree f.fieldRange L = Field.finInsepDegree K L := by
  let _ : Algebra K f.fieldRange := (f.equivFieldRange).toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K f.fieldRange L :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      rw [RingHom.algebraMap_toAlgebra]
      exact (h z).trans (AlgHom.equivFieldRange_apply_coe f z).symm
  exact Field.finInsepDegree_eq_of_surjective fun r ↦
    ⟨f.equivFieldRange.symm r, by
      rw [RingHom.algebraMap_toAlgebra]; exact f.equivFieldRange.apply_symm_apply r⟩
theorem isSeparable_of_fieldRange (f : K →ₐ[F] L) [Algebra K L] (h : ∀ z, algebraMap K L z = f z)
    [Algebra.IsSeparable f.fieldRange L] : Algebra.IsSeparable K L :=
  Algebra.IsSeparable.of_equiv_equiv f.equivFieldRange.toRingEquiv.symm (RingEquiv.refl L) <| by
    ext z
    simpa [h] using (AlgHom.equivFieldRange_apply_coe f (f.equivFieldRange.symm z)).symm
end AlgHom
end
end

-- TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
section
section
namespace TauCeti
universe u v w
variable {R : Type u} {S : Type v} {A : Type w}
variable [CommRing R] [CommRing S] [CommRing A]
variable [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
theorem trdeg_eq_of_isAlgebraic_base
    [NoZeroDivisors S] [FaithfulSMul R S] [Algebra.IsAlgebraic R S] :
    Algebra.trdeg S A = Algebra.trdeg R A := by
  have h : AlgebraicIndepOn S (id : A → A) = AlgebraicIndepOn R id := by
    funext s
    exact propext (Algebra.IsAlgebraic.algebraicIndependent_iff R S (A := A)).symm
  unfold Algebra.trdeg
  rw [h]
variable [Nontrivial R] [FaithfulSMul R S] [FaithfulSMul S A]
theorem isAlgebraic_of_trdeg_eq (h : Algebra.trdeg S A = Algebra.trdeg R A)
    (hfin : Algebra.trdeg R A < Cardinal.aleph0) : Algebra.IsAlgebraic R S := by
  rw [← trdeg_eq_zero_iff]
  have hz : Cardinal.lift.{w} (Algebra.trdeg R S) ≤ 0 :=
    (Cardinal.add_le_add_iff_of_lt_aleph0
      (γ := Cardinal.lift.{v} (Algebra.trdeg R A))
      (Cardinal.lift_lt_aleph0.mpr hfin)).mp
      (by simpa only [h, zero_add] using (lift_trdeg_add_le (R := R) (S := S) (A := A)))
  simpa using hz
theorem isAlgebraic_of_trdeg_eq_one (h : Algebra.trdeg R A = 1) (h' : Algebra.trdeg S A = 1) :
    Algebra.IsAlgebraic R S :=
  isAlgebraic_of_trdeg_eq (h'.trans h.symm) (by rw [h]; exact Cardinal.one_lt_aleph0)
end TauCeti
end
end

-- TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
section
section
namespace TauCeti.IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem mem_sup_adjoin_of_exists_add_mul {F : IntermediateField K L} {x y : L}
    (hy : ∃ a b : L, a ∈ F ∧ b ∈ F ∧ y = a + b * x) :
    y ∈ F ⊔ IntermediateField.adjoin K {x} := by
  rcases hy with ⟨a, b, ha, hb, rfl⟩
  have hF : F ≤ F ⊔ IntermediateField.adjoin K {x} := le_sup_left
  have hx : IntermediateField.adjoin K {x} ≤ F ⊔ IntermediateField.adjoin K {x} :=
    le_sup_right
  exact add_mem (hF ha)
    (mul_mem (hF hb) (hx (IntermediateField.mem_adjoin_of_mem K (Set.mem_singleton x))))
theorem range_algebraMap_adjoin_simple {M : Type*} [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (x : L) :
    Set.range (algebraMap (IntermediateField.adjoin K {x}) M) =
      (IntermediateField.adjoin K {algebraMap L M x} : Set M) := by
  have hmap :
      ((IsScalarTower.toAlgHom K L M).comp (IntermediateField.adjoin K {x}).val).fieldRange =
        IntermediateField.adjoin K {algebraMap L M x} := by
    rw [IntermediateField.fieldRange_comp_val, IntermediateField.adjoin_map]
    simp only [Set.image_singleton, IsScalarTower.toAlgHom_apply]
  exact congrArg SetLike.coe hmap
open Polynomial in
theorem adjoin_simple_eq_bot_iff_natDegree_eq_one {p : K[X]} {x : L} (hp : Irreducible p)
    (hx : aeval x p = 0) :
    IntermediateField.adjoin K {x} = ⊥ ↔ p.natDegree = 1 := by
  rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot,
    ← RingHom.coe_range, SetLike.mem_coe, ← minpoly.natDegree_eq_one_iff,
    ← minpoly.eq_of_irreducible hp hx,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]
end TauCeti.IntermediateField
namespace IntermediateField
open scoped IntermediateField
theorem adjoin_adjoinSimple_gen_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L] (α : L) :
    K⟮AdjoinSimple.gen K α⟯ = ⊤ := by
  apply map_injective K⟮α⟯.val
  rw [adjoin_map, Set.image_singleton, coe_val, AdjoinSimple.coe_gen, ← AlgHom.fieldRange_eq_map,
    fieldRange_val]
end IntermediateField
end
end

-- TauCeti.RingTheory.Algebraic.LinearIndependent
section
private theorem natDegreePowIndependent {K S : Type*} [Field K] [Ring S] [Algebra K S] (x : S) :
    LinearIndependent K fun i : Fin (minpoly K x).natDegree => x ^ (i : ℕ) :=
  linearIndependent_pow x
section
section
namespace TauCeti
end TauCeti
open TauCeti
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
theorem Transcendental.linearIndependent_pow {x : A} (hx : Transcendental R x) :
    LinearIndependent R fun n : ℕ ↦ x ^ n := by
  simpa [Function.comp_def] using (Polynomial.basisMonomials R).linearIndependent.map_injOn
    (Polynomial.aeval x).toLinearMap (transcendental_iff_injective.mp hx).injOn
theorem Transcendental.finrank_span_range_pow {K B : Type*} [CommRing K] [Nontrivial K]
    [Ring B] [Algebra K B] {x : B} (hx : Transcendental K x) (n : ℕ) :
    Module.finrank K (Submodule.span K (Set.range fun i : Fin n ↦ x ^ (i : ℕ))) = n :=
  (finrank_span_eq_card (hx.linearIndependent_pow.comp _ Fin.val_injective)).trans
    (Fintype.card_fin n)
theorem Transcendental.linearIndepOn_pow_mul_pow {K : Type*} [Field K] [Algebra R K]
    [Algebra K A] [IsScalarTower R K A] {x : K} (hx : Transcendental R x) (y : A) :
    LinearIndepOn R (fun p : ℕ × ℕ ↦ algebraMap K A x ^ p.1 * y ^ p.2)
      {p | p.2 < (minpoly K y).natDegree} := by
  have h := linearIndependent_smul (R := R) hx.linearIndependent_pow (natDegreePowIndependent y)
  have hinj : Function.Injective fun p : {p : ℕ × ℕ | p.2 < (minpoly K y).natDegree} ↦
      ((p : ℕ × ℕ).1, (⟨(p : ℕ × ℕ).2, p.2⟩ : Fin (minpoly K y).natDegree)) :=
    fun p q hpq ↦ by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hpq
      exact Subtype.ext (Prod.ext hpq.1 hpq.2)
  rw [← linearIndependent_set_coe_iff]
  convert h.comp _ hinj using 1
  ext p
  simp [Algebra.smul_def]
theorem IsAlgebraic.exists_card_le_of_linearIndependent_pow [IsDomain R] {x : A}
    (hx : IsAlgebraic R x) :
    ∃ d : ℕ, ∀ {ι : Type*} [Fintype ι] (e : ι → ℕ),
      LinearIndependent R (fun i ↦ x ^ e i) → Fintype.card ι ≤ d := by
  obtain ⟨c, hc, hint⟩ := hx.exists_integral_multiple
  set M := Subalgebra.toSubmodule (Algebra.adjoin R {c • x})
  have : Module.Finite R M := Module.Finite.iff_fg.mpr hint.fg_adjoin_singleton
  refine ⟨Module.finrank R M, fun {ι} _ e he ↦ ?_⟩
  set N := Finset.univ.sup e
  have hmem (i : ι) : c ^ N • x ^ e i ∈ M := by
    have hle : e i ≤ N := Finset.le_sup (Finset.mem_univ i)
    rw [Subalgebra.mem_toSubmodule, ← Nat.sub_add_cancel hle, pow_add, mul_smul, ← smul_pow]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R _) _) _
  have hreg : IsRightRegular (c ^ N) := (isRegular_iff_ne_zero.mpr (pow_ne_zero _ hc)).right
  exact ((he.smul_of_isRightRegular (w := fun _ ↦ c ^ N) fun _ ↦ hreg).codRestrict M
    hmem).fintype_card_le_finrank
theorem TauCeti.exists_natDegree_le_aeval_eq_zero_of_sum_smul_pow_pow_eq_zero [NoZeroDivisors A]
    {q m : ℕ} (hq : 2 ≤ q) {c : Fin (m + 1) → R} {i : Fin (m + 1)}
    (hi : c i ≠ 0) {f : A} (hf : f ≠ 0) (hc : ∑ j, c j • f ^ q ^ (j : ℕ) = 0) :
    ∃ Q : Polynomial R, Q ≠ 0 ∧ Q.natDegree ≤ q ^ m - 1 ∧ Polynomial.aeval f Q = 0 := by
  classical
  have hqj (j : ℕ) : 0 < q ^ j := Nat.pow_pos (by omega)
  have hinj : Function.Injective fun j : Fin (m + 1) ↦ q ^ (j : ℕ) - 1 := fun a b hab ↦
    Fin.ext <| Nat.pow_right_injective hq <| Nat.sub_one_cancel (hqj a) (hqj b) hab
  set Q : Polynomial R := ∑ j : Fin (m + 1), Polynomial.monomial (q ^ (j : ℕ) - 1) (c j)
  have hQ : Q ≠ 0 := by
    intro hQ
    apply hi
    have := congrArg (fun p : Polynomial R ↦ p.coeff (q ^ (i : ℕ) - 1)) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      hinj.eq_iff] using this
  have hQdeg : Q.natDegree ≤ q ^ m - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_monomial_le _).trans <|
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega : 0 < q) (Nat.lt_succ_iff.mp j.isLt)) 1
  refine ⟨Q, hQ, hQdeg, (mul_eq_zero.mp ?_).resolve_right hf⟩
  rw [← hc, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Polynomial.aeval_monomial, ← Algebra.smul_def, ← pow_succ, Nat.sub_add_cancel (hqj j)]
end
end
end

-- TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
section
section
open scoped IntermediateField
section
namespace TauCeti
end TauCeti
open TauCeti
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {x : F}
theorem Transcendental.trdeg_adjoin_eq_one {x : F} (hx : Transcendental k x) :
    Algebra.trdeg k k⟮x⟯ = 1 := by
  let y := IntermediateField.AdjoinSimple.gen k x
  have hy : Transcendental k y :=
    (transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).mp (by
      rwa [IntermediateField.AdjoinSimple.algebraMap_gen])
  have hi : AlgebraicIndependent k (fun z : ({y} : Set k⟮x⟯) ↦ (z : k⟮x⟯)) :=
    (algebraicIndependent_singleton_iff ⟨y, rfl⟩).mpr hy
  have hb : IsTranscendenceBasis k (fun z : ({y} : Set k⟮x⟯) ↦ (z : k⟮x⟯)) := by
    apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
    rw [Subtype.range_val, ← IntermediateField.isAlgebraic_adjoin_iff_top,
      IntermediateField.adjoin_adjoinSimple_gen_eq_top]
    let : Module.Finite (⊤ : IntermediateField k k⟮x⟯) k⟮x⟯ :=
      Module.Finite.top_left _ _
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm
theorem Transcendental.linearIndependent_mul_pow (hx : Transcendental k x) {ι : Type*}
    {c : ι → F} (hc : LinearIndependent k⟮x⟯ c) :
    LinearIndependent k fun p : ι × ℕ ↦ c p.1 * x ^ p.2 := by
  have hgen : Transcendental k (IntermediateField.AdjoinSimple.gen k x) :=
    (transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).mp (by
      rwa [IntermediateField.AdjoinSimple.algebraMap_gen])
  simpa only [Algebra.smul_def, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen,
    mul_comm] using
    (linearIndependent_equiv' (Equiv.prodComm ι ℕ)
      (g := fun p : ι × ℕ ↦ IntermediateField.AdjoinSimple.gen k x ^ p.2 • c p.1) rfl).mpr
      (linearIndependent_smul (Transcendental.linearIndependent_pow hgen) hc)
theorem Transcendental.linearIndependent_mul_pow_fin (hx : Transcendental k x)
    {ι : Type*} {c : ι → F}
    (hc : LinearIndependent k⟮x⟯ c) (n : ℕ) :
    LinearIndependent k fun p : ι × Fin n ↦ c p.1 * x ^ (p.2 : ℕ) := by
  have h := (Transcendental.linearIndependent_mul_pow hx hc).comp
    (fun p : ι × Fin n ↦ (p.1, (p.2 : ℕ)))
    (fun p q hpq ↦ by
      simp only [Prod.mk.injEq, Fin.val_inj] at hpq
      exact Prod.ext hpq.1 hpq.2)
  simpa [Function.comp_def] using h
theorem TauCeti.transcendental_of_isAlgebraic_adjoin [Algebra.Transcendental k F]
    [Algebra.IsAlgebraic k⟮x⟯ F] : Transcendental k x := fun halg ↦ by
  have : Algebra.IsAlgebraic k k⟮x⟯ := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  exact Algebra.transcendental_iff_not_isAlgebraic.mp ‹_› (Algebra.IsAlgebraic.trans k k⟮x⟯ F)
end
end
end

-- TauCeti.FieldTheory.FunctionField.Basic
section
section
noncomputable section
open IntermediateField
section
namespace TauCeti
end TauCeti
open TauCeti
universe u v w
variable (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]
def TauCeti.IsFunctionField : Prop :=
  ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F
variable {k F}
namespace TauCeti.IsFunctionField
theorem exists_transcendental (hF : IsFunctionField k F) : ∃ x : F, Transcendental k x :=
  hF.imp fun _ hx ↦ hx.1
theorem finiteDimensional_adjoin (hF : IsFunctionField k F) {y : F}
    (hy : Transcendental k y) : FiniteDimensional k⟮y⟯ F := by
  obtain ⟨x, hx, hfinite⟩ := hF
  let Fyx := restrictScalars k k⟮y⟯⟮x⟯
  let Fxy := restrictScalars k k⟮x⟯⟮y⟯
  let : Algebra k⟮y⟯ Fyx := k⟮y⟯⟮x⟯.algebra
  let : Module k⟮y⟯ Fyx := Algebra.toModule
  let : SMul k⟮y⟯ Fyx := Algebra.toSMul
  let : Algebra k⟮x⟯ Fxy := k⟮x⟯⟮y⟯.algebra
  let : Module k⟮x⟯ Fxy := Algebra.toModule
  let : SMul k⟮x⟯ Fxy := Algebra.toSMul
  let : FiniteDimensional k⟮x⟯ F := hfinite
  have : Algebra.IsAlgebraic k⟮x⟯ F := Algebra.IsAlgebraic.of_finite k⟮x⟯ F
  have hx_over_y : IsAlgebraic k⟮y⟯ x :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton hx hy
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y)))
  have : FiniteDimensional k⟮y⟯ Fyx :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hx_over_y)
  have : FiniteDimensional Fyx F := by
    unfold Fyx
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮x⟯ Fxy F := isScalarTower_mid' k⟮x⟯⟮y⟯
    exact FiniteDimensional.right k⟮x⟯ Fxy F
  have : IsScalarTower k⟮y⟯ Fyx F := isScalarTower_mid' k⟮y⟯⟮x⟯
  exact FiniteDimensional.trans k⟮y⟯ Fyx F
theorem essFiniteType (hF : IsFunctionField k F) : Algebra.EssFiniteType k F := by
  obtain ⟨x, -, hfinite⟩ := hF
  let : FiniteDimensional k⟮x⟯ F := hfinite
  let : Algebra.EssFiniteType k k⟮x⟯ :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton x))
  exact Algebra.EssFiniteType.comp k k⟮x⟯ F
end TauCeti.IsFunctionField
namespace TauCeti.IsFunctionField
theorem trdeg_eq_one (hF : IsFunctionField k F) : Algebra.trdeg k F = 1 := by
  obtain ⟨x, hx, hfinite⟩ := hF
  let : FiniteDimensional k⟮x⟯ F := hfinite
  rw [← trdeg_add_eq k k⟮x⟯ (A := F),
    trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic k⟮x⟯ F), add_zero,
    hx.trdeg_adjoin_eq_one]
end TauCeti.IsFunctionField
theorem TauCeti.IsFunctionField.ratFunc (k : Type u) [Field k] : IsFunctionField k (RatFunc k) := by
  refine ⟨RatFunc.X, RatFunc.transcendental_X, ?_⟩
  rw [RatFunc.adjoin_X]
  exact Module.Finite.top_left (RatFunc k) (RatFunc k)
theorem Transcendental.isFunctionField_adjoin {E : Type*} [Field E] [Algebra k E] {α : E}
    (hα : Transcendental k α) : IsFunctionField k k⟮α⟯ := by
  refine ⟨AdjoinSimple.gen k α, ?_, ?_⟩
  · rwa [← transcendental_algebraMap_iff (algebraMap k⟮α⟯ E).injective,
      AdjoinSimple.algebraMap_gen]
  · rw [IntermediateField.adjoin_adjoinSimple_gen_eq_top]
    exact Module.Finite.top_left _ _
theorem TauCeti.isFunctionField_iff_functionField [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] : IsFunctionField k F ↔ FunctionField k F := by
  let y : F := algebraMap (RatFunc k) F RatFunc.X
  have hy : Transcendental k y :=
    (transcendental_algebraMap_iff (R := k)
      (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X
  constructor
  · intro hF
    let : FiniteDimensional k⟮y⟯ F := hF.finiteDimensional_adjoin hy
    let f := IsScalarTower.toAlgHom k (RatFunc k) F
    have hrange : f.fieldRange = k⟮y⟯ := by
      rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map]
      simp only [Set.image_singleton, f, IsScalarTower.coe_toAlgHom', y]
    let : FiniteDimensional f.fieldRange F := hrange.symm ▸ inferInstance
    exact f.finiteDimensional_of_fieldRange (fun z ↦ by
      simp only [f, IsScalarTower.coe_toAlgHom'])
  · intro hF
    let : FunctionField k F := hF
    exact ⟨y, hy, FunctionField.FiniteDimensional.adjoin_algebraMap_X⟩
theorem TauCeti.isFunctionField_iff_trdeg_eq_one [Algebra.EssFiniteType k F] :
    IsFunctionField k F ↔ Algebra.trdeg k F = 1 := by
  refine ⟨IsFunctionField.trdeg_eq_one, fun htr ↦ ?_⟩
  let : Algebra.Transcendental k F := trdeg_ne_zero_iff.mp (htr ▸ one_ne_zero)
  obtain ⟨x, hx⟩ := Algebra.Transcendental.transcendental (R := k) (A := F)
  have htower := trdeg_add_eq k k⟮x⟯ (A := F)
  rw [hx.trdeg_adjoin_eq_one, htr] at htower
  have hzero : Algebra.trdeg k⟮x⟯ F = 0 := by
    rcases Cardinal.add_eq_left_iff.mp htower with h | h
    · exfalso
      have : Cardinal.aleph0 ≤ (1 : Cardinal) := (le_max_left _ _).trans h
      exact Cardinal.one_lt_aleph0.2 this
    · exact h
  let : Algebra.EssFiniteType k⟮x⟯ F := Algebra.EssFiniteType.of_comp k k⟮x⟯ F
  let : Algebra.IsAlgebraic k⟮x⟯ F := trdeg_eq_zero_iff.mp hzero
  exact ⟨x, hx, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem TauCeti.IsFunctionField.trdeg_eq_one_of_isAlgebraic {E : Type*} [Field E] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] [Algebra.IsAlgebraic F E] (hF : IsFunctionField k F) :
    Algebra.trdeg k E = 1 := by
  apply Cardinal.lift_injective
  rw [← lift_trdeg_add_eq k F E,
    trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic F E), Cardinal.lift_zero, add_zero, hF.trdeg_eq_one, Cardinal.lift_one]
  simp
theorem TauCeti.IsFunctionField.finite_extension {E : Type*} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [FiniteDimensional F E] (hF : IsFunctionField k F) :
    IsFunctionField k E := by
  let : Algebra.EssFiniteType k F := hF.essFiniteType
  let : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k F E
  rw [isFunctionField_iff_trdeg_eq_one]
  exact hF.trdeg_eq_one_of_isAlgebraic
theorem TauCeti.IsFunctionField.trdeg_eq_one_of_isAlgebraic_top {E : Type w} [CommRing E] [Algebra k E]
    [Algebra E F] [IsScalarTower k E F] [FaithfulSMul E F] [Algebra.IsAlgebraic E F]
    (hF : IsFunctionField k F) : Algebra.trdeg k E = 1 := by
  have : Nontrivial E := (algebraMap E F).domain_nontrivial
  apply Cardinal.lift_injective.{v, w}
  have h := lift_trdeg_add_eq k E F
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic E F),
    Cardinal.lift_zero, add_zero, hF.trdeg_eq_one, Cardinal.lift_one] at h
  simpa using h
theorem TauCeti.IsFunctionField.of_isAlgebraic_top {E : Type w} [Field E] [Algebra k E]
    [Algebra E F] [IsScalarTower k E F] [Algebra.IsAlgebraic E F]
    (hF : IsFunctionField k F) : IsFunctionField k E := by
  have htr : Algebra.trdeg k E = 1 := hF.trdeg_eq_one_of_isAlgebraic_top
  have htrans : Algebra.Transcendental k E := trdeg_ne_zero_iff.mp (htr ▸ one_ne_zero)
  obtain ⟨x, hx⟩ := htrans.transcendental
  have hxF : Transcendental k (algebraMap E F x) :=
    (transcendental_algebraMap_iff (algebraMap E F).injective).2 hx
  let f : k⟮x⟯ →ₐ[k] F := (IsScalarTower.toAlgHom k E F).comp (k⟮x⟯).val
  have hrange : f.fieldRange = k⟮algebraMap E F x⟯ :=
    SetLike.coe_injective (IntermediateField.range_algebraMap_adjoin_simple x)
  have hfinite : FiniteDimensional f.fieldRange F := by
    rw [hrange]
    exact hF.finiteDimensional_adjoin hxF
  have hfiniteF : FiniteDimensional k⟮x⟯ F := by
    let : FiniteDimensional f.fieldRange F := hfinite
    exact f.finiteDimensional_of_fieldRange (fun z ↦ by
      simpa only [f, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        IntermediateField.coe_val, IntermediateField.algebraMap_apply] using
        (IsScalarTower.algebraMap_apply k⟮x⟯ E F z))
  let : FiniteDimensional k⟮x⟯ F := hfiniteF
  exact ⟨x, hx, FiniteDimensional.left k⟮x⟯ E F⟩
theorem TauCeti.IsFunctionField.isAlgebraic_of_isFunctionField {E : Type w} [Field E] [Algebra k E]
    [Algebra E F] [IsScalarTower k E F] (hE : IsFunctionField k E) (hF : IsFunctionField k F) :
    Algebra.IsAlgebraic E F := by
  rw [← trdeg_eq_zero_iff]
  have h := lift_trdeg_add_eq k E F
  rw [hE.trdeg_eq_one, hF.trdeg_eq_one, Cardinal.lift_one, Cardinal.lift_one] at h
  have hz : Cardinal.lift.{w} (Algebra.trdeg E F) ≤ 0 :=
    (Cardinal.add_le_add_iff_of_lt_aleph0 Cardinal.one_lt_aleph0).mp <| by
      rw [zero_add, add_comm, h]
  simpa using hz
section BaseChange
variable {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' F] [IsScalarTower k k' F]
theorem TauCeti.IsFunctionField.isAlgebraic_base (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F) : Algebra.IsAlgebraic k k' :=
  isAlgebraic_of_trdeg_eq_one hF.trdeg_eq_one hF'.trdeg_eq_one
theorem TauCeti.IsFunctionField.of_isAlgebraic (hF : IsFunctionField k F) [Algebra.IsAlgebraic k k'] :
    IsFunctionField k' F := by
  have : Algebra.EssFiniteType k F := hF.essFiniteType
  have : Algebra.EssFiniteType k' F := Algebra.EssFiniteType.of_comp k k' F
  rw [isFunctionField_iff_trdeg_eq_one]
  rw [trdeg_eq_of_isAlgebraic_base (R := k)]
  exact hF.trdeg_eq_one
theorem TauCeti.IsFunctionField.of_finiteDimensional (hF' : IsFunctionField k' F)
    [FiniteDimensional k k'] : IsFunctionField k F := by
  have : Algebra.EssFiniteType k' F := hF'.essFiniteType
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k k' F
  rw [isFunctionField_iff_trdeg_eq_one]
  let : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  rw [← trdeg_eq_of_isAlgebraic_base (S := k')]
  exact hF'.trdeg_eq_one
theorem TauCeti.isFunctionField_base_iff_isAlgebraic (hF : IsFunctionField k F) :
    IsFunctionField k' F ↔ Algebra.IsAlgebraic k k' :=
  ⟨hF.isAlgebraic_base, fun h ↦ have := h; hF.of_isAlgebraic⟩
end BaseChange
section Extension
variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k' F'] [Algebra F F']
variable [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [Algebra.IsAlgebraic F F']
theorem TauCeti.IsFunctionField.isAlgebraic_baseExtension (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') : Algebra.IsAlgebraic k k' :=
  isAlgebraic_of_trdeg_eq_one (hF.trdeg_eq_one_of_isAlgebraic (E := F')) hF'.trdeg_eq_one
end Extension
end
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank
section
section
open Polynomial
open scoped nonZeroDivisors
namespace WeierstrassCurve.Affine
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
instance moduleFinite_coordinateRing : Module.Finite R[X] W.CoordinateRing :=
  .of_basis (CoordinateRing.basis W)
@[simp]
lemma finrank_coordinateRing [Nontrivial R] :
    Module.finrank R[X] W.CoordinateRing = 2 :=
  (Module.finrank_eq_card_basis (CoordinateRing.basis W)).trans (Fintype.card_fin 2)
@[simp]
theorem finrank_functionField [Nontrivial R] (L : Type*) [CommRing L] [Algebra R[X] L]
    [IsFractionRing R[X] L] [Module L W.FunctionField] [IsScalarTower R[X] L W.FunctionField] :
    Module.finrank L W.FunctionField = 2 := by
  rw [IsFractionRing.finrank_eq R[X] L W.CoordinateRing W.FunctionField, finrank_coordinateRing]
instance finiteDimensional_functionField (L : Type*) [Field L] [Algebra R[X] L]
    [IsFractionRing R[X] L] [Module L W.FunctionField] [IsScalarTower R[X] L W.FunctionField] :
    FiniteDimensional L W.FunctionField := by
  have : Nontrivial R := ((algebraMap R[X] L).comp C).domain_nontrivial
  exact .of_finrank_pos (by simp)
end CommRing
section Domain
variable {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve.Affine R)
noncomputable instance algebraFractionRingFunctionField :
    Algebra (FractionRing R[X]) W.FunctionField :=
  FractionRing.liftAlgebra R[X] W.FunctionField
end Domain
section Field
open scoped RatFunc
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
theorem isFunctionField : TauCeti.IsFunctionField F W.FunctionField :=
  TauCeti.isFunctionField_iff_functionField.2
    (inferInstanceAs (FiniteDimensional (RatFunc F) W.FunctionField))
noncomputable def ratFuncRange : IntermediateField F W.FunctionField :=
  (IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField).fieldRange
theorem ratFuncRange_eq_map :
    ratFuncRange W = (⊤ : IntermediateField F (RatFunc F)).map
      (IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField) :=
  AlgHom.fieldRange_eq_map _
@[simp]
theorem toAlgHom_ratFuncX :
    IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField RatFunc.X =
      algebraMap F[X] W.FunctionField X := by
  rw [IsScalarTower.toAlgHom_apply, ← RatFunc.algebraMap_X,
    ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField]
@[simp]
theorem mem_ratFuncRange {z : W.FunctionField} :
    z ∈ ratFuncRange W ↔
      ∃ r : RatFunc F, IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField r = z :=
  AlgHom.mem_fieldRange
@[simp]
theorem finrank_ratFuncRange : Module.finrank (ratFuncRange W) W.FunctionField = 2 :=
  ((IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField).finrank_fieldRange
    fun z ↦ (IsScalarTower.toAlgHom_apply F (RatFunc F) W.FunctionField z).symm).trans
      (finrank_functionField W (RatFunc F))
@[simp]
theorem relfinrank_map_ratFuncRange_fieldRange {M : Type*} [Field M] [Algebra F M]
    (f : W.FunctionField →ₐ[F] M) :
    IntermediateField.relfinrank ((ratFuncRange W).map f) f.fieldRange = 2 := by
  rw [AlgHom.fieldRange_eq_map, IntermediateField.relfinrank_map_map,
    IntermediateField.relfinrank_top_right, finrank_ratFuncRange]
@[simp]
theorem finrank_map_ratFuncRange {M : Type*} [Field M] [Algebra F M]
    (f : W.FunctionField →ₐ[F] M) :
    Module.finrank ((ratFuncRange W).map f) M = 2 * Module.finrank f.fieldRange M := by
  have hle : (ratFuncRange W).map f ≤ f.fieldRange := by
    rw [AlgHom.fieldRange_eq_map]
    exact IntermediateField.map_mono _ le_top
  rw [← IntermediateField.relfinrank_mul_finrank_top hle, relfinrank_map_ratFuncRange_fieldRange]
end Field
end WeierstrassCurve.Affine
end
end

-- TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
section
section
namespace TauCeti
theorem isIntegral_trans_common {R P L : Type*} [CommRing R] [CommRing P]
    [CommRing L] [Algebra R L] [Algebra P L]
    (hP : ∀ x : P, IsIntegral R (algebraMap P L x)) {x : L}
    (hx : IsIntegral P x) : IsIntegral R x := by
  let S := Algebra.adjoin R (Set.range (algebraMap P L))
  let integral : Algebra.IsIntegral R S := Algebra.IsIntegral.adjoin fun y hy ↦ by
    obtain ⟨z, rfl⟩ := hy
    exact hP z
  let pToS : P →+* S := RingHom.codRestrict (algebraMap P L) S fun z ↦
    Algebra.subset_adjoin ⟨z, rfl⟩
  let pAlgebra : Algebra P S := pToS.toAlgebra
  let scalarTower : IsScalarTower P S L := IsScalarTower.of_algebraMap_eq' <| by
    ext z
    simp [pAlgebra, RingHom.algebraMap_toAlgebra, pToS]
  exact isIntegral_trans (R := R) (A := S) x (hx.tower_top (A := S))
theorem dvd_of_isIntegral_div
    {A L : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field L] [Algebra A L] [FaithfulSMul A L] {a d : A} (hd : d ≠ 0)
    (h : IsIntegral A (algebraMap A L a / algebraMap A L d)) : d ∣ a := by
  have hinj : Function.Injective (algebraMap A L) := FaithfulSMul.algebraMap_injective A L
  let f : FractionRing A →ₐ[A] L := IsFractionRing.liftAlgHom (g := Algebra.ofId A L) hinj
  have hf : Function.Injective f := (f : FractionRing A →+* L).injective
  have hdF : algebraMap A (FractionRing A) d ≠ 0 := fun h' =>
    hd (IsFractionRing.injective A (FractionRing A) (by rw [h', map_zero]))
  have hw : f (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) d) =
      algebraMap A L a / algebraMap A L d := by
    rw [map_div₀, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨e, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff f hf).mp (hw ▸ h))
  refine ⟨e, IsFractionRing.injective A (FractionRing A) ?_⟩
  rw [map_mul, he, mul_div_cancel₀ _ hdF]
theorem isIntegral_natCast_pow_mul_pow {A : Type*} [CommRing A] {x : A} {b : ℕ}
    (hbx : IsIntegral ℤ ((b : A) * x)) {j n : ℕ} (hj : j ≤ n) :
    IsIntegral ℤ ((b : A) ^ n * x ^ j) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, mul_right_comm, ← mul_pow, mul_comm]
  exact ((isIntegral_natCast b).pow l).mul (hbx.pow j)
theorem isIntegral_pow_card_mul_prod_sub {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq A] {S : Finset A} {l a : A} (ha : a ∈ S) (hl : IsIntegral R l)
    (hS : ∀ x ∈ S, IsIntegral R (l * x)) :
    IsIntegral R (l ^ S.card * ∏ x ∈ S.erase a, (a - x)) := by
  rw [← Finset.card_erase_add_one ha, pow_succ', mul_assoc, Finset.pow_card_mul_prod]
  refine hl.mul (IsIntegral.prod _ fun x hx ↦ ?_)
  rw [mul_sub]
  exact (hS a ha).sub (hS x (Finset.mem_of_mem_erase hx))
theorem isIntegral_rat_of_isIntegral_natCast_mul {F : Type*} [Field F] [CharZero F] {x : F}
    {b : ℕ} (hb : b ≠ 0) (hbx : IsIntegral ℤ ((b : F) * x)) : IsIntegral ℚ x := by
  have h := (isIntegral_algebraMap (R := ℚ) (x := ((b : ℚ)⁻¹))).mul (hbx.tower_top (A := ℚ))
  rwa [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hb), one_mul] at h
theorem isIntegral_of_pow_add_pow_eq_mul_pow {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {z c g : A} (hz : IsIntegral R z) (hc : IsIntegral R c)
    {n m k : ℕ} (hn : 0 < n) (hk : k < m)
    (hg : (g ^ n + c) ^ m = z * (g ^ n) ^ k) : IsIntegral R g := by
  let z' : integralClosure R A := ⟨z, hz⟩
  let c' : integralClosure R A := ⟨c, hc⟩
  have hpow : IsIntegral (integralClosure R A) (g ^ n) := by
    refine ⟨(Polynomial.X + Polynomial.C c') ^ m -
      Polynomial.C z' * Polynomial.X ^ k, ?_, ?_⟩
    · monicity!; simp [hk.le, hk.not_ge]
    · simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
        Subalgebra.algebraMap_apply] using sub_eq_zero.mpr hg
  exact isIntegral_trans g (hpow.of_pow hn)
end TauCeti
end
end
