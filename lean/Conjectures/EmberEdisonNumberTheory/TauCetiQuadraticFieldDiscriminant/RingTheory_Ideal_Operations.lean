import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.Algebra_Ring_Subgroup
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Operations
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.RingTheory_Regular_Pair
import Mathlib.Algebra.Ring.Regular
import Mathlib.Tactic.Nontriviality
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Pi

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/Ideal/Operations.lean
-/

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
  rw [one_eq_top] at h ⊢
  exact eq_top_mono mul_le_left h


 
theorem mul_pow_mem_pow {ϖ : R} (hϖ : ϖ ∈ I) (n : ℕ) (c : R) : c * ϖ ^ n ∈ I ^ n :=
  (I ^ n).mul_mem_left c (pow_mem_pow hϖ n)

 
theorem list_prod_mem_pow {l : List R} (h : ∀ a ∈ l, a ∈ I) : l.prod ∈ I ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [Submodule.pow_zero]
  | append_singleton l a ih =>
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton,
      Submodule.pow_succ]
    exact Ideal.mul_mem_mul (ih fun b hb ↦ h b (by simp [hb])) (h a (by simp))

end Mul

section CommSemiring

variable {R : Type*} [CommSemiring R]

 
theorem mul_mem_pow_add {I : Ideal R} {i j : ℕ} {x y : R} (hx : x ∈ I ^ i) (hy : y ∈ I ^ j) :
    x * y ∈ I ^ (i + j) := by
  rw [pow_add]
  exact mul_mem_mul hx hy

 
theorem mem_pow_zero (I : Ideal R) (r : R) : r ∈ I ^ 0 := by
  rw [pow_zero, one_eq_top]
  exact Submodule.mem_top

 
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
  rw [sq, span_pair_mul_span_pair, mul_comm v u, Set.insert_idem, Submodule.mem_span_triple]
  simp only [smul_eq_mul, sq, mul_assoc]


 
theorem mem_span_range_fin_two_sq_iff (v : Fin 2 → R) {x : R} :
    x ∈ span (Set.range v) ^ 2 ↔ ∃ a b c : R, x = a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2 := by
  have hv : Set.range v = {v 0, v 1} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [hv, mem_span_pair_sq]
  simp only [eq_comm]

end CommSemiring

section Surjective

variable {R : Type*} [Semiring R] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M]
    [Module R N]



 
theorem smul_top_eq_top_of_surjective (I : Ideal R) (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (h : I • (⊤ : Submodule R M) = ⊤) : I • (⊤ : Submodule R N) = ⊤ := by
  have := congrArg (Submodule.map f) h
  rwa [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf] at this

end Surjective


 
theorem image_fintypeLinearCombination_pi {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] (J : Ideal R) [J.IsTwoSided] (v : ι → M) :
    Fintype.linearCombination R v '' Set.univ.pi (fun _ ↦ (J : Set R)) =
      ((J • Submodule.span R (Set.range v) : Submodule R M) : Set M) := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem_smul (hc i trivial) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hx
    obtain ⟨c, hc, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum J v x).mp hx
    refine ⟨c, fun i _ ↦ hc i, ?_⟩
    rw [Fintype.linearCombination_apply,
      Finsupp.sum_fintype c (fun i a ↦ a • v i) fun _ ↦ zero_smul _ _]

section Prod

variable {A S ι : Type*} [CommMonoid A] [CommSemiring S]




 
theorem pow_card_mul_prod_induction [Fintype ι] {J : Ideal S} (P : Ideal S → A → Prop)
    (htop : ∀ x, P ⊤ x) (hmul : ∀ {I : Ideal S} {x y : A}, P I x → P J y → P (I * J) (x * y))
    {f : ι → A} (hf : ∀ i, P J (f i)) (g : A) :
    P (J ^ Fintype.card ι) (g * ∏ i, f i) := by
  classical
  suffices ∀ s : Finset ι, P (J ^ s.card) (g * ∏ i ∈ s, f i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using htop g
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, mul_left_comm,
      mul_comm (f i)]
    exact hmul ih (hf i)

end Prod

end Ideal

namespace Submodule

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V]
  [Module R V] [Module A V] [IsScalarTower R A V]




 
theorem mem_span_algebraMap_smul_iff (N : Submodule A V) (x : R) {v : V} :
    v ∈ Ideal.span {algebraMap R A x} • N ↔ ∃ w ∈ N, x • w = v := by
  constructor
  · intro hv
    refine smul_induction_on hv (fun r hr w hw ↦ ?_)
      fun _ _ ⟨w, hw, h⟩ ⟨w', hw', h'⟩ ↦
        ⟨w + w', N.add_mem hw hw', by rw [smul_add, h, h']⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    exact ⟨a • w, N.smul_mem a hw, by rw [mul_smul, algebraMap_smul, smul_comm]⟩
  · rintro ⟨w, hw, rfl⟩
    rw [← algebraMap_smul A]
    exact smul_mem_smul (Ideal.mem_span_singleton_self _) hw

end Submodule

namespace Submodule

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]

 
theorem mem_span_range_smul_top_iff_exists_fun {f : ι → R} {x : M} :
    x ∈ Ideal.span (Set.range f) • (⊤ : Submodule R M) ↔ ∃ m : ι → M, ∑ i, f i • m i = x := by
  rw [span_smul_eq, ← LinearMap.range_id, ← range_lsum_smul, LinearMap.mem_range,
    Finsupp.equivFunOnFinite.exists_congr_left]
  simp [Finsupp.sum_fintype]

end Submodule

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

 
theorem span_smul_le_iff {s : Set R} {p q : Submodule R M} :
    Ideal.span s • p ≤ q ↔ ∀ r ∈ s, ∀ x ∈ p, r • x ∈ q := by
  rw [← p.span_eq, span_smul_span, span_le, p.span_eq]
  exact ⟨fun h r hr x hx ↦ h ⟨r, hr, x, hx, rfl⟩, fun h ↦ by
    rintro _ ⟨r, hr, x, hx, rfl⟩
    exact h r hr x hx⟩


 
theorem span_mul_span_mul_smul_le {s t : Set R} {K : Ideal R} {p q : Submodule R M}
    (h : ∀ j ∈ s, ∀ k ∈ t, ∀ k' ∈ K, ∀ x ∈ p, j • k • k' • x ∈ q) :
    (Ideal.span s * (Ideal.span t * K)) • p ≤ q := by
  rw [Submodule.mul_smul, Submodule.mul_smul]
  refine span_smul_le_iff.mpr fun j hj y hy ↦ ?_
  suffices h' : Ideal.span t • K • p ≤ q.comap (j • LinearMap.id) from mem_comap.mp (h' hy)
  refine span_smul_le_iff.mpr fun k hk y hy ↦ ?_
  suffices h' : K • p ≤ q.comap ((j * k) • LinearMap.id) by
    simpa only [mem_comap, LinearMap.smul_apply, LinearMap.id_apply, mul_smul] using h' hy
  exact smul_le.mpr fun k' hk' x hx ↦ by
    simpa only [mem_comap, LinearMap.smul_apply, LinearMap.id_apply, mul_smul] using
      h j hj k hk k' hk' x hx

end Submodule

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]



 
@[simp]
theorem map_subtype_smul_top_inf_comap (N₀ : Submodule R M) (J : Ideal R) (L : Submodule R M) :
    (J • ⊤ ⊓ L.comap N₀.subtype).map N₀.subtype = J • N₀ ⊓ L := by
  
  
  simp [← Submodule.map_inf_eq_map_inf_comap]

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
    (hspan : span (insert a S) = ⊤) : span (insert a S') = ⊤ :=
  eq_top_mono (span_mono <| Set.insert_subset (Set.mem_insert _ _) hsub) hspan


 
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
    (span s).IsTwoSided where
  mul_mem_of_left b hz := by
    refine Submodule.span_induction (p := fun z _ ↦ z * b ∈ span s)
      (fun z hz ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ ?_)
      (fun c x _ hx ↦ ?_) hz
    · rw [← (Semigroup.mem_center_iff.mp (hs hz) b)]
      exact mul_mem_left _ b (subset_span hz)
    · rw [add_mul]
      exact Ideal.add_mem _ hx hy
    · rw [smul_eq_mul, mul_assoc]
      exact mul_mem_left _ c hx

end Span

end Ideal

namespace LinearMap

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]


 
theorem apply_mem_of_mem_smul_top (f : M →ₗ[R] R) {I : Ideal R} [I.IsTwoSided] {x : M}
    (hx : x ∈ I • (⊤ : Submodule R M)) : f x ∈ I := by
  have := Submodule.smul_top_le_comap_smul_top I f hx
  rwa [Submodule.mem_comap, smul_eq_mul, Ideal.mul_top] at this

end LinearMap

namespace LinearMap

open Submodule

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]


 
theorem smul_ker_le_map_ker_comp {φ : P →ₗ[R] M} {K : Ideal R}
    (hφ : K • (⊤ : Submodule R M) ≤ range φ) (l : M →ₗ[R] N) :
    K • ker l ≤ (ker (l ∘ₗ φ)).map φ := by
  rw [ker_comp, map_comap_eq]
  exact le_inf ((smul_mono_right K le_top).trans hφ) smul_le_right

 
theorem smul_top_le_range_comp {φ : P →ₗ[R] M} {K : Ideal R}
    (hφ : K • (⊤ : Submodule R M) ≤ range φ) {l : M →ₗ[R] N} (hl : Function.Surjective l) :
    K • (⊤ : Submodule R N) ≤ range (l ∘ₗ φ) := by
  rw [range_comp, ← range_eq_top.mpr hl, range_eq_map l, ← map_smul'']
  exact map_mono hφ

end LinearMap

namespace Module.Basis

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]


 
theorem mem_smul_top_iff (b : Basis ι R M) {I : Ideal R} [I.IsTwoSided] {x : M} :
    x ∈ I • (⊤ : Submodule R M) ↔ ∀ i, b.repr x i ∈ I := by
  refine ⟨fun hx i ↦ LinearMap.apply_mem_of_mem_smul_top (b.coord i) hx, fun hx ↦ ?_⟩
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hx i) Submodule.mem_top

end Module.Basis

 
instance (priority := low) Ideal.isTwoSided_sup {R : Type*} [Semiring R] (I J : Ideal R)
    [I.IsTwoSided] [J.IsTwoSided] : (I ⊔ J).IsTwoSided where
  mul_mem_of_left b ha := by
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul]
    exact Submodule.add_mem _ (Ideal.mem_sup_left (I.mul_mem_right b hi))
      (Ideal.mem_sup_right (J.mul_mem_right b hj))


 
theorem Ideal.sup_pow_le_sup_pow_right {R : Type*} [Semiring R] (I J : Ideal R)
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





 
theorem Ideal.span_pair_pow_eq_span_singleton {R : Type*} [Ring R] {x z t : R} {n : ℕ}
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



 
theorem Ideal.span_pair_sq_eq_span_singleton_of_isCoprime {R : Type*} [CommSemiring R]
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
    · rw [mem_toSubmodule] at ht ht' ⊢
      exact add_mem ht (mul_mem ht' hπT)
    · rw [Submodule.restrictScalars_mem, Submodule.pow_succ]
      exact Ideal.mul_mem_mul hm' (Ideal.mem_span_singleton_self _)

end Subalgebra

namespace Ideal

variable {A : Type*} [CommRing A] {p q : A}


 
theorem span_singleton_pow_inf_span_singleton_pow_eq_span_singleton_mul_of_isSMulRegular
    (hp : IsSMulRegular A p) (hq : IsSMulRegular A q)
    (h : span {p} ⊓ span {q} = span {p * q}) (r s : ℕ) :
    span {p ^ r} ⊓ span {q ^ s} = span {p ^ r * q ^ s} := by
  have hreg : RingTheory.Sequence.IsWeaklyRegular A [p, q] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨hp, (hq.isSMulRegular_on_quot_iff_smul_top_inf_eq_smul
      (p • (⊤ : Submodule A A))).mpr ?_⟩
    simpa only [smul_smul, ← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul,
      mul_top, span_singleton_mul_span_singleton, inf_comm, mul_comm] using h.le
  exact hreg.span_singleton_pow_inf_span_singleton_pow_eq_span_singleton_mul r s


 
theorem span_singleton_pow_inf_span_singleton_pow_eq_span_singleton_mul [NoZeroDivisors A]
    (h : span {p} ⊓ span {q} = span {p * q}) (r s : ℕ) :
    span {p ^ r} ⊓ span {q ^ s} = span {p ^ r * q ^ s} := by
  nontriviality A
  by_cases hp : p = 0
  · subst p
    cases r <;> simp
  by_cases hq : q = 0
  · subst q
    cases s <;> simp
  exact span_singleton_pow_inf_span_singleton_pow_eq_span_singleton_mul_of_isSMulRegular
    (IsRegular.of_ne_zero' hp).left.isSMulRegular
    (IsRegular.of_ne_zero' hq).left.isSMulRegular h r s

end Ideal

end
