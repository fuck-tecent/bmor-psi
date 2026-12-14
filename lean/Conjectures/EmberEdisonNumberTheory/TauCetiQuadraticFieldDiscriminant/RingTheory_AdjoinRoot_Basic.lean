import Mathlib.RingTheory.AdjoinRoot
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.RingTheory_Ideal_Operations

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/AdjoinRoot/Basic.lean
-/

section

open Polynomial

namespace AdjoinRoot

variable {R S : Type*} [CommRing R]

section Map

variable [CommRing S]


 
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

end Map


 
theorem algHom_mk {g : R[X]} {B F : Type*} [Semiring B] [Algebra R B] [FunLike F (AdjoinRoot g) B]
    [AlgHomClass F R (AdjoinRoot g) B] (φ : F) (p : R[X]) :
    φ (mk g p) = aeval (φ (root g)) p := by
  rw [← aeval_eq, aeval_algHom_apply]

section AlgHomEquiv

variable [Semiring S] [Algebra R S]

variable (S) in




 
noncomputable def algHomEquiv (f : R[X]) :
    (AdjoinRoot f →ₐ[R] S) ≃ {x : S // aeval x f = 0} where
  toFun φ := ⟨φ (root f), by rw [← algHom_mk, mk_self, map_zero]⟩
  
  
  invFun x := Ideal.Quotient.liftₐ _ (aeval x.1) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul, x.2, mul_zero]
  left_inv φ := algHom_ext <| (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _)
  right_inv x := Subtype.ext <| (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _)

 
@[simp]
theorem coe_algHomEquiv_apply {f : R[X]} (φ : AdjoinRoot f →ₐ[R] S) :
    (algHomEquiv S f φ : S) = φ (root f) :=
  (rfl)

 
@[simp]
theorem algHomEquiv_symm_apply_root {f : R[X]} (x : {x : S // aeval x f = 0}) :
    (algHomEquiv S f).symm x (root f) = x :=
  congrArg Subtype.val ((algHomEquiv S f).apply_symm_apply x)

end AlgHomEquiv

 
@[simp]
theorem root_X_pow_sub_one_pow (n : ℕ) : root (X ^ n - 1 : R[X]) ^ n = 1 := by
  rw [← sub_eq_zero, ← mk_X, ← map_pow, ← map_one (mk _), ← map_sub, mk_self]


 
@[simp]
protected theorem root_X_pow_sub_C_pow (n : ℕ) (a : R) : root (X ^ n - C a) ^ n = of _ a := by
  rw [← sub_eq_zero, ← eval₂_root, eval₂_sub, eval₂_C, eval₂_pow, eval₂_X]

 
theorem isUnit_root_X_pow_sub_C {n : ℕ} {a : R} (ha : IsUnit a) (hn : n ≠ 0) :
    IsUnit (root (X ^ n - C a)) :=
  (isUnit_pow_iff hn).mp (by rw [AdjoinRoot.root_X_pow_sub_C_pow]; exact ha.map _)


 
@[simp]
lemma mk_modByMonic {g : R[X]} (p : R[X]) : mk g (Polynomial.modByMonic p g) = mk g p := by
  rw [Polynomial.modByMonic_eq_sub_mul_div, map_sub, map_mul, mk_self]
  simp


 
lemma exists_degree_lt_mk_eq [Nontrivial R] {g : R[X]} (hg : g.Monic) (a : AdjoinRoot g) :
    ∃ p, p.degree < g.degree ∧ a = mk g p := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  exact ⟨Polynomial.modByMonic q g, degree_modByMonic_lt q hg, by simp⟩



 
lemma mk_eq_mk_iff_of_degree_lt {g : R[X]} (hg : g.Monic) {p q : R[X]}
    (hp : p.degree < g.degree) (hq : q.degree < g.degree) : mk g p = mk g q ↔ p = q :=
  ⟨fun h ↦ by_contra fun hne ↦ mk_ne_zero_of_degree_lt hg (sub_ne_zero.mpr hne)
      ((degree_sub_le p q).trans_lt (max_lt hp hq)) (by rw [map_sub, h, sub_self]),
    fun h ↦ h ▸ rfl⟩



 
theorem eq_mulRight_of_root_mul {g : R[X]} {f : AdjoinRoot g →ₗ[R] AdjoinRoot g}
    (hf : ∀ x, f (root g * x) = root g * f x) :
    f = LinearMap.mulRight R (f 1) := by
  have hpow : ∀ i : ℕ, f (root g ^ i) = root g ^ i * f 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' (root g) i, hf, ih, ← mul_assoc, ← pow_succ' (root g) i]
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := mk_surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, LinearMap.mulRight_apply]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mk_C, mk_X, ← algebraMap_eq,
      ← Algebra.smul_def, map_smul, hpow n, LinearMap.mulRight_apply, smul_mul_assoc]




 
theorem root_X_pow_pow_mul_eq_zero_iff {n i : ℕ} (c : AdjoinRoot (X ^ n : R[X])) :
    root (X ^ n : R[X]) ^ i * c = 0 ↔ root (X ^ n : R[X]) ^ (n - i) ∣ c := by
  rcases le_or_gt i n with hi | hi
  · constructor
    · obtain ⟨p, rfl⟩ := mk_surjective c
      intro h
      rw [← mk_X, ← map_pow, ← map_mul, mk_eq_zero, ← pow_mul_pow_sub X hi] at h
      obtain ⟨q, hq⟩ := h
      rw [mul_assoc] at hq
      obtain rfl := (isRegular_X_pow i).left hq
      exact ⟨mk _ q, by rw [map_mul, map_pow, mk_X]⟩
    · rintro ⟨d, rfl⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi, ← mk_X, ← map_pow, mk_self, zero_mul]
  · have h0 : root (X ^ n : R[X]) ^ i = 0 := by
      rw [← mk_X, ← map_pow, mk_eq_zero]
      exact pow_dvd_pow X hi.le
    simp [h0, Nat.sub_eq_zero_of_le hi.le]



 
theorem root_X_pow_pow_sub_mul_eq_zero_iff {n i : ℕ} (c : AdjoinRoot (X ^ n : R[X])) :
    root (X ^ n : R[X]) ^ (n - i) * c = 0 ↔ root (X ^ n : R[X]) ^ i ∣ c := by
  rcases le_or_gt i n with hi | hi
  · simpa only [Nat.sub_sub_self hi] using root_X_pow_pow_mul_eq_zero_iff (i := n - i) c
  · have h0 : root (X ^ n : R[X]) ^ i = 0 := by
      rw [← mk_X, ← map_pow, mk_eq_zero]
      exact pow_dvd_pow X hi.le
    simp [h0, Nat.sub_eq_zero_of_le hi.le]


 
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
  have hsurj : Function.Surjective φ := by
    simp only [φ, algHomOfDvd, coe_mapAlgHom]
    exact map_surjective Function.surjective_id (by simpa using pow_dvd_pow X hp)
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
  LinearEquiv.refl R _

 
@[simp]
theorem quotientSpanEquivAdjoinRoot_mk (f g : R[X]) :
    quotientSpanEquivAdjoinRoot f (Ideal.Quotient.mk (R[X] ∙ f) g) = AdjoinRoot.mk f g := (rfl)


 
@[simp]
theorem quotientSpanEquivAdjoinRoot_smul (f g : R[X]) (y : R[X] ⧸ R[X] ∙ f) :
    quotientSpanEquivAdjoinRoot f (g • y) =
      AdjoinRoot.mk f g * quotientSpanEquivAdjoinRoot f y := by
  induction y using Submodule.Quotient.induction_on with
  | H h =>
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.mk_eq_mk,
      quotientSpanEquivAdjoinRoot_mk, quotientSpanEquivAdjoinRoot_mk, map_mul]

end Polynomial

end
