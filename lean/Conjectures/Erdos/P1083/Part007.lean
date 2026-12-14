import Mathlib
import Conjectures.Erdos.P1083.Part006

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.AlgebraicGeometry.Seshadri.Bertini.CountableSpecialization
noncomputable section
namespace OAI
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Cardinal
theorem field_embedding_over_countable {R F K : Type} [Field R] [Countable R]
    [Field F] [Field K] [Algebra R F] [Algebra R K] [IsAlgClosed K]
    [Uncountable K] (hcard : #F ≤ #K) : Nonempty (F →ₐ[R] K) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R K
  have hK : #K = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      (Subtype.val : t → K) ht Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_mk
  have hst : #s ≤ #t := (Cardinal.mk_le_of_injective (f := (Subtype.val : s → F)) Subtype.val_injective).trans (hcard.trans_eq hK)
  obtain ⟨e⟩ := (Cardinal.le_def s t).mp hst
  let w : s → K := fun i => (e i : K)
  have hw : AlgebraicIndependent R w := ht.1.comp e e.injective
  let B := Algebra.adjoin R (Set.range (Subtype.val : s → F))
  let f : B →ₐ[R] K := (MvPolynomial.aeval w).comp hs.1.aevalEquiv.symm.toAlgHom
  have hf : Function.Injective f :=
    (algebraicIndependent_iff_injective_aeval.mp hw).comp hs.1.aevalEquiv.symm.injective
  let : Algebra B K := f.toRingHom.toAlgebra
  let : IsScalarTower R B K := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : Module.IsTorsionFree B K := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let : Algebra.IsAlgebraic B F := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : F →ₐ[B] K).restrictScalars R⟩
open scoped TensorProduct
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance ddLocal393x67z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance ddLocal393x68z0 (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance ddLocal393x118z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance ddLocal393x119z0 (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance ddLocal393x201z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
def polynomialQuotientBaseChange {R K n : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (I : Ideal (MvPolynomial n R)) :
    (K ⊗[R] (MvPolynomial n R ⧸ I)) ≃ₐ[K]
      MvPolynomial n K ⧸ I.map (MvPolynomial.map (algebraMap R K)) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := n) R K
  refine (Algebra.TensorProduct.tensorQuotientEquiv K (MvPolynomial n R) K I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change I.map (MvPolynomial.map (algebraMap R K)) =
    (I.map (Algebra.TensorProduct.includeRight : MvPolynomial n R →ₐ[R]
      K ⊗[R] MvPolynomial n R).toRingHom).map e.toRingHom
  rw [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  change MvPolynomial.map (algebraMap R K) p = e (1 ⊗ₜ[R] p)
  simp [e]
lemma polynomialQuotientBaseChange_tmul {R K n : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (I : Ideal (MvPolynomial n R)) (p : MvPolynomial n R) :
    polynomialQuotientBaseChange (K := K) I ((1 : K) ⊗ₜ[R] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R K) p) := by
  simp [polynomialQuotientBaseChange, Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1300000 in
theorem countable_model_with_elements {K A : Type} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {k : ℕ} (v : Fin k → A)
    (c : Set K) (hc : c.Countable) :
    ∃ (S : Subfield K), Countable S ∧ c ⊆ S ∧
      ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) S))
        (e : (K ⊗[S] (MvPolynomial (Fin n) S ⧸ I)) ≃ₐ[K] A)
        (v₀ : Fin k → MvPolynomial (Fin n) S ⧸ I),
        ∀ i, e (1 ⊗ₜ[S] v₀ i) = v i := by
  classical
  let : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n, I, e, q, hq⟩ := Algebra.FinitePresentation.iff.mp
    (inferInstance : Algebra.FinitePresentation K A)
  have hp : ∀ i, ∃ p : MvPolynomial (Fin n) K, e (Ideal.Quotient.mk I p) = v i := by
    intro i
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e.symm (v i))
    exact ⟨p, by rw [hp, e.apply_symm_apply]⟩
  choose p hp using hp
  let d : Finset K := (q.biUnion MvPolynomial.coeffs) ∪
    (Finset.univ.biUnion fun i => (p i).coeffs)
  let S := Subfield.closure (c ∪ (d : Set K))
  have hcount : Countable S := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le
      ((hc.union d.countable_toSet).le_aleph0) le_rfl))
  have lift_poly (f : MvPolynomial (Fin n) K) (hf : f.coeffs ⊆ d) :
      ∃ f₀ : MvPolynomial (Fin n) S, MvPolynomial.map S.subtype f₀ = f := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact ⟨⟨x, Subfield.subset_closure (Or.inr (hf hx))⟩, rfl⟩
  let I₀ := I.comap (MvPolynomial.map S.subtype)
  have hI : I₀.map (MvPolynomial.map S.subtype) = I := by
    apply le_antisymm Ideal.map_comap_le
    rw [← hq]
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨f₀, rfl⟩ := lift_poly f (fun x hx => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨f, hf, hx⟩))
    apply Ideal.mem_map_of_mem
    exact Ideal.subset_span hf
  have hp₀ : ∀ i, ∃ p₀ : MvPolynomial (Fin n) S, MvPolynomial.map S.subtype p₀ = p i := by
    intro i
    exact lift_poly (p i) (fun x hx => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
  choose p₀ hp₀ using hp₀
  let e₀ := (polynomialQuotientBaseChange (K := K) I₀).trans
    ((Ideal.quotientEquivAlgOfEq K hI).trans e)
  refine ⟨S, hcount, fun x hx => Subfield.subset_closure (Or.inl hx), n, I₀, e₀,
    fun i => Ideal.Quotient.mk I₀ (p₀ i), ?_⟩
  intro i
  change e ((Ideal.quotientEquivAlgOfEq K hI)
    (polynomialQuotientBaseChange I₀ (1 ⊗ₜ[S] Ideal.Quotient.mk I₀ (p₀ i)))) = _
  rw [polynomialQuotientBaseChange_tmul]
  change e ((Ideal.quotientEquivAlgOfEq K hI)
    (Ideal.Quotient.mk _ (MvPolynomial.map S.subtype (p₀ i)))) = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rw [hp₀, hp]
end
end MaximalSeshadri.BertiniIntegral
end
end
end OAI
end

-- OAI.AlgebraicGeometry.Seshadri.Bertini.Descent
noncomputable section
namespace OAI
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
def doubleBaseChange {R K A : Type*} [CommRing R] [CommRing K] [CommRing A]
    [Algebra R K] [Algebra R A] :
    (K ⊗[R] (A ⊗[R] A)) ≃ₐ[K] ((K ⊗[R] A) ⊗[K] (K ⊗[R] A)) :=
  (Algebra.TensorProduct.assoc R R K K A A).symm.trans
    (Algebra.TensorProduct.cancelBaseChange R K K (K ⊗[R] A) A).symm
@[simp] lemma doubleBaseChange_tmul {R K A : Type*} [CommRing R] [CommRing K] [CommRing A]
    [Algebra R K] [Algebra R A] (k : K) (a b : A) :
    (doubleBaseChange (R := R) (K := K) (A := A)) (k ⊗ₜ[R] (a ⊗ₜ[R] b)) =
      (k ⊗ₜ[R] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] b) := by
  simp [doubleBaseChange]
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance ddLocal394x99z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance ddLocal394x100z0 (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance ddLocal394x186z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance ddLocal394x187z0 (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
open scoped TensorProduct
local instance ddLocal394x243z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance ddLocal394x244z0 (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
end
end MaximalSeshadri.BertiniIntegral
end
end
end OAI
end

-- OAI.NumberTheory.Jacobsthal.Siegel.LinearShearHom
noncomputable section
namespace OAI
namespace Erdos970
section
section
namespace WeightedTorusJets.Geometry
open MvPolynomial
theorem totalDegree_aeval_le_of_linear {K σ τ : Type*} [CommSemiring K]
    (v : σ → MvPolynomial τ K) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (f : MvPolynomial σ K) : (MvPolynomial.aeval v f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  have hmul := totalDegree_mul (C (f.coeff d)) (d.prod fun i k => v i ^ k)
  simp only [totalDegree_C, zero_add] at hmul
  apply hmul.trans
  refine (totalDegree_finsetProd d.support (fun i => v i ^ d i)).trans ?_
  apply le_trans _ (le_totalDegree hd)
  apply Finset.sum_le_sum
  intro i _
  simpa only [Nat.mul_one] using
    (totalDegree_pow (v i) (d i)).trans (Nat.mul_le_mul_left (d i) (hv i))
end WeightedTorusJets.Geometry
namespace WeightedTorusJets.LinearNormalization
open MvPolynomial
variable {K : Type*} [Field K] {n : ℕ}
noncomputable def linearShearHom (c : Fin n → K) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  aeval (Fin.cases (X 0) (fun i => X i.succ + C (c i) * X 0))
@[simp] theorem linearShearHom_X_succ (c : Fin n → K) (i : Fin n) :
    linearShearHom c (X i.succ) = X i.succ + C (c i) * X 0 := by
  simp [linearShearHom]
theorem linearShearHom_comp_neg (c : Fin n → K) :
    (linearShearHom c).comp (linearShearHom (-c)) = AlgHom.id K _ := by
  ext i
  cases i using Fin.cases <;> simp [map_add, map_mul, linearShearHom]
noncomputable def linearShear (c : Fin n → K) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom (linearShearHom c) (linearShearHom (-c))
    (linearShearHom_comp_neg c) (by simpa using linearShearHom_comp_neg (-c))
theorem totalDegree_linearShear_le (c : Fin n → K) (f : MvPolynomial (Fin (n + 1)) K) :
    (linearShear c f).totalDegree ≤ f.totalDegree := by
  change (linearShearHom c f).totalDegree ≤ f.totalDegree
  apply WeightedTorusJets.Geometry.totalDegree_aeval_le_of_linear
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.cases_succ]
    apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    apply (totalDegree_mul _ _).trans
    simp
@[simp] theorem totalDegree_linearShear (c : Fin n → K)
    (f : MvPolynomial (Fin (n + 1)) K) :
    (linearShear c f).totalDegree = f.totalDegree := by
  apply le_antisymm (totalDegree_linearShear_le c f)
  have h := totalDegree_linearShear_le (-c) (linearShear c f)
  have hc : linearShear (-c) (linearShear c f) = f := by
    exact congrArg (fun h : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K => h f)
      (by simpa using linearShearHom_comp_neg (-c))
  simpa only [hc] using h
theorem eval_mul_of_isHomogeneous {σ : Type*} {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (a : K) (r : σ → K) :
    eval (fun i => a * r i) f = a ^ d * eval r f := by
  classical
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => simp only [map_add, ihp, ihq, mul_add]
  | monomial e b he =>
    rw [eval_monomial, eval_monomial]
    simp_rw [mul_pow, Finsupp.prod_mul]
    have he' : e.sum (fun _ k => k) = d := by
      simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using he
    have hp : e.prod (fun _ k => a ^ k) = a ^ d := by
      simpa only [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum] using congrArg (fun k => a ^ k) he'
    rw [hp]
    ring
theorem exists_eval_cons_one_ne_zero [Infinite K]
    {f : MvPolynomial (Fin (n + 1)) K} {d : ℕ}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    ∃ c : Fin n → K, eval (Fin.cons 1 c) f ≠ 0 := by
  have hxf : (X 0 : MvPolynomial (Fin (n + 1)) K) * f ≠ 0 :=
    mul_ne_zero (X_ne_zero _) hf0
  obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1) → K, eval r (X 0 * f) ≠ 0 := by
    by_contra h
    push Not at h
    exact hxf (((isHomogeneous_X K 0).mul hf).eq_zero_of_forall_eval_eq_zero h)
  have hrs : r 0 ≠ 0 ∧ eval r f ≠ 0 := by
    simpa only [map_mul, eval_X, mul_ne_zero_iff] using hr
  have hr0 := hrs.1
  have hrf := hrs.2
  refine ⟨fun i => (r 0)⁻¹ * r i.succ, ?_⟩
  have hc : Fin.cons 1 (fun i => (r 0)⁻¹ * r i.succ) =
      fun i => (r 0)⁻¹ * r i := by
    funext i
    cases i using Fin.cases <;> simp [hr0]
  rw [hc, eval_mul_of_isHomogeneous hf]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hr0)) hrf
end WeightedTorusJets.LinearNormalization
namespace WeightedTorusJets.LinearNormalization
open MvPolynomial Ideal Polynomial RingHom
variable {K : Type*} [Field K] {n : ℕ}
noncomputable def eliminationEquiv (c : Fin n → K) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  (linearShear c).trans (finSuccEquiv K n)
noncomputable def eliminationIdeal (c : Fin n → K)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :
    Ideal (Polynomial (MvPolynomial (Fin n) K)) := I.map (eliminationEquiv c)
noncomputable def eliminationQuotientEquiv (c : Fin n → K)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :
    (Polynomial (MvPolynomial (Fin n) K) ⧸ eliminationIdeal c I) ≃ₐ[K]
      MvPolynomial (Fin (n + 1)) K ⧸ I :=
  Ideal.quotientEquivAlg _ I (eliminationEquiv c).symm (by
    change I = Ideal.map (eliminationEquiv c).symm.toRingEquiv.toRingHom
      (Ideal.map (eliminationEquiv c).toRingEquiv.toRingHom I)
    rw [Ideal.map_map]
    have hc : (eliminationEquiv c).symm.toRingEquiv.toRingHom.comp
        (eliminationEquiv c).toRingEquiv.toRingHom = RingHom.id _ :=
      (eliminationEquiv c).toRingEquiv.symm_toRingHom_comp_toRingHom
    rw [hc, Ideal.map_id])
noncomputable def eliminationBaseHom (c : Fin n → K)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :
    MvPolynomial (Fin n) K →ₐ[MvPolynomial (Fin n) K]
      Polynomial (MvPolynomial (Fin n) K) ⧸ eliminationIdeal c I :=
  (Ideal.Quotient.mkₐ _ _).comp (Algebra.ofId _ _)
noncomputable def eliminationHom (c : Fin n → K)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K ⧸ I :=
  (eliminationQuotientEquiv c I).toAlgHom.comp
    ((eliminationBaseHom c I).restrictScalars K)
end WeightedTorusJets.LinearNormalization
namespace WeightedTorusJets.LinearNormalization
open MvPolynomial Ideal RingHom
variable {K : Type*} [Field K] {n : ℕ}
@[simp] theorem linearShear_apply_neg (c : Fin n → K)
    (f : MvPolynomial (Fin (n + 1)) K) :
    linearShear c (linearShear (-c) f) = f := by
  exact congrArg (fun h : MvPolynomial (Fin (n + 1)) K →ₐ[K]
    MvPolynomial (Fin (n + 1)) K => h f) (linearShearHom_comp_neg c)
@[simp] theorem eliminationQuotientEquiv_mk (c : Fin n → K)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (p : Polynomial (MvPolynomial (Fin n) K)) :
    eliminationQuotientEquiv c I (Ideal.Quotient.mk (eliminationIdeal c I) p) =
      Ideal.Quotient.mk I ((eliminationEquiv c).symm p) := by
  simp only [eliminationQuotientEquiv, Ideal.quotientEquivAlg_mk]
theorem eliminationHom_apply_raw (c : Fin n → K)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (p : MvPolynomial (Fin n) K) :
    eliminationHom c I p = Ideal.Quotient.mk I
      ((eliminationEquiv c).symm (Polynomial.C p)) := by
  exact eliminationQuotientEquiv_mk c I (Polynomial.C p)
theorem eliminationEquiv_linearShear_neg (c : Fin n → K)
    (f : MvPolynomial (Fin (n + 1)) K) :
    eliminationEquiv c (linearShear (-c) f) = finSuccEquiv K n f := by
  rw [eliminationEquiv, AlgEquiv.trans_apply, linearShear_apply_neg]
theorem eliminationEquiv_symm_C_X (c : Fin n → K) (i : Fin n) :
    (eliminationEquiv c).symm (Polynomial.C (MvPolynomial.X i)) =
      linearShear (-c) (MvPolynomial.X i.succ) := by
  apply (eliminationEquiv c).symm_apply_eq.mpr
  rw [eliminationEquiv_linearShear_neg, finSuccEquiv_X_succ]
@[simp] theorem eliminationHom_X (c : Fin n → K)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (i : Fin n) :
    eliminationHom c I (MvPolynomial.X i) =
      Ideal.Quotient.mk I (linearShear (-c) (MvPolynomial.X i.succ)) := by
  rw [eliminationHom_apply_raw, eliminationEquiv_symm_C_X]
end WeightedTorusJets.LinearNormalization
namespace WeightedTorusJets.Geometry
open MvPolynomial
local instance ddLocal424x275z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
end WeightedTorusJets.Geometry
namespace WeightedTorusJets.Geometry
open MvPolynomial
end WeightedTorusJets.Geometry
namespace WeightedTorusJets.LinearNormalization
open MvPolynomial
variable {K : Type*} [Field K] {n : ℕ}
end WeightedTorusJets.LinearNormalization
namespace WeightedTorusJets.LinearNormalization
open MvPolynomial Ideal RingHom
local instance ddLocal424x411z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
end WeightedTorusJets.LinearNormalization
namespace WeightedTorusJets.LinearNormalization
open MvPolynomial Ideal RingHom
local instance ddLocal424x459z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K]
end WeightedTorusJets.LinearNormalization
namespace WeightedTorusJets.LinearNormalization
open MvPolynomial Ideal RingHom
local instance ddLocal424x525z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K]
end WeightedTorusJets.LinearNormalization
namespace WeightedTorusJets.Geometry
end WeightedTorusJets.Geometry
namespace WeightedTorusJets.LinearNormalization
open MvPolynomial
local instance ddLocal424x614z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K]
end WeightedTorusJets.LinearNormalization
namespace WeightedTorusJets.LinearNormalization
open MvPolynomial Ideal RingHom
local instance ddLocal424x636z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
end WeightedTorusJets.LinearNormalization
end
end
end Erdos970
end OAI
end

-- OAI.Algebra.Determinantal.Multigraded
noncomputable section
namespace OAI
namespace PermanentBorder.Multigraded
open MvPolynomial
variable {K σ G : Type*} [Field K] [AddCommGroup G]
variable (w : σ → G)
abbrev Piece (d : G) := weightedHomogeneousSubmodule K w d
abbrev componentQuotient (I : Ideal (MvPolynomial σ K)) (d : G) :=
  Piece (K := K) w d ⧸
    (I.restrictScalars K).comap (Piece (K := K) w d).subtype
lemma project_mul {a : MvPolynomial σ K} {e : G}
    (ha : a.IsWeightedHomogeneous w e) (g : MvPolynomial σ K) (d : G) :
    weightedHomogeneousComponent w d (a * g) =
      a * weightedHomogeneousComponent w (d-e) g := by
  classical
  ext z
  simp only [coeff_weightedHomogeneousComponent, coeff_mul]
  have hi : (if Finsupp.weight w z = d then
      ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal z, a.coeff xy.1 * g.coeff xy.2 else 0) =
      ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal z,
        if Finsupp.weight w z = d then a.coeff xy.1 * g.coeff xy.2 else 0 := by
    rw [Finset.sum_ite_irrel]
    simp
  rw [hi]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ hxy
  have hsum : x+y=z := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  by_cases hx : a.coeff x = 0
  · simp [hx]
  · have hwe : Finsupp.weight w x = e := ha hx
    have hcond : Finsupp.weight w z = d ↔ Finsupp.weight w y = d-e := by
      rw [← hsum, map_add, hwe]
      rw [eq_sub_iff_add_eq, add_comm]
    simp only [hcond]
    split_ifs <;> simp
noncomputable def componentMap {I J : Ideal (MvPolynomial σ K)} (h : I ≤ J) (d : G) :
    componentQuotient w I d →ₗ[K] componentQuotient w J d :=
  Submodule.mapQ _ _ LinearMap.id (fun _ hx => h hx)
@[simp] lemma componentMap_mk {I J : Ideal (MvPolynomial σ K)} (h : I ≤ J)
    (d : G) (p : Piece (K := K) w d) :
    componentMap w h d (Submodule.Quotient.mk p) = Submodule.Quotient.mk p := rfl
noncomputable def mulPiece {a : MvPolynomial σ K} {e : G}
    (ha : a.IsWeightedHomogeneous w e) (d : G) :
    Piece (K := K) w (d-e) →ₗ[K] Piece (K := K) w d :=
  ((LinearMap.mulLeft K a).comp (Piece (K := K) w (d-e)).subtype).codRestrict _
    (fun p => by
      change IsWeightedHomogeneous w (a * p.val) d
      simpa only [add_sub_cancel] using ha.mul p.property)
@[simp] lemma mulPiece_val {a : MvPolynomial σ K} {e : G}
    (ha : a.IsWeightedHomogeneous w e) (d : G) (p : Piece (K := K) w (d-e)) :
    (mulPiece w ha d p).val = a*p.val := rfl
noncomputable def componentMul {a : MvPolynomial σ K} {e : G}
    (ha : a.IsWeightedHomogeneous w e) (I J : Ideal (MvPolynomial σ K))
    (h : ∀ p ∈ I, a*p ∈ J) (d : G) :
    componentQuotient w I (d-e) →ₗ[K] componentQuotient w J d :=
  Submodule.mapQ _ _ (mulPiece w ha d) (fun p hp => h p.val hp)
@[simp] lemma componentMul_mk {a : MvPolynomial σ K} {e : G}
    (ha : a.IsWeightedHomogeneous w e) (I J : Ideal (MvPolynomial σ K))
    (h : ∀ p ∈ I, a*p ∈ J) (d : G) (p : Piece (K := K) w (d-e)) :
    componentMul w ha I J h d (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (mulPiece w ha d p) := rfl
structure FactorPair where
  left : MvPolynomial σ K
  right : MvPolynomial σ K
  leftDegree : G
  rightDegree : G
  left_homogeneous : left.IsWeightedHomogeneous w leftDegree
  right_homogeneous : right.IsWeightedHomogeneous w rightDegree
end PermanentBorder.Multigraded
namespace PermanentBorder.Multigraded
open MvPolynomial
section Blocks
variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι] [DecidableEq ι]
noncomputable def blockWeight (group : σ → ι) (v : σ) : ι → ℤ :=
  Pi.single (group v) 1
lemma sum_blockWeight (group : σ → ι) (m : σ →₀ ℕ) :
    ∑ j, Finsupp.weight (blockWeight group) m j = (m.degree : ℤ) := by
  classical
  rw [Finsupp.weight_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_comm]
  simp only [blockWeight, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_eq_sum]
  simp
lemma finite_block_degree (group : σ → ι) (d : ι → ℤ) :
    Set.Finite {m : σ →₀ ℕ | Finsupp.weight (blockWeight group) m = d} := by
  apply (Finsupp.finite_of_degree_le (∑ j, d j).toNat).subset
  intro m hm
  have hs := sum_blockWeight group m
  rw [hm] at hs
  change m.degree ≤ (∑ j, d j).toNat
  rw [hs]
  simp
instance blockPiece_finite (group : σ → ι) (d : ι → ℤ) :
    Module.Finite K (Piece (K := K) (blockWeight group) d) := by
  rw [Piece, weightedHomogeneousSubmodule_eq_finsupp_supported]
  have := (finite_block_degree group d).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K
    {m | Finsupp.weight (blockWeight group) m = d})
end Blocks
end PermanentBorder.Multigraded
namespace PermanentBorder.Multigraded
open MvPolynomial
section LinearLeaves
variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι] [DecidableEq ι]
noncomputable def blockExponent (group : σ → ι) (m : σ →₀ ℕ) (j : ι) : ℕ :=
  ∑ v ∈ Finset.univ.filter (group · = j), m v
end LinearLeaves
end PermanentBorder.Multigraded
end OAI
end

-- OAI.Algebra.Determinantal.RegularSections
noncomputable section
namespace OAI
namespace PermanentBorder.CI
open MvPolynomial Matrix
open scoped Classical
section Algebra
variable {R ι : Type*} [CommRing R] [Fintype ι]
lemma det_homogeneous {σ n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (MvPolynomial σ R)) (e : n → ℕ)
    (hA : ∀ i j, (A i j).IsHomogeneous (e i)) : A.det.IsHomogeneous (∑ i, e i) := by
  classical
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro p _
  have hp : (∏ i, A (p i) i).IsHomogeneous (∑ i, e (p i)) :=
    IsHomogeneous.prod _ _ _ (fun i _ => hA _ _)
  rw [Equiv.sum_comp] at hp
  change (p.sign : ℤ) • (∏ i, A (p i) i) ∈
    (homogeneousSubmodule σ R (∑ i, e i)).restrictScalars ℤ
  exact Submodule.smul_mem _ _ hp
end Algebra
end PermanentBorder.CI
end OAI
end

-- DistinctDistances.TrackD.DifferentialConstants
noncomputable section
namespace DistinctDistances.TrackD
open scoped TensorProduct
noncomputable section
open KaehlerDifferential
theorem mapBaseChange_injective_of_smooth
    (R E K : Type*) [CommRing R] [CommRing E] [CommRing K]
    [Algebra R E] [Algebra R K] [Algebra E K] [IsScalarTower R E K]
    [Algebra.FormallySmooth E K] : Function.Injective (mapBaseChange R E K) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R E K x).mp hx
  rw [Subsingleton.elim u 0, map_zero]
def rationalCoordinateDifferential :
    KaehlerDifferential ℂ (FractionRing (Polynomial ℂ)) →ₗ[FractionRing (Polynomial ℂ)]
      FractionRing (Polynomial ℂ) :=
  (((Algebra.linearMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))).comp
      (polynomialEquiv ℂ).toLinearMap).liftBaseChange (FractionRing (Polynomial ℂ))).comp
    (tensorKaehlerEquivOfFormallyEtale ℂ (Polynomial ℂ)
      (FractionRing (Polynomial ℂ))).symm.toLinearMap
theorem rationalCoordinateDifferential_X :
    rationalCoordinateDifferential
      (D ℂ (FractionRing (Polynomial ℂ))
        (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) Polynomial.X)) = 1 := by
  simp [rationalCoordinateDifferential,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, polynomialEquiv_D]
theorem differential_zero_isAlgebraic (K : Type*) [Field K] [Algebra ℂ K]
    [Algebra.EssFiniteType ℂ K] (x : K) (hx : D ℂ K x = 0) : IsAlgebraic ℂ x := by
  by_contra hAlg
  let E := FractionRing (Polynomial ℂ)
  have hi : Function.Injective (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] K) :=
    transcendental_iff_injective.mp hAlg
  let e : E →ₐ[ℂ] K := IsFractionRing.liftAlgHom hi
  letI : Algebra E K := e.toRingHom.toAlgebra
  letI : IsScalarTower ℂ E K := IsScalarTower.of_algHom e
  letI : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp ℂ E K
  have hz : algebraMap E K (algebraMap (Polynomial ℂ) E Polynomial.X) = x := by
    change e (algebraMap (Polynomial ℂ) E Polynomial.X) = x
    simp [e, IsFractionRing.lift_algebraMap]
  have ht : (1 : K) ⊗ₜ[E] D ℂ E (algebraMap (Polynomial ℂ) E Polynomial.X) = 0 := by
    apply (mapBaseChange_injective_of_smooth ℂ E K).eq_iff.mp
    simp only [mapBaseChange_tmul, map_D, one_smul, hz, hx, map_zero]
  let detector : K ⊗[E] KaehlerDifferential ℂ E →ₗ[K] K :=
    ((Algebra.linearMap E K).comp rationalCoordinateDifferential).liftBaseChange K
  have h01 : (1 : K) = 0 := by
    have := congrArg detector ht
    dsimp only [detector, E] at this
    erw [LinearMap.liftBaseChange_tmul] at this
    simpa only [LinearMap.comp_apply, rationalCoordinateDifferential_X,
      Algebra.linearMap_apply, map_one, one_smul, map_zero] using this
  exact one_ne_zero h01
theorem differential_zero_is_constant (K : Type*) [Field K] [Algebra ℂ K]
    [Algebra.EssFiniteType ℂ K] (x : K) (hx : D ℂ K x = 0) :
    ∃ c : ℂ, x = algebraMap ℂ K c := by
  have hAlg := differential_zero_isAlgebraic K x hx
  have hm := minpoly.monic hAlg.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hAlg.isIntegral)
  have hroot := minpoly.aeval ℂ x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hd, hm,
    Polynomial.C_1, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    (add_eq_zero_iff_eq_neg)] at hroot
  exact ⟨-(minpoly ℂ x).coeff 0, by simpa only [map_neg] using hroot⟩
end
end DistinctDistances.TrackD
end

-- OAI.Geometry.Borsuk.SphereGeometry.OddSphereMap
noncomputable section
namespace OAI
namespace BorsukNine.SmithTheory
variable {K P Q : Type*} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup Q] [Module K Q]
lemma exists_factor_of_ker_le (N : P →ₗ[K] P) (φ : P →ₗ[K] Q)
    (h : LinearMap.ker N ≤ LinearMap.ker φ) : ∃ ψ : P →ₗ[K] Q, ψ.comp N = φ := by
  let ψ₀ : LinearMap.range N →ₗ[K] Q :=
    (N.ker.liftQ φ h).comp N.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := ψ₀.exists_extend
  refine ⟨ψ, ?_⟩
  ext x
  have he := LinearMap.congr_fun hψ ⟨N x, LinearMap.mem_range_self N x⟩
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, ψ₀,
    LinearEquiv.coe_toLinearMap, LinearMap.quotKerEquivRange_symm_apply_image,
    Submodule.mkQ_apply, Submodule.liftQ_apply] using he
lemma exists_factor_of_vanish_norm (N : P →ₗ[K] P)
    (hexact : LinearMap.ker N ≤ LinearMap.range N) (φ : P →ₗ[K] Q)
    (hφ : φ.comp N = 0) : ∃ ψ : P →ₗ[K] Q, ψ.comp N = φ := by
  apply exists_factor_of_ker_le N φ
  intro x hx
  obtain ⟨y, rfl⟩ := hexact hx
  exact LinearMap.congr_fun hφ y
lemma tower_augmentation_zero (d N : P →ₗ[K] P)
    (hd : d.comp d = 0) (hcomm : d.comp N = N.comp d)
    (hexact : LinearMap.ker N ≤ LinearMap.range N)
    (n : ℕ) (φ : P →ₗ[K] Q) (hφN : φ.comp N = 0) (hφd : φ.comp d = 0)
    (c : ℕ → P) (htower : ∀ i < n, d (c (i + 1)) = N (c i))
    (htop : N (c n) = 0) : φ (c 0) = 0 := by
  induction n generalizing φ c with
  | zero =>
    obtain ⟨ψ, hψ⟩ := exists_factor_of_vanish_norm N hexact φ hφN
    rw [← hψ, LinearMap.comp_apply, htop, map_zero]
  | succ n ih =>
    obtain ⟨ψ, hψ⟩ := exists_factor_of_vanish_norm N hexact φ hφN
    have hN : (ψ.comp d).comp N = 0 := by
      rw [LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc, hψ, hφd]
    have hd' : (ψ.comp d).comp d = 0 := by
      rw [LinearMap.comp_assoc, hd, LinearMap.comp_zero]
    have hh := ih (ψ.comp d) hN hd' (fun i => c (i + 1))
      (fun i hi => htower (i + 1) (Nat.add_lt_add_right hi 1)) htop
    rw [← hψ, LinearMap.comp_apply, ← htower 0 (Nat.zero_lt_succ n)]
    exact hh
end BorsukNine.SmithTheory
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.F2
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
variable {V : Type*} [DecidableEq V]
abbrev F₂ := ZMod 2
abbrev Chain (K : PreAbstractSimplicialComplex V) := {s : Finset V // s ∈ K} →₀ F₂
noncomputable def simplex (K : PreAbstractSimplicialComplex V) (s : Finset V) : Chain K := by
  classical
  exact if h : s ∈ K then Finsupp.single ⟨s, h⟩ 1 else 0
omit [DecidableEq V] in
lemma simplex_of_mem (K : PreAbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K) :
    simplex K s = Finsupp.single ⟨s, hs⟩ 1 := by simp [simplex, hs]
omit [DecidableEq V] in
@[simp] lemma simplex_empty (K : PreAbstractSimplicialComplex V) : simplex K ∅ = 0 := by
  have h : (∅ : Finset V) ∉ K := fun h => (K.isRelLowerSet_faces h).1.ne_empty rfl
  simp [simplex, h]
noncomputable def boundary (K : PreAbstractSimplicialComplex V) : Chain K →ₗ[F₂] Chain K := by
  classical
  exact Finsupp.linearCombination F₂ (fun s => ∑ a ∈ s.val, simplex K (s.val.erase a))
lemma boundary_simplex (K : PreAbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K) :
    boundary K (simplex K s) = ∑ a ∈ s, simplex K (s.erase a) := by
  classical
  simp [simplex_of_mem K hs, boundary, Finsupp.linearCombination_single]
lemma boundary_simplex_subset (K : PreAbstractSimplicialComplex V)
    {s t : Finset V} (ht : t ∈ K) (hs : s ⊆ t) :
    boundary K (simplex K s) = ∑ a ∈ s, simplex K (s.erase a) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact boundary_simplex K ((K.isRelLowerSet_faces ht).2 hs hn)
omit [DecidableEq V] in
lemma chain_add_self (K : PreAbstractSimplicialComplex V) (c : Chain K) : c + c = 0 := by
  ext s
  exact CharTwo.add_self_eq_zero _
lemma double_erase_sum (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    (∑ a ∈ s, ∑ b ∈ s.erase a, simplex K ((s.erase a).erase b)) = 0 := by
  classical
  let g (p : V × V) : Chain K := if p.1 = p.2 then 0 else simplex K ((s.erase p.1).erase p.2)
  have hg : (∑ a ∈ s, ∑ b ∈ s.erase a, simplex K ((s.erase a).erase b)) =
      ∑ p ∈ s ×ˢ s, g p := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _ha
    rw [← Finset.filter_ne, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _hb
    by_cases hab : a = b <;> simp [g, hab, Finset.filter_ne]
  rw [hg]
  apply Finset.sum_involution (fun p _ => p.swap)
  · intro p hp
    dsimp [g]
    by_cases he : p.1 = p.2
    · simp [he]
    · simp only [he, ite_false, Ne.symm he, Finset.erase_right_comm]
      exact chain_add_self K _
  · intro p hp hg he
    have h : p.1 = p.2 := congrArg Prod.snd he
    exact hg (by simp [g, h])
  · intro p hp
    exact Prod.swap_swap p
  · intro p hp
    exact Finset.mem_product.mpr (And.symm (Finset.mem_product.mp hp))
lemma boundary_twice_simplex (K : PreAbstractSimplicialComplex V)
    {s : Finset V} (hs : s ∈ K) : boundary K (boundary K (simplex K s)) = 0 := by
  classical
  rw [boundary_simplex K hs, map_sum]
  have h (a : V) : boundary K (simplex K (s.erase a)) =
      ∑ b ∈ s.erase a, simplex K ((s.erase a).erase b) :=
    boundary_simplex_subset K hs (Finset.erase_subset a s)
  simp_rw [h]
  exact double_erase_sum K s
lemma boundary_sq (K : PreAbstractSimplicialComplex V) :
    (boundary K).comp (boundary K) = 0 := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := boundary_twice_simplex K s.property
  rw [simplex_of_mem K s.property] at hs
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hs, smul_zero, LinearMap.zero_apply]
noncomputable def augmentation (K : PreAbstractSimplicialComplex V) : Chain K →ₗ[F₂] F₂ :=
  Finsupp.linearCombination F₂ (fun s => if s.val.card = 1 then 1 else 0)
omit [DecidableEq V] in
lemma augmentation_simplex (K : PreAbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K) :
    augmentation K (simplex K s) = if s.card = 1 then 1 else 0 := by
  simp [simplex_of_mem K hs, augmentation, Finsupp.linearCombination_single]
omit [DecidableEq V] in
lemma augmentation_simplex_subset (K : PreAbstractSimplicialComplex V)
    {s t : Finset V} (ht : t ∈ K) (hs : s ⊆ t) :
    augmentation K (simplex K s) = if s.card = 1 then 1 else 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact augmentation_simplex K ((K.isRelLowerSet_faces ht).2 hs hn)
lemma augmentation_boundary_simplex (K : PreAbstractSimplicialComplex V)
    {s : Finset V} (hs : s ∈ K) : augmentation K (boundary K (simplex K s)) = 0 := by
  classical
  rw [boundary_simplex K hs, map_sum]
  have hh (a : V) (ha : a ∈ s) : augmentation K (simplex K (s.erase a)) =
      if s.card = 2 then 1 else 0 := by
    rw [augmentation_simplex_subset K hs (Finset.erase_subset a s), Finset.card_erase_of_mem ha]
    have hc : s.card - 1 = 1 ↔ s.card = 2 := by omega
    simp only [hc]
  rw [Finset.sum_congr rfl hh]
  by_cases hc : s.card = 2
  · simpa [hc] using (show (2 : F₂) = 0 by decide)
  · simp [hc]
lemma augmentation_boundary (K : PreAbstractSimplicialComplex V) :
    (augmentation K).comp (boundary K) = 0 := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := augmentation_boundary_simplex K s.property
  rw [simplex_of_mem K s.property] at hs
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hs, smul_zero, LinearMap.zero_apply]
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.Maps
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
variable {V : Type*} [DecidableEq V]
section Maps
variable {W : Type*} [DecidableEq W]
noncomputable def mapSimplex (L : PreAbstractSimplicialComplex W) (f : V → W)
    (s : Finset V) : Chain L :=
  if (s.image f).card = s.card then simplex L (s.image f) else 0
omit [DecidableEq V] in
@[simp] lemma mapSimplex_empty (L : PreAbstractSimplicialComplex W) (f : V → W) :
    mapSimplex L f ∅ = 0 := by simp [mapSimplex]
noncomputable def mapChains (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W) : Chain K →ₗ[F₂] Chain L :=
  Finsupp.linearCombination F₂ (fun s => mapSimplex L f s.val)
omit [DecidableEq V] in
lemma mapChains_simplex (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    {s : Finset V} (hs : s ∈ K) : mapChains K L f (simplex K s) = mapSimplex L f s := by
  simp [simplex_of_mem K hs, mapChains, Finsupp.linearCombination_single]
omit [DecidableEq V] in
lemma mapChains_simplex_subset (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    {s t : Finset V} (ht : t ∈ K) (hs : s ⊆ t) :
    mapChains K L f (simplex K s) = mapSimplex L f s := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact mapChains_simplex K L f ((K.isRelLowerSet_faces ht).2 hs hn)
lemma image_erase_of_injOn (f : V → W) (s : Finset V) (h : Set.InjOn f s)
    {a : V} (ha : a ∈ s) : (s.erase a).image f = (s.image f).erase (f a) := by
  ext b
  constructor
  · intro hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_erase.mpr
    constructor
    · intro he
      exact (Finset.mem_erase.mp hx).1 (h (Finset.mem_of_mem_erase hx) ha he)
    · exact Finset.mem_image_of_mem f (Finset.mem_of_mem_erase hx)
  · intro hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨fun he => hne (congrArg f he), hx⟩, rfl⟩
lemma image_erase_collision (f : V → W) (s : Finset V) {a b : V}
    (hb : b ∈ s) (hne : a ≠ b) (he : f a = f b) : (s.erase a).image f = s.image f := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem f (Finset.mem_of_mem_erase hx)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases ha : x = a
    · subst x
      exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩, he.symm⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨ha, hx⟩, rfl⟩
lemma mapSimplex_boundary_degenerate (L : PreAbstractSimplicialComplex W)
    (f : V → W) (s : Finset V) (h : ¬ Set.InjOn f s) :
    (∑ a ∈ s, mapSimplex L f (s.erase a)) = 0 := by
  classical
  change ¬ ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b at h
  push Not at h
  obtain ⟨a, ha, b, hb, he, hne⟩ := h
  rw [Finset.sum_eq_add a b hne]
  · have hima := image_erase_collision f s hb hne he
    have himb := image_erase_collision f s ha hne.symm he.symm
    have hc : mapSimplex L f (s.erase a) = mapSimplex L f (s.erase b) := by
      simp only [mapSimplex, hima, himb, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]
    rw [hc]
    exact chain_add_self L _
  · intro c hc hca
    have hn : ¬ Set.InjOn f (s.erase c) := by
      intro hinj
      exact hne (hinj (Finset.mem_erase.mpr ⟨Ne.symm hca.1, ha⟩)
        (Finset.mem_erase.mpr ⟨Ne.symm hca.2, hb⟩) he)
    simp only [mapSimplex, Finset.card_image_iff, ite_eq_right hn]
  · exact fun hn => (hn ha).elim
  · exact fun hn => (hn hb).elim
lemma mapChains_boundary_simplex (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    (hf : ∀ s ∈ K, s.image f ∈ L) {s : Finset V} (hs : s ∈ K) :
    boundary L (mapChains K L f (simplex K s)) =
      mapChains K L f (boundary K (simplex K s)) := by
  rw [mapChains_simplex K L f hs, boundary_simplex K hs, map_sum]
  have h (a : V) : mapChains K L f (simplex K (s.erase a)) = mapSimplex L f (s.erase a) :=
    mapChains_simplex_subset K L f hs (Finset.erase_subset a s)
  simp_rw [h]
  by_cases hinj : Set.InjOn f s
  · rw [mapSimplex, ite_eq_left (Finset.card_image_iff.mpr hinj), boundary_simplex L (hf s hs)]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro a ha
      have hj : Set.InjOn f (s.erase a) := hinj.mono (Finset.erase_subset a s)
      rw [mapSimplex, ite_eq_left (Finset.card_image_iff.mpr hj), image_erase_of_injOn f s hinj ha]
    · exact hinj
  · rw [mapSimplex, ite_eq_right (mt Finset.card_image_iff.mp hinj), map_zero,
      mapSimplex_boundary_degenerate L f s hinj]
lemma mapChains_boundary (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    (hf : ∀ s ∈ K, s.image f ∈ L) :
    (boundary L).comp (mapChains K L f) = (mapChains K L f).comp (boundary K) := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := mapChains_boundary_simplex K L f hf s.property
  rw [simplex_of_mem K s.property] at hs
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hs]
omit [DecidableEq V] in
lemma mapChains_augmentation_simplex (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    (hf : ∀ s ∈ K, s.image f ∈ L) {s : Finset V} (hs : s ∈ K) :
    augmentation L (mapChains K L f (simplex K s)) = augmentation K (simplex K s) := by
  rw [mapChains_simplex K L f hs, augmentation_simplex K hs]
  by_cases hcard : (s.image f).card = s.card
  · rw [mapSimplex, ite_eq_left hcard, augmentation_simplex L (hf s hs), hcard]
  · have hne : s.card ≠ 1 := by
      intro hc
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      simp at hcard
    simp [mapSimplex, hcard, hne]
omit [DecidableEq V] in
lemma mapChains_augmentation (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    (hf : ∀ s ∈ K, s.image f ∈ L) :
    (augmentation L).comp (mapChains K L f) = augmentation K := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := mapChains_augmentation_simplex K L f hf s.property
  rw [simplex_of_mem K s.property] at hs
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hs]
end Maps
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.Equivariance
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
variable {V : Type*} [DecidableEq V]
section Equivariance
variable (K : PreAbstractSimplicialComplex V) (e : V ≃ V)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K)
noncomputable def faceEquiv : {s : Finset V // s ∈ K} ≃ {s : Finset V // s ∈ K} where
  toFun s := ⟨s.val.image e, (he s.val).mp s.property⟩
  invFun s := ⟨s.val.image e.symm, (he _).mpr (by simp [Finset.image_image, s.property])⟩
  left_inv s := Subtype.ext (by simp [Finset.image_image])
  right_inv s := Subtype.ext (by simp [Finset.image_image])
lemma faceEquiv_involutive (hi : Function.Involutive e) :
    Function.Involutive (faceEquiv K e he) := by
  intro s
  apply Subtype.ext
  change (s.val.image e).image e = s.val
  rw [Finset.image_image]
  have h : e ∘ e = id := funext hi
  rw [h, Finset.image_id]
lemma faceEquiv_free (hf : ∀ s ∈ K, s.image e ≠ s) :
    ∀ s, faceEquiv K e he s ≠ s := by
  intro s hh
  exact hf s.val s.property (congrArg Subtype.val hh)
lemma mapChains_equiv :
    mapChains K K e = (Finsupp.domLCongr (faceEquiv K e he)).toLinearMap := by
  apply Finsupp.lhom_ext
  intro s r
  have hc : (s.val.image e).card = s.val.card := Finset.card_image_iff.mpr e.injective.injOn
  simp only [mapChains, Finsupp.linearCombination_single, mapSimplex, ite_eq_left hc,
    simplex_of_mem K ((he s.val).mp s.property), LinearEquiv.coe_toLinearMap,
    Finsupp.domLCongr_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl
end Equivariance
section Cone
noncomputable def cone (K : PreAbstractSimplicialComplex V) (a : V) : Chain K →ₗ[F₂] Chain K :=
  Finsupp.linearCombination F₂ (fun s => if a ∈ s.val then 0 else simplex K (insert a s.val))
lemma cone_simplex (K : PreAbstractSimplicialComplex V) (a : V) {s : Finset V} (hs : s ∈ K) :
    cone K a (simplex K s) = if a ∈ s then 0 else simplex K (insert a s) := by
  simp [simplex_of_mem K hs, cone, Finsupp.linearCombination_single]
lemma cone_boundary_simplex (K : PreAbstractSimplicialComplex V) (a : V)
    {s : Finset V} (hs : s ∈ K) (hinsert : insert a s ∈ K) (ha : a ∉ s) :
    boundary K (cone K a (simplex K s)) = simplex K s + cone K a (boundary K (simplex K s)) +
      augmentation K (simplex K s) • simplex K {a} := by
  classical
  by_cases hc : s.card = 1
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc
    have hab : a ≠ b := by simpa using ha
    have hs' : ({a} : Finset V) ∈ K :=
      (K.isRelLowerSet_faces hinsert).2 (by simp) (Finset.singleton_nonempty a)
    rw [cone_simplex K a hs, ite_eq_right ha, boundary_simplex K hinsert,
      boundary_simplex K hs, augmentation_simplex K hs]
    simp [ha, Finset.erase_insert_of_ne hab]
  · have hn : s.Nonempty := (K.isRelLowerSet_faces hs).1
    have hc' : 2 ≤ s.card := by have := hn.card_pos; omega
    have he (b : V) (hb : b ∈ s) : (s.erase b).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hb]
      omega
    have heK (b : V) (hb : b ∈ s) : s.erase b ∈ K :=
      (K.isRelLowerSet_faces hs).2 (Finset.erase_subset b s) (he b hb)
    rw [cone_simplex K a hs, ite_eq_right ha, boundary_simplex K hinsert,
      augmentation_simplex K hs, ite_eq_right hc, zero_smul, add_zero,
      boundary_simplex K hs, map_sum, Finset.sum_insert ha, Finset.erase_insert ha]
    apply congrArg (fun z => simplex K s + z)
    apply Finset.sum_congr rfl
    intro b hb
    have hab : a ≠ b := by intro hh; subst b; exact ha hb
    have hn : a ∉ s.erase b := fun hh => ha (Finset.mem_of_mem_erase hh)
    rw [cone_simplex K a (heK b hb), ite_eq_right hn, Finset.erase_insert_of_ne hab]
lemma cone_boundary_simplex_all (K : PreAbstractSimplicialComplex V) (a : V)
    {s : Finset V} (hs : s ∈ K) (hinsert : insert a s ∈ K) :
    boundary K (cone K a (simplex K s)) = simplex K s + cone K a (boundary K (simplex K s)) +
      augmentation K (simplex K s) • simplex K {a} := by
  classical
  by_cases ha : a ∈ s
  · by_cases hc : s.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc
      have hab : a = b := Finset.mem_singleton.mp ha
      subst b
      rw [cone_simplex K a hs, ite_eq_left ha, map_zero, boundary_simplex K hs,
        augmentation_simplex K hs]
      simp [chain_add_self]
    · have hcn (b : V) (hb : b ∈ s) : (s.erase b).Nonempty := by
        have hn := (K.isRelLowerSet_faces hs).1.card_pos
        rw [← Finset.card_pos, Finset.card_erase_of_mem hb]
        omega
      have hcon : cone K a (boundary K (simplex K s)) = simplex K s := by
        rw [boundary_simplex K hs, map_sum]
        rw [Finset.sum_eq_single a]
        · rw [cone_simplex K a ((K.isRelLowerSet_faces hs).2 (Finset.erase_subset a s) (hcn a ha))]
          simp [Finset.insert_erase ha]
        · intro b hb hba
          rw [cone_simplex K a ((K.isRelLowerSet_faces hs).2 (Finset.erase_subset b s) (hcn b hb))]
          simp [Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩]
        · exact fun hn => False.elim (hn ha)
      rw [cone_simplex K a hs, ite_eq_left ha, map_zero, hcon,
        augmentation_simplex K hs, ite_eq_right hc, zero_smul, add_zero, chain_add_self]
  · exact cone_boundary_simplex K a hs hinsert ha
omit [DecidableEq V] in
lemma chain_eq_sum (K : PreAbstractSimplicialComplex V) (c : Chain K) :
    c = ∑ s ∈ c.support, c s • simplex K s.val := by
  conv_lhs => rw [← c.sum_single]
  simp [Finsupp.sum, simplex_of_mem K, Finsupp.smul_single]
lemma cone_boundary (K : PreAbstractSimplicialComplex V) (a : V) (c : Chain K)
    (hc : ∀ s ∈ c.support, insert a s.val ∈ K) :
    boundary K (cone K a c) = c + cone K a (boundary K c) +
      augmentation K c • simplex K {a} := by
  classical
  conv_lhs => rw [chain_eq_sum K c]
  rw [map_sum, map_sum]
  have he (s : { s : Finset V // s ∈ K }) (hs : s ∈ c.support) :
      boundary K (cone K a (c s • simplex K s.val)) =
        c s • simplex K s.val + cone K a (boundary K (c s • simplex K s.val)) +
        augmentation K (c s • simplex K s.val) • simplex K {a} := by
    rw [map_smul, map_smul, cone_boundary_simplex_all K a s.property (hc s hs)]
    simp only [smul_add, map_smul, smul_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← map_sum, ← map_sum, ← Finset.sum_smul, ← map_sum, ← chain_eq_sum K c]
end Cone
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Algebra.Determinantal.SmoothSlices
noncomputable section
namespace OAI
namespace PermanentBorder.SliceParameters
open MvPolynomial
abbrev DegreeIndex (σ : Type*) (d : ℤ) := {s : σ →₀ ℕ // (s.degree : ℤ) = d}
instance degreeIndex_finite {σ : Type*} [Finite σ] (d : ℤ) : Finite (DegreeIndex σ d) := by
  refine Set.Finite.to_subtype (s := {s : σ →₀ ℕ | (s.degree : ℤ) = d}) ?_
  apply (Finsupp.finite_of_degree_le d.toNat).subset
  intro s hs
  change (s.degree : ℤ) = d at hs
  change s.degree ≤ d.toNat
  rw [← hs]
  simp
noncomputable instance degreeIndex_fintype {σ : Type*} [Finite σ] (d : ℤ) :
    Fintype (DegreeIndex σ d) := Fintype.ofFinite _
lemma intWeight_degree {σ : Type*} (s : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (1 : ℤ)) s = (s.degree : ℤ) := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
lemma homogeneous_intWeight {K σ : Type*} [CommSemiring K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    f.IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) d := by
  intro s hs
  rw [intWeight_degree]
  have h : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf hs
  rw [h]
lemma homogeneous_sum_degree {K σ : Type*} [CommSemiring K] [Finite σ]
    {f : MvPolynomial σ K} {d : ℤ}
    (hf : f.IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) d) :
    f = ∑ s : DegreeIndex σ d, monomial s.val (f.coeff s.val) := by
  classical
  ext t
  rw [coeff_sum]
  by_cases ht : (t.degree : ℤ) = d
  · rw [Finset.sum_eq_single (⟨t,ht⟩ : DegreeIndex σ d)]
    · simp
    · intro s _ hs
      have he : s.val ≠ t := fun h => hs (Subtype.ext h)
      simp [coeff_monomial, he]
    · simp
  · have hz : f.coeff t = 0 := by
      by_contra hn
      exact ht (intWeight_degree t ▸ hf hn)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro s _
    have he : s.val ≠ t := fun h => ht (h ▸ s.property)
    simp [coeff_monomial, he]
lemma coeff_sum_degree {K σ : Type*} [CommSemiring K] [Finite σ]
    (d : ℤ) (b : DegreeIndex σ d → K) (s : DegreeIndex σ d) :
    (∑ t : DegreeIndex σ d, monomial t.val (b t)).coeff s.val = b s := by
  classical
  rw [coeff_sum, Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    have he : t.val ≠ s.val := fun h => ht (Subtype.ext h)
    simp [coeff_monomial, he]
  · simp
lemma sum_degree_homogeneous {K σ : Type*} [CommSemiring K] [Finite σ]
    (d : ℤ) (b : DegreeIndex σ d → K) :
    (∑ t : DegreeIndex σ d, monomial t.val (b t)).IsWeightedHomogeneous
      (fun _ : σ => (1 : ℤ)) d := by
  apply IsWeightedHomogeneous.sum
  intro t _
  exact isWeightedHomogeneous_monomial _ _ _ ((intWeight_degree t.val).trans t.property)
end PermanentBorder.SliceParameters
end OAI
end

-- OAI.Algebra.Determinantal.PlaneHilbert
noncomputable section
namespace OAI
namespace PermanentBorder.PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K : Type*} [Field K]
abbrev Plane := MvPolynomial (Fin 2) K
abbrev weight : Fin 2 → ℤ := fun _ => 1
abbrev H (d : ℤ) := Piece (K := K) weight d
noncomputable def pieceCoordinates (d : ℤ) : H (K := K) d ≃ₗ[K] (DegreeIndex (Fin 2) d → K) where
  toFun p s := p.val.coeff s.val
  invFun b := ⟨∑ s : DegreeIndex (Fin 2) d, monomial s.val (b s), sum_degree_homogeneous d b⟩
  left_inv p := Subtype.ext (homogeneous_sum_degree p.property).symm
  right_inv b := funext (coeff_sum_degree d b)
  map_add' p q := by ext s; rfl
  map_smul' c p := by ext s; exact coeff_smul s.val c p.val
instance piece_finite (d : ℤ) : Module.Finite K (H (K := K) d) :=
  Module.Finite.of_injective (pieceCoordinates d).toLinearMap (pieceCoordinates d).injective
lemma degree_fin_two (s : Fin 2 →₀ ℕ) : s.degree = s 0+s 1 := by
  rw [Finsupp.degree_eq_sum]
  exact Fin.sum_univ_two s
noncomputable def degreeIndexEquiv (n : ℕ) : DegreeIndex (Fin 2) (n : ℤ) ≃ Fin (n+1) where
  toFun s := ⟨s.val 0, by
    have hs : s.val 0+s.val 1 = n := by exact_mod_cast degree_fin_two s.val ▸ s.property
    omega⟩
  invFun i := ⟨Finsupp.equivFunOnFinite.symm (fun j => if j=0 then i.val else n-i.val), by
    rw [degree_fin_two]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ↓reduceIte, Fin.isValue]
    have hh : (1 : Fin 2) ≠ 0 := by decide
    simp only [hh, ↓reduceIte]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    have hs : s.val 0+s.val 1 = n := by exact_mod_cast degree_fin_two s.val ▸ s.property
    fin_cases i
    · simp
    · simp only [Finsupp.coe_equivFunOnFinite_symm]
      change (if (1 : Fin 2) = 0 then s.val 0 else n - s.val 0) = s.val 1
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      omega
  right_inv i := by
    apply Fin.ext
    simp
lemma finrank_piece (d : ℤ) : Module.finrank K (H (K := K) d) = (d+1).toNat := by
  rw [(pieceCoordinates d).finrank_eq, Module.finrank_pi]
  by_cases hd : 0 ≤ d
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [Fintype.card_congr (degreeIndexEquiv n), Fintype.card_fin]
    omega
  · have : IsEmpty (DegreeIndex (Fin 2) d) := ⟨fun s => by
      have hs : (0 : ℤ) ≤ s.val.degree := by positivity
      exact hd (s.property ▸ hs)⟩
    have hc : Fintype.card (DegreeIndex (Fin 2) d) = 0 := Fintype.card_eq_zero
    rw [hc]
    omega
end PermanentBorder.PlaneHilbert
namespace PermanentBorder.PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K : Type*} [Field K]
end PermanentBorder.PlaneHilbert
namespace PermanentBorder.PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K : Type*} [Field K]
lemma homogeneous_factor_right {a b : Plane (K := K)} {e t : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (h0 : a ≠ 0)
    (hab : (a*b).IsWeightedHomogeneous weight t) :
    b.IsWeightedHomogeneous weight (t-e) := by
  have hh := weightedHomogeneousComponent_eq_self hab
  rw [project_mul weight ha] at hh
  have hb : weightedHomogeneousComponent weight (t-e) b = b := mul_left_cancel₀ h0 hh
  rw [← hb]
  exact weightedHomogeneousComponent_mem weight b (t-e)
lemma mulPiece_injective {a : Plane (K := K)} {e : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (ha0 : a ≠ 0) (t : ℤ) :
    Function.Injective (mulPiece weight ha t) := by
  intro p q h
  apply Subtype.ext
  exact mul_left_cancel₀ ha0 (congrArg Subtype.val h)
noncomputable abbrev multiplicationRange {a : Plane (K := K)} {e : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (t : ℤ) :=
  LinearMap.range (mulPiece weight ha t)
lemma finrank_multiplicationRange {a : Plane (K := K)} {e : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (ha0 : a ≠ 0) (t : ℤ) :
    Module.finrank K (multiplicationRange ha t) = (t-e+1).toNat := by
  rw [LinearMap.finrank_range_of_inj (mulPiece_injective ha ha0 t), finrank_piece]
lemma multiplicationRange_inf {a b : Plane (K := K)} {e f : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (hb : b.IsWeightedHomogeneous weight f)
    (hb0 : b ≠ 0) (hab : IsRelPrime a b) (t : ℤ) :
    multiplicationRange ha t ⊓ multiplicationRange hb t =
      multiplicationRange (ha.mul hb) t := by
  ext p
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have huv : a*u.val = b*v.val := congrArg Subtype.val (hu.trans hv.symm)
    have hd : b ∣ u.val := hab.symm.dvd_of_dvd_mul_left ⟨v,huv⟩
    obtain ⟨w,hw⟩ := hd
    have hbw : (b*w).IsWeightedHomogeneous weight (t-e) := hw ▸ u.property
    have hwh := homogeneous_factor_right hb hb0 hbw
    have hh : (t-e)-f = t-(e+f) := by ring
    rw [hh] at hwh
    refine ⟨⟨w,hwh⟩,?_⟩
    apply Subtype.ext
    change (a*b)*w = p.val
    rw [mul_assoc, ← hw]
    exact congrArg Subtype.val hu
  · rintro ⟨w,hw⟩
    have hbw : (b*w.val).IsWeightedHomogeneous weight (t-e) := by
      convert hb.mul w.property using 1; ring
    have haw : (a*w.val).IsWeightedHomogeneous weight (t-f) := by
      convert ha.mul w.property using 1; ring
    constructor
    · refine ⟨⟨b*w.val,hbw⟩,?_⟩
      apply Subtype.ext
      change a*(b*w.val) = p.val
      rw [← mul_assoc]
      exact congrArg Subtype.val hw
    · refine ⟨⟨a*w.val,haw⟩,?_⟩
      apply Subtype.ext
      change b*(a*w.val) = p.val
      rw [← mul_assoc, mul_comm b a]
      exact congrArg Subtype.val hw
end PermanentBorder.PlaneHilbert
end OAI
end

-- DistinctDistances.TrackB.IncidenceBinomial
noncomputable section
namespace DistinctDistances.TrackB.IncidenceBinomial
open scoped BigOperators
noncomputable section
def pointBinomial (n : ℕ) (s : ℚ) : Polynomial ℚ :=
  Polynomial.C ((n.factorial : ℚ)⁻¹) *
    ∏ k ∈ Finset.range n, (Polynomial.X + Polynomial.C ((n : ℚ) - s - (k : ℚ)))
theorem pointBinomial_pascal (n : ℕ) (s : ℚ) :
    pointBinomial (n + 1) s - pointBinomial (n + 1) (s + 1) = pointBinomial n s := by
  let F : Polynomial ℚ := ∏ k ∈ Finset.range n,
    (Polynomial.X + Polynomial.C ((n : ℚ) - s - (k : ℚ)))
  have hleft : (∏ k ∈ Finset.range (n + 1),
      (Polynomial.X + Polynomial.C (((n + 1 : ℕ) : ℚ) - s - (k : ℚ)))) =
      (Polynomial.X + Polynomial.C ((n : ℚ) + 1 - s)) * F := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    congr 2
    ring
  have hright : (∏ k ∈ Finset.range (n + 1),
      (Polynomial.X + Polynomial.C (((n + 1 : ℕ) : ℚ) - (s + 1) - (k : ℚ)))) =
      F * (Polynomial.X + Polynomial.C (-s)) := by
    rw [Finset.prod_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    congr 1
    · apply Finset.prod_congr rfl
      intro k _
      congr 2
      ring
    · congr 2
      ring
  unfold pointBinomial
  rw [hleft, hright]
  change Polynomial.C _ * ((Polynomial.X + Polynomial.C _) * F) -
      Polynomial.C _ * (F * (Polynomial.X + Polynomial.C _)) = Polynomial.C _ * F
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hs : (n : ℚ) + 1 ≠ 0 := by positivity
  have hscalar : (((n + 1).factorial : ℚ)⁻¹) * ((n : ℚ) + 1) = (n.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  calc
    _ = Polynomial.C ((((n + 1).factorial : ℚ)⁻¹) * ((n : ℚ) + 1)) * F := by
      simp only [map_add, map_sub, map_mul, map_one, map_neg]
      ring
    _ = _ := by rw [hscalar]
theorem pointBinomial_taylor (n : ℕ) (s : ℚ) :
    pointBinomial n s = Polynomial.taylor (-s) (pointBinomial n 0) := by
  unfold pointBinomial
  rw [Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.prod_comp]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_zero]
  simp only [map_sub, map_neg]
  ring
theorem pointBinomial_degree (n : ℕ) (s : ℚ) : (pointBinomial n s).natDegree = n := by
  have hfac : ((n.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
  unfold pointBinomial
  rw [Polynomial.natDegree_C_mul hfac]
  rw [Polynomial.natDegree_prod_of_monic]
  · simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  · intro k _
    exact Polynomial.monic_X_add_C _
theorem pointBinomial_leadingCoeff (n : ℕ) (s : ℚ) :
    (pointBinomial n s).leadingCoeff = (n.factorial : ℚ)⁻¹ := by
  unfold pointBinomial
  simp only [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_prod, Polynomial.leadingCoeff_X_add_C,
    Finset.prod_const_one, mul_one]
def pointCoefficientPolynomial (n K : ℕ) : Polynomial ℚ :=
  (Polynomial.hasseDeriv K (pointBinomial n 0)).comp (-Polynomial.X)
theorem pointCoefficientPolynomial_eval (n K : ℕ) (s : ℚ) :
    (pointCoefficientPolynomial n K).eval s = (pointBinomial n s).coeff K := by
  rw [pointBinomial_taylor, Polynomial.taylor_coeff]
  simp [pointCoefficientPolynomial, Polynomial.eval_comp]
theorem pointCoefficientPolynomial_degree (n K : ℕ) :
    (pointCoefficientPolynomial n K).natDegree = n - K := by
  unfold pointCoefficientPolynomial
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X,
    mul_one, Polynomial.natDegree_hasseDeriv, pointBinomial_degree]
theorem pointCoefficientPolynomial_top (n K : ℕ) (hK : K ≤ n) :
    (pointCoefficientPolynomial n K).coeff (n - K) =
      (-1 : ℚ) ^ (n - K) / ((K.factorial : ℚ) * ((n - K).factorial : ℚ)) := by
  have hd : (Polynomial.hasseDeriv K (pointBinomial n 0)).natDegree = n - K := by
    rw [Polynomial.natDegree_hasseDeriv, pointBinomial_degree]
  have hcomp := Polynomial.coeff_comp_degree_mul_degree
    (p := Polynomial.hasseDeriv K (pointBinomial n 0))
    (q := (-Polynomial.X : Polynomial ℚ)) (by simp)
  simp only [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hd,
    Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X] at hcomp
  rw [pointCoefficientPolynomial, hcomp, Polynomial.leadingCoeff, hd,
    Polynomial.hasseDeriv_coeff]
  have hadd : n - K + K = n := by omega
  rw [hadd]
  have hb : (pointBinomial n 0).coeff n = (n.factorial : ℚ)⁻¹ := by
    have hb0 := Polynomial.coeff_natDegree (p := pointBinomial n 0)
    rw [pointBinomial_degree, pointBinomial_leadingCoeff] at hb0
    exact hb0
  rw [hb]
  have hchoose := Nat.choose_mul_factorial_mul_factorial hK
  have hchooseQ : (n.choose K : ℚ) * (K.factorial : ℚ) * ((n - K).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hchoose
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hKfac : (K.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
  have hdfac : ((n - K).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - K)
  field_simp
  exact hchooseQ
end
end DistinctDistances.TrackB.IncidenceBinomial
end

-- DistinctDistances.Foundations.ImageOpen
noncomputable section
namespace DistinctDistances
namespace ImageOpen
open Topology
section Spectrum
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
def genericPoint (R : Type*) [CommRing R] [IsDomain R] : PrimeSpectrum R := ⟨⊥, inferInstance⟩
theorem generic_mem_open {U : Set (PrimeSpectrum R)} (hU : IsOpen U) (hne : U.Nonempty) :
    genericPoint R ∈ U := by
  obtain ⟨x, hx⟩ := hne
  rw [PrimeSpectrum.eq_biUnion_of_isOpen hU] at hx
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
  apply hp
  change p ∉ (⊥ : Ideal R)
  intro hz
  have hpz : p = 0 := hz
  exact hxp (hpz ▸ x.asIdeal.zero_mem)
theorem constructible_generic_nhds {T : Set (PrimeSpectrum R)} (hT : IsConstructible T) :
    ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ genericPoint R ∈ U ∧
      ∀ x ∈ U, (x ∈ T ↔ genericPoint R ∈ T) := by
  induction hT using IsConstructible.empty_union_induction with
  | open_retrocompact V hV hc =>
    by_cases hg : genericPoint R ∈ V
    · exact ⟨V, hV, hg, fun x hx => ⟨fun _ => hg, fun _ => hx⟩⟩
    · have hv : V = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun x hx => hg (generic_mem_open hV ⟨x, hx⟩))
      subst V
      exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, by simp⟩
  | union V hV W hW ihV ihW =>
    obtain ⟨U, hU, hg, hue⟩ := ihV
    obtain ⟨Z, hZ, hgz, hze⟩ := ihW
    exact ⟨U ∩ Z, hU.inter hZ, ⟨hg, hgz⟩, fun x hx => or_congr (hue x hx.1) (hze x hx.2)⟩
  | compl V hV ih =>
    obtain ⟨U, hU, hg, he⟩ := ih
    exact ⟨U, hU, hg, fun x hx => not_congr (he x hx)⟩
theorem constructible_contains_basic {T : Set (PrimeSpectrum R)} (hT : IsConstructible T)
    (hg : genericPoint R ∈ T) : ∃ g : R, g ≠ 0 ∧ (PrimeSpectrum.basicOpen g : Set _) ⊆ T := by
  obtain ⟨U, hU, hu, he⟩ := constructible_generic_nhds hT
  rw [PrimeSpectrum.eq_biUnion_of_isOpen hU] at hu
  obtain ⟨g, hgU, hgg⟩ := Set.mem_iUnion₂.mp hu
  refine ⟨g, ?_, fun x hx => (he x (hgU hx)).mpr hg⟩
  simpa [genericPoint] using hgg
theorem dominant_open_image (f : R →+* S) (hf : f.FinitePresentation)
    (hinj : Function.Injective f) (p : S) (hp : p ≠ 0) :
    ∃ g : R, g ≠ 0 ∧ (PrimeSpectrum.basicOpen g : Set _) ⊆
      PrimeSpectrum.comap f '' (PrimeSpectrum.basicOpen p : Set _) := by
  apply constructible_contains_basic
    (PrimeSpectrum.isConstructible_comap_image hf PrimeSpectrum.isConstructible_basicOpen)
  refine ⟨genericPoint S, ?_, ?_⟩
  · simpa [genericPoint] using hp
  · apply PrimeSpectrum.ext
    change Ideal.comap f ⊥ = ⊥
    ext x
    change f x = 0 ↔ x = 0
    exact map_eq_zero_iff f hinj
end Spectrum
theorem maximal_avoiding {R : Type*} [CommRing R] [IsJacobsonRing R]
    (I : Ideal R) (hI : I.IsPrime) (p : R) (hp : p ∉ I) :
    ∃ J : Ideal R, J.IsMaximal ∧ I ≤ J ∧ p ∉ J := by
  by_contra h
  push_neg at h
  apply hp
  rw [← IsJacobsonRing.out (inferInstance : IsJacobsonRing R) hI.isRadical]
  rw [Ideal.jacobson, Ideal.mem_sInf]
  intro J hJ
  exact h J hJ.2 hJ.1
open MvPolynomial
theorem polynomial_point_image_contains_open {ι κ : Type} [Fintype ι] [Fintype κ]
    (φ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial κ ℂ) (P : Ideal (MvPolynomial κ ℂ)) [P.IsPrime]
    (p : MvPolynomial κ ℂ) (hp : p ∉ P) :
    ∃ h : MvPolynomial ι ℂ, h ∉ P.comap φ ∧
      ∀ y : ι → ℂ, (∀ f ∈ P.comap φ, aeval y f = 0) → aeval y h ≠ 0 →
        ∃ x : κ → ℂ, (∀ f ∈ P, aeval x f = 0) ∧ aeval x p ≠ 0 ∧
          ∀ i, aeval x (φ (X i)) = y i := by
  classical
  let Q : Ideal (MvPolynomial ι ℂ) := P.comap φ
  haveI : Q.IsPrime := Ideal.comap_isPrime φ P
  let ψ : (MvPolynomial ι ℂ ⧸ Q) →ₐ[ℂ] (MvPolynomial κ ℂ ⧸ P) := Ideal.quotientMapₐ P φ le_rfl
  have hinj : Function.Injective ψ := Ideal.quotientMap_injective
  have hft : ψ.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial ι ℂ ⧸ Q))
    have he : ψ.toRingHom.comp (algebraMap ℂ (MvPolynomial ι ℂ ⧸ Q)) =
        algebraMap ℂ (MvPolynomial κ ℂ ⧸ P) := by
      ext1 c
      exact ψ.commutes c
    rw [he]
    haveI : Algebra.FiniteType ℂ (MvPolynomial κ ℂ ⧸ P) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P)
        (Ideal.Quotient.mkₐ_surjective ℂ P)
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hfp : ψ.toRingHom.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp hft
  have hp0 : Ideal.Quotient.mk P p ≠ 0 := fun h0 => hp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨r, hr0, hr⟩ := dominant_open_image ψ.toRingHom hfp hinj _ hp0
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨h, fun hh => hr0 (Ideal.Quotient.eq_zero_iff_mem.mpr hh), ?_⟩
  intro y hy hyh
  let M : Ideal (MvPolynomial ι ℂ) := vanishingIdeal ℂ {y}
  have hQM : Q ≤ M := fun f hf => (mem_vanishingIdeal_singleton_iff y f).mpr (hy f hf)
  have hsurj : Function.Surjective (Ideal.Quotient.mk Q) := Ideal.Quotient.mk_surjective
  have hkerM : RingHom.ker (Ideal.Quotient.mk Q) ≤ M := by
    rw [Ideal.mk_ker]
    exact hQM
  have hMmax : M.IsMaximal := inferInstance
  haveI : (M.map (Ideal.Quotient.mk Q)).IsPrime := Ideal.map_isPrime_of_surjective hsurj hkerM
  have hcomapM : (M.map (Ideal.Quotient.mk Q)).comap (Ideal.Quotient.mk Q) = M := by
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.mpr hQM
  let xR : PrimeSpectrum (MvPolynomial ι ℂ ⧸ Q) := ⟨M.map (Ideal.Quotient.mk Q), inferInstance⟩
  have hxR : xR ∈ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk Q h) : Set _) := by
    change Ideal.Quotient.mk Q h ∉ M.map (Ideal.Quotient.mk Q)
    intro hmem
    have hhM : h ∈ M := by
      rw [← hcomapM]
      exact hmem
    exact hyh ((mem_vanishingIdeal_singleton_iff y h).mp hhM)
  obtain ⟨q, hq, hqx⟩ := hr hxR
  have hqp : Ideal.Quotient.mk P p ∉ q.asIdeal := hq
  have hqx' : q.asIdeal.comap ψ.toRingHom = M.map (Ideal.Quotient.mk Q) :=
    congrArg PrimeSpectrum.asIdeal hqx
  let q' : Ideal (MvPolynomial κ ℂ) := q.asIdeal.comap (Ideal.Quotient.mk P)
  haveI : q'.IsPrime := Ideal.comap_isPrime _ _
  have hpq' : p ∉ q' := hqp
  obtain ⟨J, hJ, hqJ, hpJ⟩ := maximal_avoiding q' inferInstance p hpq'
  have hsq : (Ideal.Quotient.mk P).comp (φ : MvPolynomial ι ℂ →+* MvPolynomial κ ℂ) =
      ψ.toRingHom.comp (Ideal.Quotient.mk Q) :=
    RingHom.ext fun _ => rfl
  have hq'M : q'.comap (φ : MvPolynomial ι ℂ →+* MvPolynomial κ ℂ) = M := by
    change (q.asIdeal.comap (Ideal.Quotient.mk P)).comap
      (φ : MvPolynomial ι ℂ →+* MvPolynomial κ ℂ) = M
    rw [Ideal.comap_comap, hsq, ← Ideal.comap_comap, hqx', hcomapM]
  have hcontract : J.comap (φ : MvPolynomial ι ℂ →+* MvPolynomial κ ℂ) = M := by
    symm
    apply Ideal.IsMaximal.eq_of_le hMmax (Ideal.comap_ne_top _ hJ.ne_top)
    rw [← hq'M]
    exact Ideal.comap_mono hqJ
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hJ
  refine ⟨x, ?_, ?_, ?_⟩
  · intro f hf
    have hfq : f ∈ q' := by
      change Ideal.Quotient.mk P f ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      exact q.asIdeal.zero_mem
    have hfJ := hqJ hfq
    rw [hx] at hfJ
    exact (mem_vanishingIdeal_singleton_iff x f).mp hfJ
  · intro h0
    apply hpJ
    rw [hx]
    exact (mem_vanishingIdeal_singleton_iff x p).mpr h0
  · intro i
    have hpoly : X i - C (y i) ∈ M := by
      apply (mem_vanishingIdeal_singleton_iff y _).mpr
      simp
    rw [← hcontract] at hpoly
    change φ (X i - C (y i)) ∈ J at hpoly
    rw [hx] at hpoly
    have hz := (mem_vanishingIdeal_singleton_iff x _).mp hpoly
    have hCφ : φ (C (y i)) = C (y i) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rfl
    rw [map_sub, hCφ, map_sub, aeval_C] at hz
    exact sub_eq_zero.mp hz
end ImageOpen
end DistinctDistances
end
