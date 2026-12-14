import Mathlib
import Conjectures.Erdos.P1083.Part007

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.AlgebraicGeometry.Seshadri.Bertini.SimultaneousHyperplanes
noncomputable section
namespace OAI
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
open scoped TensorProduct
local instance ddLocal395x8z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance ddLocal395x9z0 (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
local instance ddLocal395x119z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance ddLocal395x120z0 (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
variable {K σ : Type} [Field K]
def restrictHyperplaneHom {S T : Subfield K} (h : S ≤ T)
    (f : (MvPolynomial σ T)[X] →ₐ[T] K) : (MvPolynomial σ S)[X] →ₐ[S] K where
  toRingHom := f.toRingHom.comp (Polynomial.mapRingHom (MvPolynomial.map (Subfield.inclusion h)))
  commutes' s := by
    change f (Polynomial.map (MvPolynomial.map (Subfield.inclusion h))
      (C (MvPolynomial.C s))) = (s : K)
    simp only [map_C, MvPolynomial.map_C]
    exact f.commutes (Subfield.inclusion h s)
lemma restrictHyperplaneHom_injective {S T : Subfield K} (h : S ≤ T)
    (f : (MvPolynomial σ T)[X] →ₐ[T] K) (hf : Function.Injective f) :
    Function.Injective (restrictHyperplaneHom h f) :=
  hf.comp (Polynomial.map_injective _ (MvPolynomial.map_injective _ (Subfield.inclusion h).injective))
@[simp] lemma restrictHyperplaneHom_X {S T : Subfield K} (h : S ≤ T)
    (f : (MvPolynomial σ T)[X] →ₐ[T] K) : restrictHyperplaneHom h f X = f X := by
  change f (Polynomial.map _ X) = f X
  rw [Polynomial.map_X]
@[simp] lemma restrictHyperplaneHom_CX {S T : Subfield K} (h : S ≤ T)
    (f : (MvPolynomial σ T)[X] →ₐ[T] K) (i : σ) :
    restrictHyperplaneHom h f (C (MvPolynomial.X i)) = f (C (MvPolynomial.X i)) := by
  change f (Polynomial.map _ (C (MvPolynomial.X i))) = f (C (MvPolynomial.X i))
  simp only [map_C, MvPolynomial.map_X]
theorem common_hyperplane_field {ι : Type} [Countable ι]
    (S : ι → Subfield K) (hS : ∀ i, Countable (S i))
    (c : Set K) (hc : c.Countable) :
    ∃ T : Subfield K, Countable T ∧ c ⊆ T ∧ ∀ i, S i ≤ T := by
  let d : Set K := c ∪ ⋃ i, (S i : Set K)
  have hd : d.Countable := hc.union (Set.countable_iUnion fun i => by
    let := hS i
    exact Set.to_countable _)
  let T := Subfield.closure d
  have hT : Countable T := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le hd.le_aleph0 le_rfl))
  exact ⟨T, hT, fun _ hx => Subfield.subset_closure (Or.inl hx),
    fun i _ hx => Subfield.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩))⟩
theorem simultaneous_generic_hyperplane_parameters {ι : Type} [Countable ι]
    (P : ι → (σ → K) → K → Prop)
    (hP : ∀ i, ∃ S : Subfield K, Countable S ∧
      ∀ f : (MvPolynomial σ S)[X] →ₐ[S] K, Function.Injective f →
        P i (fun k => f (C (MvPolynomial.X k))) (f X))
    (c : Set K) (hc : c.Countable) :
    ∃ T : Subfield K, Countable T ∧ c ⊆ T ∧
      ∀ f : (MvPolynomial σ T)[X] →ₐ[T] K, Function.Injective f →
        ∀ i, P i (fun k => f (C (MvPolynomial.X k))) (f X) := by
  choose S hS hP using hP
  obtain ⟨T, hT, hcT, hST⟩ := common_hyperplane_field S hS c hc
  refine ⟨T, hT, hcT, fun f hf i => ?_⟩
  simpa only [restrictHyperplaneHom_CX, restrictHyperplaneHom_X] using
    hP i (restrictHyperplaneHom (hST i) f) (restrictHyperplaneHom_injective (hST i) f hf)
theorem independent_hyperplane_parameters [Fintype σ] [IsAlgClosed K] [Uncountable K]
    (T : Subfield K) [Countable T] :
    ∃ f : (MvPolynomial σ T)[X] →ₐ[T] K, Function.Injective f := by
  let : Countable (MvPolynomial σ T) := AddMonoidAlgebra.coeff_injective.countable
  let : Countable (AddMonoidAlgebra (MvPolynomial σ T) ℕ) :=
    AddMonoidAlgebra.coeff_injective.countable
  let : Countable (MvPolynomial σ T)[X] := Polynomial.toFinsupp_injective.countable
  have hcard : Cardinal.mk (FractionRing (MvPolynomial σ T)[X]) ≤ Cardinal.mk K := by
    rw [Cardinal.mk_fractionRing]
    exact Cardinal.mk_le_aleph0.trans (le_of_lt Cardinal.aleph0_lt_mk)
  obtain ⟨g⟩ := field_embedding_over_countable (R := T) hcard
  refine ⟨g.comp (IsScalarTower.toAlgHom T (MvPolynomial σ T)[X]
    (FractionRing (MvPolynomial σ T)[X])), ?_⟩
  change Function.Injective (fun x : (MvPolynomial σ T)[X] =>
    g (algebraMap (MvPolynomial σ T)[X] (FractionRing (MvPolynomial σ T)[X]) x))
  exact g.injective.comp (IsFractionRing.injective (MvPolynomial σ T)[X] (FractionRing (MvPolynomial σ T)[X]))
end
noncomputable section
open Polynomial
local instance ddLocal395x190z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance ddLocal395x191z0 (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
end
end MaximalSeshadri.BertiniIntegral
end
end
end OAI
end
