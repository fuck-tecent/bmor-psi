import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster020
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster022
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster017
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster018
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster019

section
/-! Signed norms and the resultant identity over the rational numbers. -/
noncomputable section
namespace F519Norm
open Polynomial


theorem resultant_prod {P : ℚ[X]} (hp : P.Monic) (Q : ℚ[X]) {n : ℕ}
    (hq : Q.natDegree ≤ n) :
    algebraMap ℚ (AlgebraicClosure ℚ) (resultant P Q P.natDegree n) =
      ((P.aroots (AlgebraicClosure ℚ)).map (fun z => aeval z Q)).prod := by
  let ι := algebraMap ℚ (AlgebraicClosure ℚ)
  have he := resultant_eq_prod_eval (P.map ι) (Q.map ι) n (natDegree_map_le.trans hq)
    (IsAlgClosed.splits _)
  rw [hp.natDegree_map,resultant_map_map,(hp.map ι).leadingCoeff,one_pow,one_mul] at he
  simpa only [ι,aroots_def,eval_map_algebraMap] using he

theorem norm_resultant {f : ℚ[X]} [Fact (Irreducible f)] (hf : f.Monic) (A : ℚ[X]) {n : ℕ} (ha : A.natDegree ≤ n) :
    Algebra.norm ℚ (AdjoinRoot.mk f A) = resultant f A f.natDegree n := by
  classical
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let _ : FiniteDimensional ℚ (AdjoinRoot f) := pb.finite
  have he : minpoly ℚ pb.gen = f := by
    rw [show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    have h := AdjoinRoot.minpoly_root hf.ne_zero
    rw [hf.leadingCoeff,inv_one,C_1,mul_one] at h
    exact h
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [Algebra.norm_eq_prod_embeddings,resultant_prod hf _ ha]
  let e : (AdjoinRoot f →ₐ[ℚ] (AlgebraicClosure ℚ)) ≃ {z // z ∈ (minpoly ℚ pb.gen).aroots (AlgebraicClosure ℚ)} := pb.liftEquiv'
  rw [Fintype.prod_equiv e (fun σ => σ (AdjoinRoot.mk f A)) (fun z => aeval z.val A) ?_]
  · rw [Finset.prod_mem_multiset _ _ (fun z => aeval z A) (by intro z; rfl),
      Finset.prod_eq_multiset_prod,Multiset.toFinset_val,he,Multiset.dedup_eq_self.mpr]
    exact nodup_roots (Fact.out : Irreducible f).separable.map
  · intro σ
    rw [show (e σ).val = σ pb.gen from pb.liftEquiv'_apply_coe _,
      aeval_algHom_apply,show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    exact congrArg σ (AdjoinRoot.aeval_eq A).symm

theorem resultant_square {f A V : ℚ[X]} (ha : A.Monic) (hv : A ∣ f - V^2) :
    resultant A f = (resultant A V)^2 := by
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [map_pow,resultant_prod ha _ le_rfl,resultant_prod ha _ le_rfl,←Multiset.prod_map_pow]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  have hzero : aeval z A = 0 := by
    rw [aroots_def,mem_roots (ha.map _).ne_zero,IsRoot.def,eval_map_algebraMap] at hz
    exact hz
  obtain ⟨W,hw⟩ := hv
  have hm := congrArg (aeval z) hw
  rw [map_sub,map_pow,map_mul,hzero,zero_mul] at hm
  exact sub_eq_zero.mp hm

theorem signed_norm_square {f : ℚ[X]} [Fact (Irreducible f)] (hf : f.Monic)
    {A V : ℚ[X]} (ha : A.Monic) (hv : A ∣ f - V^2) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk f ((-1)^A.natDegree*A))) := by
  have hd : (C ((-1:ℚ)^A.natDegree)*A).natDegree ≤ A.natDegree := natDegree_C_mul_le _ _
  rw [show ((-1:ℚ[X])^A.natDegree*A)=C ((-1:ℚ)^A.natDegree)*A by
    rw [map_pow,map_neg,map_one],norm_resultant hf _ hd,resultant_C_mul_right,
    resultant_comm f A,← pow_mul,Nat.mul_comm A.natDegree,←mul_assoc,←sq,←pow_mul,
    mul_comm _ 2,pow_mul,neg_one_sq,one_pow,one_mul,resultant_square ha hv]
  exact ⟨_,sq _⟩

end F519Norm
end
end

section
namespace F519CGood
open NumberField Polynomial IsDedekindDomain Fermat519.UBase
open scoped NumberField
noncomputable section

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem c19_parity_except_five (hf : F = X^19-C (-(5^19/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (5:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  by_cases h : (190:𝓞 K) ∈ v.asIdeal
  · have hm : F.Monic := by rw [hf]; monicity!
    have hd : Module.finrank ℚ K = 19 := by
      have hdeg : F.natDegree = 19 := by rw [hf,natDegree_X_pow_sub_C]
      exact (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim hm.ne_zero).trans hdeg)
    have hn := F519Norm.signed_norm_square hm ha hp
    have hβ := twist_to_pure (twist_equality hf)
    let b : 𝓞 K := ⟨_,integral_generator hβ⟩
    have hb : b^19 = 2 := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
      exact hβ
    rw [show (190:𝓞 K) = 2*(5*19) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · exact two_even hb hd v h2 hn
    rcases v.isPrime.mem_or_mem hrest with h5|h19
    · exact (hv h5).elim
    · exact nineteen_even hb hd v h19 hn
  · exact c19_good hf ha hp v h
end
end F519CGood
end

section
namespace F519Half.COverlap
open Polynomial CLocalTwo Fermat519.C19 Fermat519.UBase F519CGood
open LocalTwo (B up upP down upInj)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c19f) := ⟨F519C19.irreducible_twisted⟩

abbrev T := AdjoinRoot c19f
abbrev θ : T := AdjoinRoot.root c19f
def signed (p : B[X]) := AdjoinRoot.mk c19f ((-1)^(upP p).natDegree*upP p)

theorem cm : c19f.Monic := monic_X_pow_sub_C _ (by decide)
theorem cd : Module.finrank ℚ T = 19 :=
  (AdjoinRoot.powerBasis cm.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim cm.ne_zero).trans (natDegree_X_pow_sub_C _))

theorem pure_exists : ∃ b : 𝓞 T, b^19=2 ∧ (b:T)^2*θ= -5 := by
  have ht : θ^19 = -(5^19/4) := F519CGood.twist_equality (F:=c19f) rfl
  have hβ := twist_to_pure ht
  let b : 𝓞 T := ⟨_,integral_generator hβ⟩
  have hb : b^19=2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hβ
  have hne : (b:T) ≠ 0 := by
    intro h
    have hβ' : (b:T)^19=2 := hβ
    rw [h,zero_pow (by decide : 19 ≠ 0)] at hβ'
    norm_num at hβ'
  have hh : -5 / (b:T)^2=θ := twist_roundtrip ht
  exact ⟨b,hb,by rw [mul_comm];exact ((div_eq_iff (pow_ne_zero _ hne)).mp hh).symm⟩

theorem signed_eval (p : B[X]) :
    signed p=(-1:T)^p.natDegree*p.eval₂ ((algebraMap ℚ T).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:T)^(p.map up).natDegree*eval₂ (algebraMap ℚ T) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ c19f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ w.asIdeal → IsSquare (w.valuation T (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  rw [signed,signed_pin ha hu hp]
  constructor
  · intro w hw
    rw [map_mul,map_pow]
    obtain ⟨z,hz⟩ := F519CGood.c19_parity_except_five (F:=c19f) rfl hu hdiv w hw
    rw [hz]
    exact (IsSquare.sq _).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (F519Norm.signed_norm_square cm hu hdiv).mul (IsSquare.sq _)

theorem mapped_gap {A D : Type*} [CommRing A] [CommRing D] {a c : A} {r : ℕ}
    (h : Gap a r c) (φ : A →+* D) (hn : ∀ x : A, ¬a ∣ x → ¬φ a ∣ φ x) :
    Gap (φ a) r (φ c) := by
  obtain ⟨x,y,e,hy⟩ := h
  exact ⟨φ x,φ y,by rw [e,map_add,map_mul,map_pow,map_pow],hn _ hy⟩

end
end F519Half.COverlap
end
