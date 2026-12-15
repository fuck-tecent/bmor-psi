import Conjectures.Goldbach.Anon16Fermat7p11.Part7Classes

/- Resultant calculations adapted from bangbangcow, Anon16Fermat5p11.Part010
(55c73d3df), accounting for the nonmonic leading coefficient. -/
noncomputable section
namespace F711.D0
open Polynomial

theorem resultant_prod {P : K[X]} (hp : P.Monic) (Q : K[X]) {n : ℕ}
    (hq : Q.natDegree ≤ n) :
    algebraMap K (AlgebraicClosure K) (resultant P Q P.natDegree n) =
      ((P.aroots (AlgebraicClosure K)).map (fun z => aeval z Q)).prod := by
  let ι := algebraMap K (AlgebraicClosure K)
  have he := resultant_eq_prod_eval (P.map ι) (Q.map ι) n (natDegree_map_le.trans hq)
    (IsAlgClosed.splits _)
  rw [hp.natDegree_map,resultant_map_map,(hp.map ι).leadingCoeff,one_pow,one_mul] at he
  simpa only [ι,aroots_def,eval_map_algebraMap] using he

theorem norm_resultant {f : K[X]} [Fact (Irreducible f)] (hf : f ≠ 0) (A : K[X]) {n : ℕ} (ha : A.natDegree ≤ n) :
    Algebra.norm K (AdjoinRoot.mk f A) = (f.leadingCoeff⁻¹)^n * resultant f A f.natDegree n := by
  classical
  let pb := AdjoinRoot.powerBasis hf
  let _ : FiniteDimensional K (AdjoinRoot f) := pb.finite
  have he : minpoly K pb.gen = C f.leadingCoeff⁻¹ * f := by
    rw [AdjoinRoot.powerBasis_gen,AdjoinRoot.minpoly_root hf,mul_comm]
  have hm : (minpoly K pb.gen).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)
  have hd : (minpoly K pb.gen).natDegree = f.natDegree := by
    rw [he,natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf))]
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [← resultant_C_mul_left, ← he, ← hd, Algebra.norm_eq_prod_embeddings, resultant_prod hm _ ha]
  let e : (AdjoinRoot f →ₐ[K] (AlgebraicClosure K)) ≃ {z // z ∈ (minpoly K pb.gen).aroots (AlgebraicClosure K)} := pb.liftEquiv'
  rw [Fintype.prod_equiv e (fun σ => σ (AdjoinRoot.mk f A)) (fun z => aeval z.val A) ?_]
  · rw [Finset.prod_mem_multiset _ _ (fun z => aeval z A) (by intro z; rfl),
      Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr]
    exact nodup_roots (minpoly.irreducible (show IsIntegral K pb.gen from Algebra.IsIntegral.isIntegral _)).separable.map
  · intro σ
    rw [show (e σ).val = σ pb.gen from pb.liftEquiv'_apply_coe _,
      aeval_algHom_apply,show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    exact congrArg σ (AdjoinRoot.aeval_eq A).symm

theorem resultant_square {f A V : K[X]} (ha : A.Monic) (hv : A ∣ f - V^2) :
    resultant A f = (resultant A V)^2 := by
  apply (algebraMap K (AlgebraicClosure K)).injective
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


local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

theorem d0_degree : d0.natDegree = 11 := by
  rw [← relative_degree, (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim]

theorem d0_leading : d0.leadingCoeff = 196 := by
  have h : (C (196 : K) * X^11).natDegree = 11 := by
    rw [natDegree_C_mul (by norm_num : (196 : K) ≠ 0), natDegree_X_pow]
  unfold d0
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree
    (by rw [h, natDegree_C]; decide)), leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_X_pow,mul_one]

def signed (A : K[X]) : L := AdjoinRoot.mk d0 ((-1)^A.natDegree*A)

theorem signed_ne {A : K[X]} (hc : IsCoprime d0 A) : signed A ≠ 0 := by
  unfold signed
  rw [map_mul, map_pow, map_neg, map_one]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (mt AdjoinRoot.mk_eq_zero.mp (Descent.d0_irreducible.coprime_iff_not_dvd.mp hc))

theorem signed_norm_square {A V : K[X]} (ha : A.Monic) (hv : A ∣ d0 - V^2) :
    IsSquare (Algebra.norm K (signed A)) := by
  have hd : (C ((-1:K)^A.natDegree)*A).natDegree ≤ A.natDegree := natDegree_C_mul_le _ _
  unfold signed
  rw [show ((-1:K[X])^A.natDegree*A)=C ((-1:K)^A.natDegree)*A by
    rw [map_pow,map_neg,map_one],norm_resultant Descent.d0_irreducible.ne_zero _ hd,
    resultant_C_mul_right, resultant_comm d0 A,← pow_mul,Nat.mul_comm A.natDegree,
    ←mul_assoc ((-1:K)^_),←sq,←pow_mul, mul_comm _ 2,pow_mul,neg_one_sq,one_pow,
    one_mul,resultant_square ha hv,d0_leading]
  refine (isSquare_iff_exists_sq _).mpr ⟨((14:K)⁻¹)^A.natDegree * resultant A V, ?_⟩
  rw [mul_pow, pow_right_comm _ _ 2, inv_pow (14:K), show (14:K)^2 = 196 by norm_num]

end F711.D0
end
