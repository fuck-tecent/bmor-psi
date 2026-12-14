import Conjectures.Goldbach.FctCube15.QField

open Polynomial Algebra NumberField Module

namespace FctCube15.Quintic

theorem minpoly_a : minpoly ℚ a = X^5-C (2:ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral_b a_relation), minpoly_b a_relation]
  norm_num [F, map_ofNat]

theorem norm_a : Algebra.norm ℚ a = 2 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [pb_gen,dim,minpoly_a] at h
  norm_num [coeff_X_pow] at h
  exact h

theorem discr_power : Algebra.discr ℚ pb.basis = 50000 := by
  have hh : aeval a (minpoly ℚ a).derivative = (5:K)*a^4 := by
    rw [minpoly_a,derivative_sub,derivative_X_pow,derivative_C]
    norm_num
  have hn : Algebra.norm ℚ (5:K) = 5^5 := by
    simpa [degree] using (Algebra.norm_natCast (S:=K) ℚ 5)
  rw [Algebra.discr_powerBasis_eq_norm,degree,pb_gen,hh,map_mul,map_pow,hn,norm_a]
  norm_num

noncomputable def shift : ℤ[X] := X^5+C 10*X^4+C 40*X^3+C 80*X^2+C 80*X^1+C 30
theorem monic_shift : shift.Monic := by unfold shift; monicity!
theorem degree_shift : shift.natDegree = 5 := by unfold shift; compute_degree!
theorem eisenstein_shift : shift.IsEisensteinAt (Ideal.span {(5:ℤ)}) := by
  constructor
  · rw [monic_shift.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_shift] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shift,coeff_X,coeff_X_pow,coeff_C_mul_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [shift,coeff_X_pow,coeff_C_mul_X_pow]

theorem p5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

theorem shift_min : minpoly ℤ (a-2) = shift := by
  apply minimum monic_shift (eisenstein_shift.irreducible
    ((Ideal.span_singleton_prime (by decide : (5:ℤ) ≠ 0)).mpr p5)
    monic_shift.isPrimitive (by rw [degree_shift]; decide))
  unfold shift
  simp only [map_add,map_mul,map_pow,aeval_X,map_ofNat]
  linear_combination a_relation

theorem shift_adjoin (R : Type*) [CommRing R] [Algebra R K] :
    adjoin R ({a-2}:Set K) = adjoin R ({a}:Set K) := by
  have h2 (x : K) : (2:K) ∈ adjoin R ({x}:Set K) := by
    simp
  apply le_antisymm
  · exact adjoin_singleton_le (sub_mem (subset_adjoin (Set.mem_singleton _)) (h2 _))
  · apply adjoin_singleton_le
    simpa using add_mem (subset_adjoin (R:=R) (Set.mem_singleton (a-2))) (h2 _)

set_option maxHeartbeats 950000 in
theorem in_adjoin {x : K} (hx : IsIntegral ℤ x) : x ∈ adjoin ℤ ({a}:Set K) := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hi hx
  rw [discr_power,pb_gen] at h
  have h2 : (2:ℤ)^4 • ((5:ℤ)^5 • x) ∈ adjoin ℤ ({a}:Set K) := by
    rw [← mul_smul, zsmul_eq_mul]
    rw [Algebra.smul_def] at h
    norm_num at h ⊢
    exact h
  have h5 := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb)
    Int.prime_two hi (hx.smul ((5:ℤ)^5)) h2 (by erw [pb_gen,minpoly_b a_relation]; exact eisenstein_F)
  have htop : adjoin ℚ ({a-2}:Set K) = ⊤ := (shift_adjoin ℚ).trans pb.adjoin_gen_eq_top
  let pb' := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (a-2)) htop
  rw [pb_gen] at h5
  rw [← shift_adjoin ℤ] at h5 ⊢
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb') p5
    ((integral_b a_relation).sub (show IsIntegral ℤ (2:K) by simpa only [one_add_one_eq_two] using (isIntegral_one.add isIntegral_one : IsIntegral ℤ ((1:K)+1)))) hx h5
    (by change (minpoly ℤ (a-2)).IsEisensteinAt _; erw [shift_min]; exact eisenstein_shift)

theorem integralCoordinates (x : 𝓞 K) :
    ∃ p q r s t : ℤ, x=(p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4 := by
  obtain ⟨p,q,r,s,t,he⟩ := adjoinCoordinates a_relation (in_adjoin x.isIntegral_coe)
  refine ⟨p,q,r,s,t,RingOfIntegers.coe_injective ?_⟩
  simp only [map_add,map_pow,map_mul,map_intCast]
  exact he

theorem discr_K : NumberField.discr K = 50000 := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  apply Int.cast_injective (α:=ℚ)
  rw [NumberField.coe_discr]
  convert (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K
    (b:=integralBasis K) (b':=pb.basis) ?_ ?_).trans discr_power using 1
  · intro i j
    rw [Basis.toMatrix_apply,pb.basis_eq_pow]
    let y : 𝓞 K := ⟨pb.gen^j.val,hi.pow j.val⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K y) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Basis.toMatrix_apply,NumberField.integralBasis_apply]
    have had := in_adjoin (RingOfIntegers.basis K j).isIntegral_coe
    rw [Algebra.adjoin_singleton_eq_range_aeval] at had
    obtain ⟨P,hP⟩ := had
    change aeval pb.gen P = _ at hP
    rw [← hP,aeval_eq_sum_range,map_sum,Finset.sum_apply']
    refine IsIntegral.sum _ fun n _ => ?_
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℤ ℚ K,← Algebra.smul_def,
      map_smul,algebraMap_smul]
    exact (PowerBasis.repr_gen_pow_isIntegral hi hmin _ _).smul _

end FctCube15.Quintic
