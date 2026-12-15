import Conjectures.Goldbach.Anon16Fermat5p13.A012

/- Adapted from Anon16Fermat5p11.Part033 by bangbangcow. -/
section
namespace Fermat513.NormCert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 13)
    (hx : pb.gen^13 = 2) : minpoly ℚ pb.gen = X^13 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

theorem pb_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 13)
    (hx : pb.gen^13 = 2) : Algebra.discr ℚ pb.basis = (13^13*2^12) := by
  have hm := pb_minpoly pb hd hx
  have hg : Algebra.norm ℚ pb.gen = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hg,pb.finrank,hd]
  norm_num

theorem discr_of_int {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → 𝓞 K) :
    (Algebra.discr ℤ w : ℚ) = Algebra.discr ℚ (fun i => (w i:K)) := by
  have h : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ w) =
      Algebra.traceMatrix ℚ (fun i => (w i:K)) := by
    ext i j
    change ((Algebra.traceMatrix ℤ w i j : ℤ) : ℚ) = _
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.coe_trace_int,
      RingOfIntegers.coe_eq_algebraMap, map_mul]
  exact (RingHom.map_det (Int.castRingHom ℚ) _).trans (congrArg Matrix.det h)

theorem field_discr_bound (pb : PowerBasis ℚ K) (hd : pb.dim = 13)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^13=2) :
    |discr K| ≤ 13^13 * 2^12 := by
  have hx : pb.gen^13 = 2 := by
    rw [hgen,RingOfIntegers.coe_eq_algebraMap, ←map_pow,hb,map_ofNat]
  let w : Fin pb.dim → 𝓞 K := fun i => b^i.val
  have hw : (fun i => (w i:K)) = pb.basis := by
    funext i
    rw [pb.basis_eq_pow,hgen]
    simp only [w, RingOfIntegers.coe_eq_algebraMap,map_pow]
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = (13^13*2^12) := by
    apply Int.cast_injective (α := ℚ)
    rw [discr_of_int,hw,pb_discr pb hd hx]
    norm_num
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd,h]
  exact dvd_mul_left _ _

end Fermat513.NormCert

end

section
namespace Fermat513.NormCert
open NumberField Polynomial

noncomputable def binomial : ℚ[X] := X^13 - C 2

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^13=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=13) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

theorem binomial_irred : Irreducible binomial := by
  apply irreducible_X_pow_sub_C_of_prime (show Nat.Prime 13 by decide)
  intro r hr
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_generator hr)
  rw [←ha,←map_pow] at hr
  have ht : a^13 = 2 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_ofNat,hr]
  have hab : a.natAbs^13 = 2 := by
    rw [←Int.natAbs_pow,ht]; rfl
  rcases le_or_gt a.natAbs 1 with h|h
  · have hh := Nat.pow_le_pow_left h 13
    rw [hab] at hh
    exact (by decide : ¬ (2:ℕ) ≤ 1^13) hh
  · have hh := Nat.pow_le_pow_left (show 2 ≤ a.natAbs from h) 13
    omega

instance instBinomial : Fact (Irreducible binomial) := ⟨binomial_irred⟩

noncomputable def genBasis := AdjoinRoot.powerBasis binomial_irred.ne_zero

theorem genBasis_dim : genBasis.dim = 13 := by
  rw [genBasis, AdjoinRoot.powerBasis_dim, binomial, natDegree_X_pow_sub_C]

theorem root_pow : (AdjoinRoot.root binomial)^13 = 2 := by
  have he : aeval (AdjoinRoot.root binomial) (X^13 - C (2:ℚ)) = 0 :=
    (AdjoinRoot.aeval_eq binomial).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat] at he
  exact sub_eq_zero.mp he

noncomputable def theta : 𝓞 (AdjoinRoot binomial) :=
  ⟨AdjoinRoot.root binomial,integral_generator root_pow⟩

theorem theta_pow : theta^13 = 2 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_ofNat]
  exact root_pow

theorem genBasis_gen : genBasis.gen = (theta:AdjoinRoot binomial) := by
  exact AdjoinRoot.powerBasis_gen binomial_irred.ne_zero

theorem root_discr_bound :
    |discr (AdjoinRoot binomial)| ≤ 13^13 * 2^12 :=
  field_discr_bound genBasis genBasis_dim theta genBasis_gen theta_pow

end Fermat513.NormCert

end
