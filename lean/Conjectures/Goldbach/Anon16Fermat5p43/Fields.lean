import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part033

/- Degree 43 adaptation of Anon16Fermat5p29 Part1Parity and Part2Class.
   Use the integral basis candidates obtained by dividing powers by powers of five. -/
noncomputable section
namespace Fermat543.C43
open Polynomial NumberField

abbrev f : ℚ[X] := X^43 - C (-(5^43/4))

theorem irreducible_twisted :
    Irreducible (X^43 - C (-(5^43/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 43)
  intro b hb
  have hval := congrArg (padicValRat 2) hb
  have htwo : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hfour : padicValRat 2 (4:ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, htwo]
    norm_num
  have hfive : padicValRat 2 (5:ℚ) = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  rw [padicValRat.pow, padicValRat.neg,
    padicValRat.div (by norm_num : (5:ℚ)^43 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega


instance fieldFact : Fact (Irreducible f) := ⟨irreducible_twisted⟩
abbrev K := AdjoinRoot f
abbrev θ : K := AdjoinRoot.root f

theorem monic_f : f.Monic := monic_X_pow_sub_C _ (by decide)
theorem deg_f : f.natDegree = 43 := natDegree_X_pow_sub_C _
theorem field_degree : Module.finrank ℚ K = 43 :=
  (AdjoinRoot.powerBasis monic_f.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim monic_f.ne_zero).trans deg_f)

theorem theta_eq : θ^43 = -(5^43/4) := by
  have h := AdjoinRoot.mk_self (f := f)
  change AdjoinRoot.mk f (X^43 - C (-(5^43/4))) = 0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

def beta : K := 2*5^0*(-θ/5)^21

theorem beta_pow : beta^43 = 2*5^0 := by
  rw [beta,mul_pow,←pow_mul,mul_comm 21 43,pow_mul,div_pow,
    Odd.neg_pow (by decide : Odd 43),theta_eq]
  norm_num

def lambda : 𝓞 K :=
  ⟨beta, by
    apply IsIntegral.of_pow (n:=43) (by decide)
    rw [beta_pow]
    exact (isIntegral_natCast 2).mul ((isIntegral_natCast 5).pow _)⟩

theorem lambda_pow : lambda^43 = 2*5^0 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
    map_pow,map_mul,map_ofNat,map_pow,map_ofNat]
  exact beta_pow

theorem lambda_theta : (lambda:K)^2*θ = -5 := by
  change beta^2*θ = -5
  rw [beta,mul_pow,←pow_mul,div_pow,Even.neg_pow (by decide : Even (21*2))]
  linear_combination ((2*5^0:K)^2/5^(21*2))*theta_eq

theorem beta_generates : Algebra.adjoin ℚ ({beta} : Set K) = ⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis monic_f.ne_zero)
  rw [AdjoinRoot.powerBasis_gen]
  have ht : beta^2*θ = -5 := lambda_theta
  have h : θ = algebraMap ℚ K (-5/(2*5^0)) * beta^41 := by
    rw [map_div₀,map_neg,map_ofNat,map_mul,map_ofNat,map_pow,map_ofNat,div_mul_eq_mul_div,
      eq_div_iff (by norm_num)]
    linear_combination beta^41 * ht - θ * beta_pow
  change θ ∈ _
  rw [h]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton beta)) _)

def scaledTerm (i : ℕ) : 𝓞 K :=
  ⟨beta^i/5^(0*i/43), by
    apply IsIntegral.of_pow (n:=43) (by decide)
    have h : (beta^i/5^(0*i/43))^43 = 2^i*5^(0*i % 43) := by
      rw [div_pow,←pow_mul,Nat.mul_comm i 43,pow_mul,beta_pow,mul_pow,
        ←pow_mul,←pow_mul,div_eq_iff (pow_ne_zero _ (by norm_num : (5:K) ≠ 0)),mul_assoc,←pow_add,
        Nat.mul_comm (0*i/43),Nat.mod_add_div]
    rw [h]
    exact ((isIntegral_natCast 2).pow _).mul ((isIntegral_natCast 5).pow _)⟩

theorem beta_basis_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 43)
    (hg : pb.gen = beta) :
    Algebra.discr ℚ pb.basis = -(43^43*(2*5^0)^42) := by
  have hm : minpoly ℚ pb.gen = X^43-C (2*5^0) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
    · apply minpoly.dvd
      rw [map_sub,map_pow,aeval_X,hg,beta_pow,aeval_C,map_mul,map_pow,map_ofNat,map_ofNat,sub_self]
    · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]
  have hn : Algebra.norm ℚ pb.gen = 2*5^0 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hn,pb.finrank,hd]
  norm_num

set_option maxHeartbeats 1000000 in
theorem scaled_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 43) (hg : pb.gen = beta) :
    Algebra.discr ℤ (fun i : Fin pb.dim => scaledTerm i.val) = -(43^43*2^42) := by
  let w : Fin pb.dim → K := fun i => (scaledTerm i.val : K)
  let t : Fin pb.dim → ℚ := fun i => 5^(0*i.val/43)
  have hh := Algebra.discr_of_matrix_vecMul w (Matrix.diagonal t)
  have he : Matrix.vecMul w ((Matrix.diagonal t).map (algebraMap ℚ K)) = pb.basis := by
    funext i
    rw [Matrix.diagonal_map (map_zero _), Matrix.vecMul_diagonal, pb.basis_eq_pow, hg]
    change beta^i.val/5^(0*i.val/43)*algebraMap ℚ K (5^(0*i.val/43)) = _
    rw [map_pow,map_ofNat,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (5:K) ≠ 0))]
  have ht : (Matrix.diagonal t).det = 5^0 := by
    rw [Matrix.det_diagonal]
    unfold t
    rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => 0*i/43),hd]
    congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Fermat511.NormCert.discr_of_int]
  change Algebra.discr ℚ w = _
  rw [he,ht,beta_basis_discr pb hd hg] at hh
  apply mul_left_cancel₀ (show ((5:ℚ)^0)^2 ≠ 0 by positivity)
  rw [←hh]
  norm_num

theorem discr_bound : |discr K| ≤ 43^43 * 2^42 := by
  let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ beta) beta_generates
  have hg : pb.gen = beta := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hd := pb.finrank.symm.trans field_degree
  let w : Fin pb.dim → 𝓞 K := fun i => scaledTerm i.val
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = -(43^43*2^42) := scaled_discr pb hd hg
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd, ← dvd_neg, h]
  exact dvd_mul_left _ _

end Fermat543.C43

namespace Fermat543.D43
open Polynomial NumberField

abbrev f : ℚ[X] := X^43 - C (-(5^81/4))

theorem irreducible_twisted :
    Irreducible (X^43 - C (-(5^81/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 43)
  intro b hb
  have hval := congrArg (padicValRat 2) hb
  have htwo : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hfour : padicValRat 2 (4:ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, htwo]
    norm_num
  have hfive : padicValRat 2 (5:ℚ) = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  rw [padicValRat.pow, padicValRat.neg,
    padicValRat.div (by norm_num : (5:ℚ)^81 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega


instance fieldFact : Fact (Irreducible f) := ⟨irreducible_twisted⟩
abbrev K := AdjoinRoot f
abbrev θ : K := AdjoinRoot.root f

theorem monic_f : f.Monic := monic_X_pow_sub_C _ (by decide)
theorem deg_f : f.natDegree = 43 := natDegree_X_pow_sub_C _
theorem field_degree : Module.finrank ℚ K = 43 :=
  (AdjoinRoot.powerBasis monic_f.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim monic_f.ne_zero).trans deg_f)

theorem theta_eq : θ^43 = -(5^81/4) := by
  have h := AdjoinRoot.mk_self (f := f)
  change AdjoinRoot.mk f (X^43 - C (-(5^81/4))) = 0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

def beta : K := 2*5^24*(-θ/125)^21

theorem beta_pow : beta^43 = 2*5^24 := by
  rw [beta,mul_pow,←pow_mul,mul_comm 21 43,pow_mul,div_pow,
    Odd.neg_pow (by decide : Odd 43),theta_eq]
  norm_num

def lambda : 𝓞 K :=
  ⟨beta, by
    apply IsIntegral.of_pow (n:=43) (by decide)
    rw [beta_pow]
    exact (isIntegral_natCast 2).mul ((isIntegral_natCast 5).pow _)⟩

theorem lambda_pow : lambda^43 = 2*5^24 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
    map_pow,map_mul,map_ofNat,map_pow,map_ofNat]
  exact beta_pow

theorem lambda_theta : (lambda:K)^2*θ = -125 := by
  change beta^2*θ = -125
  rw [beta,mul_pow,←pow_mul,div_pow,Even.neg_pow (by decide : Even (21*2))]
  linear_combination ((2*5^24:K)^2/125^(21*2))*theta_eq

theorem beta_generates : Algebra.adjoin ℚ ({beta} : Set K) = ⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis monic_f.ne_zero)
  rw [AdjoinRoot.powerBasis_gen]
  have ht : beta^2*θ = -125 := lambda_theta
  have h : θ = algebraMap ℚ K (-125/(2*5^24)) * beta^41 := by
    rw [map_div₀,map_neg,map_ofNat,map_mul,map_ofNat,map_pow,map_ofNat,div_mul_eq_mul_div,
      eq_div_iff (by norm_num)]
    linear_combination beta^41 * ht - θ * beta_pow
  change θ ∈ _
  rw [h]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton beta)) _)

def scaledTerm (i : ℕ) : 𝓞 K :=
  ⟨beta^i/5^(24*i/43), by
    apply IsIntegral.of_pow (n:=43) (by decide)
    have h : (beta^i/5^(24*i/43))^43 = 2^i*5^(24*i % 43) := by
      rw [div_pow,←pow_mul,Nat.mul_comm i 43,pow_mul,beta_pow,mul_pow,
        ←pow_mul,←pow_mul,div_eq_iff (pow_ne_zero _ (by norm_num : (5:K) ≠ 0)),mul_assoc,←pow_add,
        Nat.mul_comm (24*i/43),Nat.mod_add_div]
    rw [h]
    exact ((isIntegral_natCast 2).pow _).mul ((isIntegral_natCast 5).pow _)⟩

theorem beta_basis_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 43)
    (hg : pb.gen = beta) :
    Algebra.discr ℚ pb.basis = -(43^43*(2*5^24)^42) := by
  have hm : minpoly ℚ pb.gen = X^43-C (2*5^24) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
    · apply minpoly.dvd
      rw [map_sub,map_pow,aeval_X,hg,beta_pow,aeval_C,map_mul,map_pow,map_ofNat,map_ofNat,sub_self]
    · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]
  have hn : Algebra.norm ℚ pb.gen = 2*5^24 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hn,pb.finrank,hd]
  norm_num

set_option maxHeartbeats 1000000 in
theorem scaled_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 43) (hg : pb.gen = beta) :
    Algebra.discr ℤ (fun i : Fin pb.dim => scaledTerm i.val) = -(43^43*10^42) := by
  let w : Fin pb.dim → K := fun i => (scaledTerm i.val : K)
  let t : Fin pb.dim → ℚ := fun i => 5^(24*i.val/43)
  have hh := Algebra.discr_of_matrix_vecMul w (Matrix.diagonal t)
  have he : Matrix.vecMul w ((Matrix.diagonal t).map (algebraMap ℚ K)) = pb.basis := by
    funext i
    rw [Matrix.diagonal_map (map_zero _), Matrix.vecMul_diagonal, pb.basis_eq_pow, hg]
    change beta^i.val/5^(24*i.val/43)*algebraMap ℚ K (5^(24*i.val/43)) = _
    rw [map_pow,map_ofNat,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (5:K) ≠ 0))]
  have ht : (Matrix.diagonal t).det = 5^483 := by
    rw [Matrix.det_diagonal]
    unfold t
    rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => 24*i/43),hd]
    congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Fermat511.NormCert.discr_of_int]
  change Algebra.discr ℚ w = _
  rw [he,ht,beta_basis_discr pb hd hg] at hh
  apply mul_left_cancel₀ (show ((5:ℚ)^483)^2 ≠ 0 by positivity)
  rw [←hh]
  rw [show (5:ℚ)^483 = 5^241 * 5^242 by rw [← pow_add]]
  norm_num

theorem discr_bound : |discr K| ≤ 43^43 * 10^42 := by
  let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ beta) beta_generates
  have hg : pb.gen = beta := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hd := pb.finrank.symm.trans field_degree
  let w : Fin pb.dim → 𝓞 K := fun i => scaledTerm i.val
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = -(43^43*10^42) := scaled_discr pb hd hg
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd, ← dvd_neg, h]
  exact dvd_mul_left _ _

end Fermat543.D43
end
