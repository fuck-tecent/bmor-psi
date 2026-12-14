import Conjectures.Goldbach.FctCube15.QField

open NumberField Algebra Polynomial Module
open scoped nonZeroDivisors

namespace FctCube15.Quintic

theorem norm_simple (n k : ℕ) (c : ℤ) (hk : n*k=6) :
    Algebra.norm ℤ (A^n - (c:𝓞 K)) = 2^n - c^5 := by
  let y : K := a^n - (c:K)
  have htop : adjoin ℚ ({y}:Set K) = ⊤ := by
    apply top_unique
    rw [← pb.adjoin_gen_eq_top,pb_gen]
    apply adjoin_singleton_le
    let S := adjoin ℚ ({y}:Set K)
    have h : a^n ∈ S := by
      have h' := add_mem (show y ∈ S from subset_adjoin (Set.mem_singleton _)) (intCast_mem S c)
      simpa [y] using h'
    have h' := S.smul_mem (pow_mem h k) (1/2:ℚ)
    rw [← pow_mul,hk,show (6:ℕ)=5+1 by decide,pow_succ,a_relation,Algebra.smul_def] at h'
    norm_num at h'
    convert h' using 1
    ring
  let b := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ y) htop
  have hd : b.dim = 5 := b.finrank.symm.trans degree
  let f : ℚ[X] := (X+C (c:ℚ))^5-C (2^n)
  have hm : f.Monic := by unfold f; monicity!
  have he : aeval b.gen f = 0 := by
    change aeval (a^n - (c:K)) f = 0
    rw [show f=(X+C (c:ℚ))^5-C (2^n) by rfl,map_sub,map_pow,map_add,aeval_C,aeval_C,
      aeval_X,map_intCast,map_pow,map_ofNat,sub_add_cancel,← pow_mul,mul_comm,
      pow_mul,a_relation,sub_self]
  have hmin : f = minpoly ℚ b.gen := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ b.gen)) hm
      (minpoly.dvd ℚ b.gen he)
    rw [b.natDegree_minpoly,hd]
    unfold f
    compute_degree!
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
  rw [hd,← hmin,coeff_zero_eq_eval_zero] at hn
  simp only [f,eval_sub,eval_pow,eval_add,eval_X,eval_C,zero_add] at hn
  apply (IsFractionRing.injective ℤ ℚ)
  rw [← Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
  simp only [map_sub,map_pow,map_intCast,map_ofNat]
  change Algebra.norm ℚ b.gen = _
  rw [hn]
  norm_num

theorem norm_two : Algebra.norm ℤ A = 2 := by
  simpa using norm_simple 1 6 0 (by decide)
theorem norm_three : Algebra.norm ℤ (A^2-1) = 3 := by
  simpa using norm_simple 2 3 1 (by decide)
theorem norm_five : Algebra.norm ℤ (A^2+1) = 5 := by
  simpa using norm_simple 2 3 (-1) (by decide)
theorem norm_seven : Algebra.norm ℤ (A^3-1) = 7 := by
  simpa using norm_simple 3 2 1 (by decide)
theorem norm_thirteen : Algebra.norm ℤ (A^4-A^2+1) = 13 := by
  have h : Algebra.norm ℤ (A^6+1) = 65 := by simpa using norm_simple 6 1 (-1) (by decide)
  rw [show A^6+1=(A^4-A^2+1)*(A^2+1) by ring,map_mul,norm_five] at h
  omega

end FctCube15.Quintic
