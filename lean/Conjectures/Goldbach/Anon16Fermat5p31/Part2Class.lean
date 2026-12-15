import Conjectures.Goldbach.Anon16Fermat5p31.Part2Detect
import Conjectures.Goldbach.Anon16Fermat5p31.Part1Parity
import Conjectures.Goldbach.Anon16Fermat5p11.Part016
import Conjectures.Goldbach.Anon16Fermat5p11.Part033

/- The discriminant and fractional ideal arguments adapt bangbangcow's
   Anon16Fermat5p11 Parts 012, 016, and 033. The integral family below
   removes the excess powers of five from the power basis discriminant. -/
noncomputable section
namespace Fermat531.D31
open NumberField Polynomial

theorem beta_generates : Algebra.adjoin ℚ ({beta} : Set K) = ⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis monic_f.ne_zero)
  rw [AdjoinRoot.powerBasis_gen]
  have ht : beta^2*θ = -125 := lambda_theta
  have h : θ = algebraMap ℚ K (-125/(2*5^18)) * beta^29 := by
    rw [map_div₀,map_neg,map_ofNat,map_mul,map_ofNat,map_pow,map_ofNat,div_mul_eq_mul_div,
      eq_div_iff (by norm_num)]
    linear_combination beta^29 * ht - θ * beta_pow
  change θ ∈ _
  rw [h]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton beta)) _)

def scaledTerm (i : ℕ) : 𝓞 K :=
  ⟨beta^i/5^(18*i/31), by
    apply IsIntegral.of_pow (n:=31) (by decide)
    have h : (beta^i/5^(18*i/31))^31 = 2^i*5^(18*i % 31) := by
      rw [div_pow,←pow_mul,Nat.mul_comm i 31,pow_mul,beta_pow,mul_pow,
        ←pow_mul,←pow_mul,div_eq_iff (pow_ne_zero _ (by norm_num : (5:K) ≠ 0)),mul_assoc,←pow_add,
        Nat.mul_comm (18*i/31),Nat.mod_add_div]
    rw [h]
    exact ((isIntegral_natCast 2).pow _).mul ((isIntegral_natCast 5).pow _)⟩

theorem beta_basis_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 31)
    (hg : pb.gen = beta) :
    Algebra.discr ℚ pb.basis = -(31^31*(2*5^18)^30) := by
  have hm : minpoly ℚ pb.gen = X^31-C (2*5^18) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
    · apply minpoly.dvd
      rw [map_sub,map_pow,aeval_X,hg,beta_pow,aeval_C,map_mul,map_pow,map_ofNat,map_ofNat,sub_self]
    · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]
  have hn : Algebra.norm ℚ pb.gen = 2*5^18 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hn,pb.finrank,hd]
  norm_num

theorem scaled_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 31) (hg : pb.gen = beta) :
    Algebra.discr ℤ (fun i : Fin pb.dim => scaledTerm i.val) = -(31^31*10^30) := by
  let w : Fin pb.dim → K := fun i => (scaledTerm i.val : K)
  let t : Fin pb.dim → ℚ := fun i => 5^(18*i.val/31)
  have hh := Algebra.discr_of_matrix_vecMul w (Matrix.diagonal t)
  have he : Matrix.vecMul w ((Matrix.diagonal t).map (algebraMap ℚ K)) = pb.basis := by
    funext i
    rw [Matrix.diagonal_map (map_zero _), Matrix.vecMul_diagonal, pb.basis_eq_pow, hg]
    change beta^i.val/5^(18*i.val/31)*algebraMap ℚ K (5^(18*i.val/31)) = _
    rw [map_pow,map_ofNat,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (5:K) ≠ 0))]
  have ht : (Matrix.diagonal t).det = 5^255 := by
    rw [Matrix.det_diagonal]
    unfold t
    rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => 18*i/31),hd]
    congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Fermat511.NormCert.discr_of_int]
  change Algebra.discr ℚ w = _
  rw [he,ht,beta_basis_discr pb hd hg] at hh
  apply mul_left_cancel₀ (show ((5:ℚ)^255)^2 ≠ 0 by positivity)
  rw [←hh]
  norm_num

theorem discr_bound : |discr K| ≤ 31^31 * 10^30 := by
  let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ beta) beta_generates
  have hg : pb.gen = beta := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hd := pb.finrank.symm.trans field_degree
  let w : Fin pb.dim → 𝓞 K := fun i => scaledTerm i.val
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = -(31^31*10^30) := scaled_discr pb hd hg
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd,← dvd_neg, h]
  exact dvd_mul_left _ _

open NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
theorem bound_thirty_one (hd : finrank ℚ K = 31) (hD : |discr K| ≤ 31^31 * 10^30) :
    (4 / π) ^ nrComplexPlaces K *
      (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|) < 2358127559010139213723664844 := by
  have hc : nrComplexPlaces K ≤ 15 := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hp : (4 / π) ^ nrComplexPlaces K ≤ (4 / (3.14159265358979323846 : ℝ)) ^ 15 := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : 1 ≤ 4 / (3.14159265358979323846 : ℝ)) hc)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d20.le
  have hs : Real.sqrt |(discr K : ℝ)| ≤ 130649049482662658821371906076956041579 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    have hl : |(discr K : ℝ)| ≤ 31^31*10^30 := by exact_mod_cast hD
    exact hl.trans (by norm_num)
  rw [hd]
  refine lt_of_le_of_lt (mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity)) ?_
  norm_num [Nat.factorial]


open Fermat531.Certificate

theorem generation_bound
    (P : (Ideal (𝓞 K))⁰) (h : Obstruction P) (_hc : Candidate 18 P)
    (_hn : absNorm (P : Ideal (𝓞 K)) ≤ 2358127559010139213723664843) :
    absNorm (P : Ideal (𝓞 K)) ≤ 500000 :=
  HalfPlane.least_bound discr_bound h

set_option maxHeartbeats 1600000 in
theorem no_two_of_bounds
    (hgen : ∀ P : (Ideal (𝓞 K))⁰, Obstruction P → Candidate 18 P →
      absNorm (P : Ideal (𝓞 K)) ≤ 2358127559010139213723664843 → absNorm (P : Ideal (𝓞 K)) ≤ 500000)
    (hsmall : ∀ P : (Ideal (𝓞 K))⁰, Candidate 18 P →
      absNorm (P : Ideal (𝓞 K)) ≤ 500000 → Relation P)
    (c : ClassGroup (𝓞 K)) (hs : c^2 = 1) : c = 1 := by
  by_contra hc
  have hbnd (g : ClassGroup (𝓞 K)) :
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = g ∧
        absNorm (I : Ideal (𝓞 K)) ≤ 2358127559010139213723664843 := by
    obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
    have hlt : ((I : Ideal (𝓞 K)).absNorm : ℝ) < 2358127559010139213723664844 :=
      hI.trans_lt (bound_thirty_one field_degree discr_bound)
    have hn : (I : Ideal (𝓞 K)).absNorm < 2358127559010139213723664844 := by exact_mod_cast hlt
    exact ⟨I,rfl,Nat.le_of_lt_succ hn⟩
  obtain ⟨P,h,hn⟩ := obstruction_exists hbnd hs hc
  have hP := Ideal.isPrime_of_prime h.prime

  obtain ⟨a,ha⟩ := generator_2621440
  have ht : (31:𝓞 K) ∉ (P:Ideal (𝓞 K)) := fun hm =>
    h.not_total field_degree (by decide : Nat.Prime 31)
      (by rw [Nat.cast_ofNat]; exact ramify_thirty_one ha hP hm)
  have hr : (radicand 18:𝓞 K) ∉ (P:Ideal (𝓞 K)) := by
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    intro hm
    rcases hP.mem_or_mem hm with h2|h5
    · exact h.not_total field_degree (by decide : Nat.Prime 2)
        (by rw [Nat.cast_ofNat]; exact ramify_two lambda_pow hP h2)
    · exact h.not_total field_degree (by decide : Nat.Prime 5)
        (by rw [Nat.cast_ofNat]; exact ramify_five ha hP (hP.mem_of_pow_mem 18 h5))
  have hcand := h.candidate field_degree (b:=lambda) (by simpa only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using lambda_pow) ht hr
  exact h.excludes (hsmall P hcand (hgen P h hcand hn))

open IsDedekindDomain FractionalIdeal

def NoTwo : Prop := ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1

theorem unit_square (hodd : NoTwo)
    {z : K} (hz : z ≠ 0) (he : ∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K), z=(u.val:K)*x^2 := by
  obtain ⟨J,hJ⟩ := F511Field.ideal_square
    (R:=𝓞 K) (K:=K) (spanSingleton_ne_zero_iff.mpr hz) (by
      intro v
      obtain ⟨a,ha⟩ := he v
      have ha0 : a ≠ 0 := by
        intro h
        rw [h,mul_zero] at ha
        exact ((v.valuation K).ne_zero_iff.mpr hz) ha
      induction a using WithZero.expRecOn with
      | zero => contradiction
      | exp a =>
        rw [F511Field.principal_value v hz, ← WithZero.exp_add, WithZero.exp_inj] at ha
        exact ⟨-a, by omega⟩)
  have hp : (J : Submodule (𝓞 K) K).IsPrincipal := by
    obtain (rfl | ⟨u, rfl⟩) := GroupWithZero.eq_zero_or_unit J
    · exact False.elim ((spanSingleton_ne_zero_iff.mpr hz : spanSingleton (𝓞 K)⁰ z ≠ 0)
        (hJ.symm.trans (zero_pow (by decide))))
    rw [← ClassGroup.mk_eq_one_iff]
    apply hodd
    rw [← map_pow, ClassGroup.mk_eq_one_iff]
    change (((u : FractionalIdeal (𝓞 K)⁰ K)^2 : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K).IsPrincipal
    rw [hJ]
    exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := (FractionalIdeal.isPrincipal_iff J).mp hp
  rw [hy,←map_pow,spanSingleton_eq_spanSingleton] at hJ
  obtain ⟨u,hu⟩ := hJ
  exact ⟨u,y,by rw [←hu, Units.smul_def, Algebra.smul_def]⟩

end Fermat531.D31
end
