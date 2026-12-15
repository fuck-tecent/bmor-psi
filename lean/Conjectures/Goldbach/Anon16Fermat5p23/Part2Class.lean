import Conjectures.Goldbach.Anon16Fermat5p23.Part2Reduction
import Conjectures.Goldbach.Anon16Fermat5p23.Part2Rows
import Conjectures.Goldbach.Anon16Fermat5p23.Part1Parity
import Conjectures.Goldbach.Anon16Fermat5p11.Part016
import Conjectures.Goldbach.Anon16Fermat5p11.Part033

/- The discriminant and fractional ideal arguments adapt bangbangcow's
   Anon16Fermat5p11 Parts 012, 016, and 033. The integral family below
   removes the excess powers of five from the power basis discriminant. -/
noncomputable section
namespace Fermat523.D23
open NumberField Polynomial

theorem beta_generates : Algebra.adjoin ℚ ({beta} : Set K) = ⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis monic_f.ne_zero)
  rw [AdjoinRoot.powerBasis_gen]
  have ht : beta^2*θ = -125 := lambda_theta
  have h : θ = algebraMap ℚ K (-125/(2*5^14)) * beta^21 := by
    rw [map_div₀,map_neg,map_ofNat,map_mul,map_ofNat,map_pow,map_ofNat,div_mul_eq_mul_div,
      eq_div_iff (by norm_num)]
    linear_combination beta^21 * ht - θ * beta_pow
  change θ ∈ _
  rw [h]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton beta)) _)

def scaledTerm (i : ℕ) : 𝓞 K :=
  ⟨beta^i/5^(14*i/23), by
    apply IsIntegral.of_pow (n:=23) (by decide)
    have h : (beta^i/5^(14*i/23))^23 = 2^i*5^(14*i % 23) := by
      rw [div_pow,←pow_mul,Nat.mul_comm i 23,pow_mul,beta_pow,mul_pow,
        ←pow_mul,←pow_mul,div_eq_iff (pow_ne_zero _ (by norm_num : (5:K) ≠ 0)),mul_assoc,←pow_add,
        Nat.mul_comm (14*i/23),Nat.mod_add_div]
    rw [h]
    exact ((isIntegral_natCast 2).pow _).mul ((isIntegral_natCast 5).pow _)⟩

theorem beta_basis_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 23)
    (hg : pb.gen = beta) :
    Algebra.discr ℚ pb.basis = -(23^23*(2*5^14)^22) := by
  have hm : minpoly ℚ pb.gen = X^23-C (2*5^14) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
    · apply minpoly.dvd
      rw [map_sub,map_pow,aeval_X,hg,beta_pow,aeval_C,map_mul,map_pow,map_ofNat,map_ofNat,sub_self]
    · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]
  have hn : Algebra.norm ℚ pb.gen = 2*5^14 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hn,pb.finrank,hd]
  norm_num

theorem scaled_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 23) (hg : pb.gen = beta) :
    Algebra.discr ℤ (fun i : Fin pb.dim => scaledTerm i.val) = -(23^23*10^22) := by
  let w : Fin pb.dim → K := fun i => (scaledTerm i.val : K)
  let t : Fin pb.dim → ℚ := fun i => 5^(14*i.val/23)
  have hh := Algebra.discr_of_matrix_vecMul w (Matrix.diagonal t)
  have he : Matrix.vecMul w ((Matrix.diagonal t).map (algebraMap ℚ K)) = pb.basis := by
    funext i
    rw [Matrix.diagonal_map (map_zero _), Matrix.vecMul_diagonal, pb.basis_eq_pow, hg]
    change beta^i.val/5^(14*i.val/23)*algebraMap ℚ K (5^(14*i.val/23)) = _
    rw [map_pow,map_ofNat,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (5:K) ≠ 0))]
  have ht : (Matrix.diagonal t).det = 5^143 := by
    rw [Matrix.det_diagonal]
    unfold t
    rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => 14*i/23),hd]
    congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Fermat511.NormCert.discr_of_int]
  change Algebra.discr ℚ w = _
  rw [he,ht,beta_basis_discr pb hd hg] at hh
  apply mul_left_cancel₀ (show ((5:ℚ)^143)^2 ≠ 0 by positivity)
  rw [←hh]
  norm_num

theorem discr_bound : |discr K| ≤ 23^23 * 10^22 := by
  let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ beta) beta_generates
  have hg : pb.gen = beta := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hd := pb.finrank.symm.trans field_degree
  let w : Fin pb.dim → 𝓞 K := fun i => scaledTerm i.val
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = -(23^23*10^22) := scaled_discr pb hd hg
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd,←dvd_neg,h]
  exact dvd_mul_left _ _

open NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
theorem bound_twenty_three (hd : finrank ℚ K = 23) (hD : |discr K| ≤ 23^23 * 10^22) :
    (4 / π) ^ nrComplexPlaces K *
      (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|) < 8065580297779646754 := by
  have hc : nrComplexPlaces K ≤ 11 := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hp : (4 / π) ^ nrComplexPlaces K ≤ (4 / (3.14159265358979323846 : ℝ)) ^ 11 := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : 1 ≤ 4 / (3.14159265358979323846 : ℝ)) hc)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d20.le
  have hs : Real.sqrt |(discr K : ℝ)| ≤ 456951507272357205804523019 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    have hl : |(discr K : ℝ)| ≤ 23^23*10^22 := by exact_mod_cast hD
    exact hl.trans (by norm_num)
  rw [hd]
  refine lt_of_le_of_lt (mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity)) ?_
  norm_num [Nat.factorial]

open Certificate in
theorem no_two_of_remaining (hrem : Remaining K 14 8065580297779646753)
    (c : ClassGroup (𝓞 K)) (hs : c^2 = 1) : c = 1 := by
  by_contra hc
  have hbnd (g : ClassGroup (𝓞 K)) :
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = g ∧
        absNorm (I : Ideal (𝓞 K)) ≤ 8065580297779646753 := by
    obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
    have hlt : ((I : Ideal (𝓞 K)).absNorm : ℝ) < 8065580297779646754 :=
      hI.trans_lt (bound_twenty_three field_degree discr_bound)
    have hn : (I : Ideal (𝓞 K)).absNorm < 8065580297779646754 := by exact_mod_cast hlt
    exact ⟨I,rfl,Nat.le_of_lt_succ hn⟩
  obtain ⟨P,h,hn⟩ := obstruction_exists hbnd hs hc
  have hP := Ideal.isPrime_of_prime h.prime
  obtain ⟨a,ha⟩ := generator_160
  have h2 : (2 : 𝓞 K) ∉ (P : Ideal (𝓞 K)) := fun hm =>
    h.not_total field_degree (by decide : Nat.Prime 2)
      (by rw [Nat.cast_ofNat]; exact ramify_two lambda_pow hP hm)
  have h5 : (5 : 𝓞 K) ∉ (P : Ideal (𝓞 K)) := fun hm =>
    h.not_total field_degree (by decide : Nat.Prime 5)
      (by rw [Nat.cast_ofNat]; exact ramify_five ha hP hm)
  have h23 : (23 : 𝓞 K) ∉ (P : Ideal (𝓞 K)) := fun hm =>
    h.not_total field_degree (by decide : Nat.Prime 23)
      (by rw [Nat.cast_ofNat]; exact ramify_twenty_three ha hP hm)
  have hx : lambda^23 = (radicand 14 : 𝓞 K) := by
    rw [lambda_pow,radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat]
  refine h.exclude field_degree hx h23 ?_ ?_ (by decide) hn le_rfl hrem
  · rw [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat]
    intro he
    exact h5 (hP.mem_of_pow_mem 14 ((hP.mem_or_mem he).resolve_left h2))
  · intro p hp hle hp2 hp23 hm
    have hp5 : p ≠ 5 := by rintro rfl; exact h5 (by simpa using hm)
    have ht : ∀ q : Fin 138, q.val.Prime → q.val ≠ 2 → q.val ≠ 23 → q.val ≠ 5 →
        q.val ∈ Certificate.primes ∨ q.val = 47 := by decide +kernel
    exact (ht ⟨p,by omega⟩ hp hp2 hp23 hp5).imp_left (all_checked p)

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

end Fermat523.D23
end
