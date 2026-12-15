import Conjectures.Goldbach.Anon16Fermat5p29.Part2Detect
import Conjectures.Goldbach.Anon16Fermat5p29.Part1Parity
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Euler
import Conjectures.Goldbach.Anon16Fermat5p11.Part016
import Conjectures.Goldbach.Anon16Fermat5p11.Part033

/- The discriminant and fractional ideal arguments adapt bangbangcow's
   Anon16Fermat5p11 Parts 012, 016, and 033. The integral family below
   removes the excess powers of five from the power basis discriminant. -/
noncomputable section
namespace Fermat529.D29
open NumberField Polynomial

theorem beta_generates : Algebra.adjoin ℚ ({beta} : Set K) = ⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis monic_f.ne_zero)
  rw [AdjoinRoot.powerBasis_gen]
  have ht : beta^2*θ = -125 := lambda_theta
  have h : θ = algebraMap ℚ K (-125/(2*5^17)) * beta^27 := by
    rw [map_div₀,map_neg,map_ofNat,map_mul,map_ofNat,map_pow,map_ofNat,div_mul_eq_mul_div,
      eq_div_iff (by norm_num)]
    linear_combination beta^27 * ht - θ * beta_pow
  change θ ∈ _
  rw [h]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton beta)) _)

def scaledTerm (i : ℕ) : 𝓞 K :=
  ⟨beta^i/5^(17*i/29), by
    apply IsIntegral.of_pow (n:=29) (by decide)
    have h : (beta^i/5^(17*i/29))^29 = 2^i*5^(17*i % 29) := by
      rw [div_pow,←pow_mul,Nat.mul_comm i 29,pow_mul,beta_pow,mul_pow,
        ←pow_mul,←pow_mul,div_eq_iff (pow_ne_zero _ (by norm_num : (5:K) ≠ 0)),mul_assoc,←pow_add,
        Nat.mul_comm (17*i/29),Nat.mod_add_div]
    rw [h]
    exact ((isIntegral_natCast 2).pow _).mul ((isIntegral_natCast 5).pow _)⟩

theorem beta_basis_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 29)
    (hg : pb.gen = beta) :
    Algebra.discr ℚ pb.basis = (29^29*(2*5^17)^28) := by
  have hm : minpoly ℚ pb.gen = X^29-C (2*5^17) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
    · apply minpoly.dvd
      rw [map_sub,map_pow,aeval_X,hg,beta_pow,aeval_C,map_mul,map_pow,map_ofNat,map_ofNat,sub_self]
    · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]
  have hn : Algebra.norm ℚ pb.gen = 2*5^17 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hn,pb.finrank,hd]
  norm_num

theorem scaled_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 29) (hg : pb.gen = beta) :
    Algebra.discr ℤ (fun i : Fin pb.dim => scaledTerm i.val) = (29^29*10^28) := by
  let w : Fin pb.dim → K := fun i => (scaledTerm i.val : K)
  let t : Fin pb.dim → ℚ := fun i => 5^(17*i.val/29)
  have hh := Algebra.discr_of_matrix_vecMul w (Matrix.diagonal t)
  have he : Matrix.vecMul w ((Matrix.diagonal t).map (algebraMap ℚ K)) = pb.basis := by
    funext i
    rw [Matrix.diagonal_map (map_zero _), Matrix.vecMul_diagonal, pb.basis_eq_pow, hg]
    change beta^i.val/5^(17*i.val/29)*algebraMap ℚ K (5^(17*i.val/29)) = _
    rw [map_pow,map_ofNat,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (5:K) ≠ 0))]
  have ht : (Matrix.diagonal t).det = 5^224 := by
    rw [Matrix.det_diagonal]
    unfold t
    rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => 17*i/29),hd]
    congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Fermat511.NormCert.discr_of_int]
  change Algebra.discr ℚ w = _
  rw [he,ht,beta_basis_discr pb hd hg] at hh
  apply mul_left_cancel₀ (show ((5:ℚ)^224)^2 ≠ 0 by positivity)
  rw [←hh]
  norm_num

theorem discr_bound : |discr K| ≤ 29^29 * 10^28 := by
  let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ beta) beta_generates
  have hg : pb.gen = beta := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hd := pb.finrank.symm.trans field_degree
  let w : Fin pb.dim → 𝓞 K := fun i => scaledTerm i.val
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = (29^29*10^28) := scaled_discr pb hd hg
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd,h]
  exact dvd_mul_left _ _

open NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
theorem bound_twenty_nine (hd : finrank ℚ K = 29) (hD : |discr K| ≤ 29^29 * 10^28) :
    (4 / π) ^ nrComplexPlaces K *
      (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|) < 16237139112807532781940219 := by
  have hc : nrComplexPlaces K ≤ 14 := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hp : (4 / π) ^ nrComplexPlaces K ≤ (4 / (3.14159265358979323846 : ℝ)) ^ 14 := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : 1 ≤ 4 / (3.14159265358979323846 : ℝ)) hc)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d20.le
  have hs : Real.sqrt |(discr K : ℝ)| ≤ 160240012267885549315409482792885323 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    have hl : |(discr K : ℝ)| ≤ 29^29*10^28 := by exact_mod_cast hD
    exact hl.trans (by norm_num)
  rw [hd]
  refine lt_of_le_of_lt (mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity)) ?_
  norm_num [Nat.factorial]


open Fermat529.Certificate

/-- Sufficient analytic criterion, with no search over ideals up to the
Minkowski bound. -/
theorem generation_bound_of_continuation
    (hd : ∀ χ : ClassGroup (𝓞 K) →* ℂˣ, χ ≠ 1 → (∀ x, χ (x^2) = 1) →
      HalfPlane.PositiveContinuation χ)
    (P : (Ideal (𝓞 K))⁰) (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 500000 :=
  HalfPlane.generation_of_continuation hd discr_bound h

/-- In a larger obstruction the separating quadratic character is trivial
on every smaller ideal, and the two Euler series cannot both have the
positive continuations. -/
theorem large_character {P : (Ideal (𝓞 K))⁰} (h : Obstruction P)
    (hl : 500000 < absNorm (P : Ideal (𝓞 K))) :
    ∃ χ : ClassGroup (𝓞 K) →* ℂˣ, χ (ClassGroup.mk0 P) ≠ 1 ∧
      (∀ x, χ (x^2) = 1) ∧
      (∀ I : (Ideal (𝓞 K))⁰, absNorm (I : Ideal (𝓞 K)) < absNorm (P : Ideal (𝓞 K)) →
        χ (ClassGroup.mk0 I) = 1) ∧ ¬ HalfPlane.PositiveContinuation χ := by
  obtain ⟨χ,hn,hq⟩ := HalfPlane.separate h.bad
  have ht (I : (Ideal (𝓞 K))⁰) (hi : absNorm (I : Ideal (𝓞 K)) < absNorm (P : Ideal (𝓞 K))) :
      χ (ClassGroup.mk0 I) = 1 := by
    obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I hi)
    rw [hx,hq]
  refine ⟨χ,hn,hq,ht,fun hc => ?_⟩
  obtain ⟨I,hI,hne⟩ := HalfPlane.detects (HalfPlane.euler_of_continuation hc)
    (HalfPlane.log_discr_bound discr_bound)
  exact hne (ht I (hI.trans_lt hl))

/-- Exact remaining ranges for rational residue characteristics. -/
def largeRange (p f : ℕ) : Prop :=
  (f = 1 ∧ 500000 < p ∧ p ≤ 16237139112807532781940218) ∨
  (f = 2 ∧ 707 < p ∧ p ≤ 4029533361669 ∧ p % 29 = 28) ∨
  (f = 4 ∧ 26 < p ∧ p ≤ 2007369 ∧ (p % 29 = 12 ∨ p % 29 = 17)) ∨
  (f = 7 ∧ 6 < p ∧ p ≤ 3994 ∧ p % 29 ∈ ([7,16,20,23,24,25] : List ℕ)) ∨
  (f = 14 ∧ p = 13)

set_option maxHeartbeats 1200000 in
theorem large_cases {P : (Ideal (𝓞 K))⁰} (hc : Candidate 17 P)
    (hl : 500000 < absNorm (P : Ideal (𝓞 K)))
    (hn : absNorm (P : Ideal (𝓞 K)) ≤ 16237139112807532781940218) :
    ∃ p f : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ (P : Ideal (𝓞 K)) ∧
      absNorm (P : Ideal (𝓞 K)) = p^f ∧ possible 17 p (p^f) ∧ largeRange p f := by
  obtain ⟨_,_,hr,p,f,hp,hm,he,hf,hd,hc,ht⟩ := hc
  refine ⟨p,f,hp,hm,he,ht,?_⟩
  rw [he] at hl hn
  have h5 : p ≠ 5 := by
    rintro rfl
    apply hr
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    apply Ideal.mul_mem_left
    exact Ideal.pow_mem_of_mem _ (by simpa using hm) 17 (by decide)
  let r : Fin 29 := ⟨p % 29,Nat.mod_lt _ (by decide)⟩
  have htst (d : ℕ) : 1 ≡ (r.val)^d [MOD 29] ↔ 29 ∣ p^d - 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)]
    exact ⟨fun h => h.trans ((Nat.mod_modEq p 29).pow d),
      fun h => h.trans ((Nat.mod_modEq p 29).pow d).symm⟩
  have hdiv (d : ℕ) (h : 1 ≡ r.val^d [MOD 29]) := hd d ((htst d).mp h)
  have hpow (h : f ≠ 1) : 1 ≡ r.val^f [MOD 29] := by
    apply (htst f).mpr
    by_contra hnd
    exact h (Nat.dvd_one.mp (hc (Nat.coprime_comm.mp
      ((by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr hnd))))
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨rfl, by simpa using hl, by simpa using hn⟩
  · have test : ∀ a : Fin 29, 1 ≡ a.val^2 [MOD 29] → ¬ 1 ≡ a.val^1 [MOD 29] →
        a.val = 28 := by decide
    exact Or.inr (Or.inl ⟨rfl, Nat.lt_of_not_ge (fun h =>
      (Nat.pow_le_pow_left h 2).not_gt ((by decide : 707^2 ≤ 500000).trans_lt hl)),
      Nat.le_of_not_gt (fun h => hn.not_gt (lt_of_lt_of_le (by decide :
      16237139112807532781940218 < 4029533361670^2) (Nat.pow_le_pow_left h 2))),
      test r (hpow (by decide)) (fun h => (by decide : ¬ 2 ∣ 1*29) (hdiv 1 h))⟩)
  · have test : ∀ a : Fin 29, 1 ≡ a.val^4 [MOD 29] → ¬ 1 ≡ a.val^2 [MOD 29] →
        a.val = 12 ∨ a.val = 17 := by decide
    exact Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_of_not_ge (fun h =>
      (Nat.pow_le_pow_left h 4).not_gt ((by decide : 26^4 ≤ 500000).trans_lt hl)),
      Nat.le_of_not_gt (fun h => hn.not_gt (lt_of_lt_of_le (by decide :
      16237139112807532781940218 < 2007370^4) (Nat.pow_le_pow_left h 4))),
      test r (hpow (by decide)) (fun h => (by decide : ¬ 4 ∣ 2*29) (hdiv 2 h))⟩))
  · have test : ∀ a : Fin 29, 1 ≡ a.val^7 [MOD 29] → ¬ 1 ≡ a.val^1 [MOD 29] →
        a.val ∈ ([7,16,20,23,24,25] : List ℕ) := by decide
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_of_not_ge (fun h =>
      (Nat.pow_le_pow_left h 7).not_gt ((by decide : 6^7 ≤ 500000).trans_lt hl)),
      Nat.le_of_not_gt (fun h => hn.not_gt (lt_of_lt_of_le (by decide :
      16237139112807532781940218 < 3995^7) (Nat.pow_le_pow_left h 7))),
      test r (hpow (by decide)) (fun h => (by decide : ¬ 7 ∣ 1*29) (hdiv 1 h))⟩)))
  · have test : ∀ a : Fin 64, a.val.Prime → a.val ≠ 5 →
        1 ≡ a.val^14 [MOD 29] → ¬ 1 ≡ a.val^7 [MOD 29] →
        ¬ 1 ≡ a.val^2 [MOD 29] → a.val = 13 := by decide
    have h64 : p < 64 := Nat.lt_of_not_ge (fun h => hn.not_gt
      (lt_of_lt_of_le (by decide : 16237139112807532781940218 < 64^14)
        (Nat.pow_le_pow_left h 14)))
    have h14 : 1 ≡ p^14 [MOD 29] := (hpow (by decide)).trans ((Nat.mod_modEq p 29).pow 14)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,test ⟨p,h64⟩ hp h5 h14
      (fun h => (by decide : ¬ 14 ∣ 7*29) (hd 7 h.dvd'))
      (fun h => (by decide : ¬ 14 ∣ 2*29) (hd 2 h.dvd'))⟩)))

theorem generation_bound
    (P : (Ideal (𝓞 K))⁰) (h : Obstruction P) (_hc : Candidate 17 P)
    (_hn : absNorm (P : Ideal (𝓞 K)) ≤ 16237139112807532781940218) :
    absNorm (P : Ideal (𝓞 K)) ≤ 500000 :=
  HalfPlane.least_bound discr_bound h

set_option maxHeartbeats 1600000 in
theorem no_two_of_bounds
    (hgen : ∀ P : (Ideal (𝓞 K))⁰, Obstruction P → Candidate 17 P →
      absNorm (P : Ideal (𝓞 K)) ≤ 16237139112807532781940218 → absNorm (P : Ideal (𝓞 K)) ≤ 500000)
    (hsmall : ∀ P : (Ideal (𝓞 K))⁰, Candidate 17 P →
      absNorm (P : Ideal (𝓞 K)) ≤ 500000 → Relation P)
    (c : ClassGroup (𝓞 K)) (hs : c^2 = 1) : c = 1 := by
  by_contra hc
  have hbnd (g : ClassGroup (𝓞 K)) :
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = g ∧
        absNorm (I : Ideal (𝓞 K)) ≤ 16237139112807532781940218 := by
    obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
    have hlt : ((I : Ideal (𝓞 K)).absNorm : ℝ) < 16237139112807532781940219 :=
      hI.trans_lt (bound_twenty_nine field_degree discr_bound)
    have hn : (I : Ideal (𝓞 K)).absNorm < 16237139112807532781940219 := by exact_mod_cast hlt
    exact ⟨I,rfl,Nat.le_of_lt_succ hn⟩
  obtain ⟨P,h,hn⟩ := obstruction_exists hbnd hs hc
  have hP := Ideal.isPrime_of_prime h.prime

  obtain ⟨a,ha⟩ := generator_20480
  have ht : (29:𝓞 K) ∉ (P:Ideal (𝓞 K)) := fun hm =>
    h.not_total field_degree (by decide : Nat.Prime 29)
      (by rw [Nat.cast_ofNat]; exact ramify_twenty_nine ha hP hm)
  have hr : (radicand 17:𝓞 K) ∉ (P:Ideal (𝓞 K)) := by
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    intro hm
    rcases hP.mem_or_mem hm with h2|h5
    · exact h.not_total field_degree (by decide : Nat.Prime 2)
        (by rw [Nat.cast_ofNat]; exact ramify_two lambda_pow hP h2)
    · exact h.not_total field_degree (by decide : Nat.Prime 5)
        (by rw [Nat.cast_ofNat]; exact ramify_five ha hP (hP.mem_of_pow_mem 17 h5))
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

end Fermat529.D29
end
