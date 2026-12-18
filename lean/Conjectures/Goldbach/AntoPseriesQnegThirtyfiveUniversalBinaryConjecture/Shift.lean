import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Disk
import Conjectures.Goldbach.Ogp12SmallPrimes.RayErh

/-! A complete set of small translates annihilates a nontrivial finite character. -/
open NumberField Finset CMGold MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

theorem short_rep (I : Idl) (hi : I ≠ 0) (x : O) :
    ∃ n k : ℕ, n ≤ I.absNorm ∧ k ≤ I.absNorm ∧ x - iso (n • (1:R) + k • w) ∈ I := by
  let m := I.absNorm
  have hm : (0:ℤ) < m := by exact_mod_cast norm_pos hi
  let y := iso.symm x
  let a := y.re
  let b := y.im
  let z : R := ⟨a/(m:ℤ), b/(m:ℤ)⟩
  refine ⟨(a % m).toNat,(b % m).toNat,?_,?_,?_⟩
  · change _ ≤ m
    have := Int.emod_lt_of_pos a hm
    omega
  · change _ ≤ m
    have := Int.emod_lt_of_pos b hm
    omega
  have he : (a % m).toNat • (1:R) + (b % m).toNat • w + (m:R)*z = y := by
    ext <;> simp [nsmul_eq_mul, w,z,
      Int.toNat_of_nonneg (Int.emod_nonneg a hm.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg b hm.ne'), Int.emod_add_mul_ediv,a,b]
  have hx : iso y = x := iso.apply_symm_apply _
  rw [← he, map_add, map_mul, map_natCast] at hx
  rw [← hx,add_sub_cancel_left]
  exact I.mul_mem_right _ (Ideal.absNorm_mem I)

theorem side_card (M : ℕ) (hm : 1 ≤ M) : ((side M).card:ℝ) ≤ 9*Real.sqrt M := by
  have hs : ((M.sqrt:ℕ):ℝ) ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le M
  have h1 : (1:ℝ) ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (by simpa using (show (1:ℝ) ≤ M by exact_mod_cast hm))
  have he : (side M).card = 4*M.sqrt+5 := by rw [side,Int.card_Icc];omega
  rw [he]
  push_cast
  linarith

theorem shift_diff (M m : ℕ) (f : R → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (n k : ℕ) (hn : n ≤ m) (hk : k ≤ m) :
    ‖(∑ x ∈ disk M, f x) - ∑ x ∈ disk M, f (x-(n • (1:R)+k • w))‖ ≤
      4*(m:ℝ)*(side M).card := by
  let z := -(n • (1:R)+k • w)
  have h := (norm_sub_le_norm_sub_add_norm_sub (travel M f (z+n • (1:R)+k • w))
    (travel M f (z+n • (1:R))) (travel M f z)).trans
    (add_le_add (walk M w (.inr rfl) f hf _ k) (walk M 1 (.inl rfl) f hf z n))
  rw [show z+n • (1:R)+k • w = 0 by unfold z;abel] at h
  have h' : (k:ℝ) * (2*(side M).card) + n * (2*(side M).card) ≤ 4*(m:ℝ)*(side M).card := by
    rw [← add_mul]
    have he : (k:ℝ)+n ≤ 2*m := by exact_mod_cast (show k+n ≤ 2*m by omega)
    exact (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2*(side M).card)).trans_eq
      (by ring)
  simpa only [travel,add_zero,z,sub_eq_add_neg] using h.trans h'

variable {d J : Idl} {χ : MulChar (O ⧸ d) ℂ}

theorem sharp_lattice (hd : d ≠ 0) (hj : J ≠ 0) (hc : IsCoprime J d)
    (hχ : χ ≠ 1) (M : ℕ) (hm : 1 ≤ M) :
    ‖∑ x ∈ disk M, latticeWeight χ J (iso x)‖ ≤
      36 * ((J.absNorm:ℝ) * d.absNorm)^1 * (M:ℝ)^(1 - 1/2 : ℝ) := by
  let := red_finite hd
  let := Fintype.ofFinite (O ⧸ d)
  obtain ⟨v,hv,hr⟩ := lift_in_ideal hc
  choose n k hn hk hs using fun a => short_rep (J*d) (mul_ne_zero hj hd) (v a)
  let u (a : O ⧸ d) := n a • (1:R) + k a • w
  have hu (a) : iso (u a) ∈ J := by
    have ht : v a - iso (u a) ∈ J := Ideal.mul_le_left (hs a)
    simpa using J.sub_mem (hv a) ht
  have hr' (a) : Ideal.Quotient.mk d (iso (u a)) = a :=
    ((Ideal.Quotient.eq.mpr (Ideal.mul_le_right (hs a))).symm).trans (hr a)
  let f (x : R) := latticeWeight χ J (iso x)
  let T := ∑ x ∈ disk M, f x
  have he : ∑ a, (T - ∑ x ∈ disk M, f (x-u a)) = Fintype.card (O ⧸ d) • T := by
    rw [sum_sub_distrib,sum_const,card_univ,sum_comm]
    have hz (x : R) : ∑ a, f (x-u a) = 0 := by
      simpa only [f,map_sub] using sum_shifts hχ _ hu hr' (iso x)
    simp_rw [hz,sum_const_zero,sub_zero]
  have hf (x : R) : ‖f x‖ ≤ 1 := latticeWeight_bound _ hd _ _
  have ha : ‖∑ a, (T - ∑ x ∈ disk M, f (x-u a))‖ ≤
      ∑ _a : O ⧸ d, 4*((J*d).absNorm:ℝ)*(side M).card :=
    (norm_sum_le ..).trans (sum_le_sum (fun a _ => shift_diff M _ f hf _ _ (hn a) (hk a)))
  rw [he,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at ha
  have hp : (0:ℝ) < Fintype.card (O ⧸ d) := by exact_mod_cast Fintype.card_pos
  apply (le_of_mul_le_mul_left ha hp).trans
  rw [map_mul,Nat.cast_mul,pow_one,show (1-1/2:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_left (side_card M hm)
    (by positivity : (0:ℝ) ≤ 4*(J.absNorm*d.absNorm:ℝ))).trans_eq (by ring)

end Disc35
end
