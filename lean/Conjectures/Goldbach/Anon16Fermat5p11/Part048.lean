import Conjectures.Goldbach.Anon16Fermat5p11.Part037
import Conjectures.Goldbach.Anon16Fermat5p11.Part013

namespace F511Half
open Polynomial

private def fh {R : Type*} [CommRing R] (a d : R) :=
  a^5 + d*(3025*a^4+175*121^2*a^3*d+500*121^3*a^2*d^2+
    625*121^4*a*d^3+3125*11^9*d^4)

private theorem clear_point {x y : ℚ} (hy : y^2 = f.eval x) :
    ∃ z : ℤ, z^2 = (x.den:ℤ) * fh x.num (x.den:ℤ) := by
  let N : ℤ := (x.den:ℤ) * fh x.num (x.den:ℤ)
  let Y : ℚ := (x.den:ℚ)^3*y
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have h : Y^2 = (N:ℚ) := by
    unfold Y
    rw [mul_pow,hy, show f.eval x = f.eval ((x.num:ℚ)/x.den) by rw [x.num_div_den]]
    simp only [N,fh, f, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    field_simp
    ring
  have he := congrArg Rat.den h
  rw [Rat.den_pow, Rat.den_intCast] at he
  have hi := (Rat.den_eq_one_iff Y).mp (by nlinarith)
  rw [← hi, ← Int.cast_pow] at h
  exact ⟨_,Int.cast_injective (α:=ℚ) h⟩

private theorem den_square {x : ℚ} {z : ℤ}
    (hz : z^2 = (x.den:ℤ) * fh x.num (x.den:ℤ)) : ∃ t : ℕ, x.den = t^2 := by
  have hx : IsCoprime (x.den:ℤ) x.num :=
    Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact x.reduced.symm)
  have hf : IsCoprime (x.den:ℤ) (fh x.num (x.den:ℤ)) :=
    hx.pow_right.add_mul_left_right _
  have hp : Nat.Coprime x.den (fh x.num (x.den:ℤ)).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hf
  have hg : IsUnit (gcd x.den (fh x.num (x.den:ℤ)).natAbs) := by
    change IsUnit (Nat.gcd x.den (fh x.num (x.den:ℤ)).natAbs)
    rw [hp.gcd_eq_one]
    exact isUnit_one
  have he : x.den * (fh x.num (x.den:ℤ)).natAbs = z.natAbs^2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hz.symm
  exact exists_eq_pow_of_mul_eq_pow hg he

private theorem integral_start {a d z : ℤ} (ho : Odd d) (hz : z^2 = d*fh a d) :
    (4:ℤ) ∣ a-2*d ∨ (4:ℤ) ∣ a-d := by
  have he : (z:ZMod 8)^2 = (d:ZMod 8)*fh (a:ZMod 8) (d:ZMod 8) := by
    simpa only [fh, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod 8)) hz
  have hd : (d:ZMod 8)^2 = 1 := by
    obtain ⟨s,rfl⟩ := ho
    have t : ∀ x : ZMod 8, (2*x+1)^2 = 1 := by decide +kernel
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using t s
  have hm : ∀ i j : ZMod 8, j^2=1 → j*fh i j = F511Weighted.quintic (i*j) := by decide +kernel
  rw [hm _ _ hd] at he
  rcases F511Weighted.square8 _ _ he.symm with h|h
  · have h' : (a:ZMod 8) = 2*d := by linear_combination d*h - a*hd
    have h8 : (8:ℤ) ∣ a-2*d := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub (2*d) a 8).mp
      simpa only [Int.cast_mul,Int.cast_ofNat] using h'.symm
    exact Or.inl (dvd_trans (by decide : (4:ℤ) ∣ 8) h8)
  · have h' : (a:ZMod 8) = 5*d := by linear_combination d*h - a*hd
    have h8 : (8:ℤ) ∣ a-5*d := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub (5*d) a 8).mp
      simpa only [Int.cast_mul,Int.cast_ofNat] using h'.symm
    obtain ⟨t,ht⟩ := h8
    exact Or.inr ⟨2*t+d,by omega⟩

theorem start {x y : ℚ} (hx : 0<x) (hy : y^2 = f.eval x) :
    (∃ m : ℕ, 1 ≤ m ∧ Shape m (X-C x)) ∨
      (∃ a b : ℤ, Odd a ∧ (a:ℚ)*x=b ∧ (4 ∣ b-2*a ∨ 4 ∣ b-a)) := by
  obtain ⟨z,hz⟩ := clear_point hy
  obtain ⟨t,ht⟩ := den_square hz
  by_cases h : Odd x.den
  · have ho : Odd (x.den:ℤ) := by exact_mod_cast h
    exact Or.inr ⟨x.den,x.num,ho,by rw [Int.cast_natCast, Rat.den_mul_eq_num], integral_start ho hz⟩
  have ht0 : t ≠ 0 := by
    intro e
    exact x.den_ne_zero (by rw [ht,e]; norm_num)
  obtain ⟨m,c,hc,hmc⟩ := Nat.exists_eq_two_pow_mul_odd ht0
  have hm : 1 ≤ m := by
    by_contra! e
    have he : m=0 := by omega
    rw [he,pow_zero,one_mul] at hmc
    exact h (by rw [ht,hmc];exact hc.pow)
  have even : Even x.den := by by_contra he; exact h (Nat.not_even_iff_odd.mp he)
  have ha : Odd x.num := by
    have hd : 2 ∣ (x.den:ℤ) := by exact_mod_cast (even_iff_two_dvd.mp even)
    have cp : IsCoprime (x.den:ℤ) x.num :=
      Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact x.reduced.symm)
    apply Int.not_even_iff_odd.mp
    intro he
    exact (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit
      (cp.isUnit_of_dvd' hd (even_iff_two_dvd.mp he))
  have hd : (x.den:ℚ) = 2^(2*m)*(c:ℚ)^2 := by
    rw [ht,hmc,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,←pow_mul,
      Nat.mul_comm m 2]
  have hc' : Odd (c:ℤ) := by exact_mod_cast hc
  refine Or.inl ⟨m,hm,?_, -x.num, (c:ℤ)^2, 0, ha.neg,hc'.pow,?_,?_⟩
  · simpa using ne_of_gt hx
  · have he := Rat.den_mul_eq_num x
    rw [hd] at he
    simp only [coeff_sub,coeff_X,coeff_C,Int.cast_neg, Int.cast_natCast, Int.cast_pow]
    norm_num
    linear_combination -he
  · simp [coeff_X,coeff_C]

end F511Half
