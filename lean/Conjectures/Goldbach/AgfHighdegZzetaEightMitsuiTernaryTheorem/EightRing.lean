import Mathlib

open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Polynomial
open NumberField.InfinitePlace Real
noncomputable section
namespace CMGold

variable (K : Type) [Field K] [NumberField K] [hK : IsCyclotomicExtension {8} ℚ K]

include hK in
theorem eight_pid : IsPrincipalIdealRing (𝓞 K) := by
  have hpow : IsCyclotomicExtension {2^(2+1)} ℚ K := hK
  have ht : Nat.totient 8 = 4 := by decide
  have hd : NumberField.discr K = 256 := by
    rw [discr_prime_pow 2 3 K]
    norm_num [show Nat.totient (2^3) = 4 by decide, ht]
  have hm : (4 / π) ^ nrComplexPlaces K *
      ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
      (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K * √|NumberField.discr K|) < 3 := by
    rw [hd, IsCyclotomicExtension.Rat.finrank 8 K,
      nrComplexPlaces_eq_totient_div_two 8, ht, show 4 / 2 = (2:ℕ) by decide,
      show Nat.factorial 4 = 24 by decide]
    norm_num [show Real.sqrt 256 = 16 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num]
    have hp : 4 / π ≤ (4:ℝ)/3 := by gcongr; exact pi_gt_three.le
    have hsq := pow_le_pow_left₀ (by positivity) hp 2
    norm_num at hsq
    linarith
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro q hq hprime P hP _
  have hle := (Finset.mem_Icc.mp hq).2
  have hlt := (Nat.le_floor_iff (by positivity)).mp hle |>.trans_lt hm
  have hlt' : q < 3 := by exact_mod_cast hlt
  have h2 := hprime.two_le
  have he : q = 2 := by omega
  subst q
  obtain ⟨hP₁,hP₂⟩ := hP
  rw [eq_span_zeta_sub_one_of_liesOver 2 2 K (zeta_spec (2^(2+1)) ℚ K) P]
  exact ⟨_,rfl⟩

abbrev R8 := Polynomial ℤ ⧸ (Ideal.span {Polynomial.X ^ 4 + 1} : Ideal (Polynomial ℤ))

def eightEquiv : R8 ≃+* 𝓞 K := by
  let hpow : IsCyclotomicExtension {2^3} ℚ K := hK
  let hζ := zeta_spec (2^3) ℚ K
  let b : PowerBasis ℤ (𝓞 K) := hζ.integralPowerBasisOfPrimePow
  have h : minpoly ℤ b.gen = X ^ 4 + 1 := by
    rw [show b.gen = hζ.toInteger from hζ.integralPowerBasisOfPrimePow_gen,
      ← RingOfIntegers.minpoly_coe]
    change minpoly ℤ (zeta (2^3) ℚ K) = _
    rw [← cyclotomic_eq_minpoly hζ (by decide)]
    rw [cyclotomic_prime_pow_eq_geom_sum (n:=2) Nat.prime_two, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, add_comm]
    rfl
  exact (AdjoinRoot.equiv' (X ^ 4 + 1) b
    (by rw [h,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])
    (by rw [← h]; exact minpoly.aeval _ _)).toRingEquiv

def parityMap : R8 →+* ZMod 2 :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 2)) 1) (by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,map_add,map_pow,map_one,Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [one_pow, show (1:ZMod 2) + 1 = 0 by decide,zero_mul])

theorem parityMap_odd (a b c d : ℤ) (ho : Odd (a+b+c+d)) :
    parityMap (Ideal.Quotient.mk _ (C a + C b * X + C c * X ^ 2 + C d * X ^ 3)) = 1 := by
  rw [parityMap, Ideal.Quotient.lift_mk]
  simp only [eval₂_add, eval₂_mul, eval₂_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Int.coe_castRingHom, one_pow, mul_one, ← Int.cast_add]
  obtain ⟨k,hk⟩ := ho
  rw [hk]
  push_cast
  rw [show (2:ZMod 2) = 0 by decide,zero_mul,zero_add]

end CMGold
end
