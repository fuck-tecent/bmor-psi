import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds

/-
Adapted from @zhengjieji, AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part010
(108bb05fa, Apache License 2.0, http://www.apache.org/licenses/LICENSE-2.0).
The ramified cases, discriminant calculation and degree-eight bound are for conductor 15.
-/

open NumberField Ideal IsCyclotomicExtension.Rat

namespace Fifteen

theorem fifteen_absNorm_ge {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {15} ℚ K] (P : Ideal (𝓞 K)) (hp : P.IsPrime) (hne : P ≠ 0) :
    16 ≤ P.absNorm := by
  let : P.IsPrime := hp
  let : P.IsMaximal := hp.isMaximal hne
  obtain ⟨q, n, hn, hm, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hgt : 1 < P.absNorm := hnorm.symm ▸ one_lt_pow₀ hq.one_lt hn.ne'
  let : Fact q.Prime := ⟨hq⟩
  let : P.LiesOver (span {(q : ℤ)}) := by
    have hmax : (span {(q : ℤ)}).IsMaximal := inferInstance
    refine ⟨hmax.eq_of_le (inferInstance : (under ℤ P).IsPrime).ne_top ?_⟩
    rw [span_singleton_le_iff_mem, mem_under, map_natCast]
    exact hm
  by_cases hd : q ∣ 15
  · rcases hq.dvd_mul.mp (show q ∣ 3 * 5 from hd) with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h
      subst q
      have ho : orderOf ((3 : ℕ) : ZMod 5) = 4 :=
        orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
      rw [← Ideal.pow_inertiaDeg 3 P, IsCyclotomicExtension.Rat.inertiaDeg_eq
        15 (p := 3) (k := 0) (m := 5) K P rfl (by decide), ho]
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h
      subst q
      have ho : orderOf ((5 : ℕ) : ZMod 3) = 2 :=
        orderOf_eq_prime (by decide) (by decide)
      rw [← Ideal.pow_inertiaDeg 5 P, IsCyclotomicExtension.Rat.inertiaDeg_eq
        15 (p := 5) (k := 0) (m := 3) K P rfl (by decide), ho]
      decide
  have hcast : (P.absNorm : ZMod 15) = 1 := by
    rw [← Ideal.pow_inertiaDeg q P, inertiaDeg_eq_of_not_dvd q K P hd,
      Nat.cast_pow, pow_orderOf_eq_one]
  have hmod : P.absNorm % 15 = 1 := by
    let : Fact (1 < (15 : ℕ)) := ⟨by decide⟩
    rw [← ZMod.val_natCast, hcast, ZMod.val_one]
  omega

theorem fifteen_discr (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K] :
    NumberField.discr K = 1265625 := by
  have hpf : (15 : ℕ).primeFactors = {3,5} := by
    rw [show (15 : ℕ) = 3*5 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
    simp
  rw [IsCyclotomicExtension.Rat.discr 15 K, hpf, show Nat.totient 15 = 8 by decide]
  norm_num

theorem fifteen_pid : IsPrincipalIdealRing (𝓞 (CyclotomicField 15 ℚ)) := by
  let K := CyclotomicField 15 ℚ
  let : IsCyclotomicExtension {15} ℚ K := CyclotomicField.isCyclotomicExtension 15 ℚ
  change IsPrincipalIdealRing (𝓞 K)
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hI
  have hlo := fifteen_absNorm_ge (I : Ideal (𝓞 K)) hi (nonZeroDivisors.coe_ne_zero I)
  have hf : Module.finrank ℚ K = 8 := by rw [IsCyclotomicExtension.Rat.finrank 15 K]; decide
  have hc : InfinitePlace.nrComplexPlaces K = 4 := by
    rw [nrComplexPlaces_eq_totient_div_two 15 (K := K)]; decide
  rw [hf, hc, fifteen_discr K] at hI
  have hh : (absNorm (I : Ideal (𝓞 K)) : ℝ) < 16 := by
    refine lt_of_le_of_lt hI ?_
    norm_num [Nat.factorial]
    have hs : Real.sqrt 1265625 ≤ 1125 := by apply Real.sqrt_le_iff.mpr; norm_num
    calc
      _ ≤ (4 / (3 : ℝ)) ^ 4 * (315 / 131072 * 1125) := by
        gcongr
        exact Real.pi_gt_three.le
      _ < _ := by norm_num
  exact ((not_lt_of_ge hlo) (by exact_mod_cast hh)).elim

end Fifteen
