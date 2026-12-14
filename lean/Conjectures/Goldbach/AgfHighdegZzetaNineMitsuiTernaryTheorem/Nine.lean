import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.CycloPrimes

open NumberField Ideal IsCyclotomicExtension.Rat Polynomial
open scoped Classical Real
namespace CMGoldNine

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3 ^ 2} ℚ K]

include K in
lemma nine_pid : IsPrincipalIdealRing (𝓞 K) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hI
  have hf : Module.finrank ℚ K = 6 := by
    rw [IsCyclotomicExtension.Rat.finrank (3 ^ 2) K]
    decide
  have hc : InfinitePlace.nrComplexPlaces K = 3 := by
    rw [nrComplexPlaces_eq_totient_div_two (3 ^ 2) (K := K)]
    decide
  have hd : NumberField.discr K = -19683 := by
    rw [discr_prime_pow_succ 3 1 K]
    norm_num
  rw [hf, hc, hd] at hI
  have hsmall : (absNorm (I : Ideal (𝓞 K)) : ℝ) < 10 := by
    apply lt_of_le_of_lt hI
    have hpi : (4 : ℝ) / Real.pi ≤ 4 / 3 := by
      gcongr
      exact Real.pi_gt_three.le
    have hs : Real.sqrt |((-19683 : ℤ) : ℝ)| ≤ 141 := by
      apply Real.sqrt_le_iff.mpr
      norm_num
    calc
      _ ≤ ((4:ℝ) / 3)^3 * ((Nat.factorial 6 : ℝ) / (6:ℝ)^6 * 141) := by
        push_cast
        push_cast at hs
        gcongr
      _ < 10 := by norm_num [Nat.factorial]
  have hn : absNorm (I : Ideal (𝓞 K)) < 10 := by exact_mod_cast hsmall
  have hprime := Ideal.prime_of_isPrime (nonZeroDivisors.coe_ne_zero I) hi
  rcases cyclo_absNorm_prime 3 hprime with h3 | ⟨k,hk,hk'⟩
  · have hm := mem_idealOver_of_mem Nat.prime_three hprime (h3 ▸ absNorm_mem _)
    have hlie := ((mem_idealOver Nat.prime_three).mp hm).2
    rw [eq_span_zeta_sub_one_of_liesOver 3 1 K (IsCyclotomicExtension.zeta_spec (3^2) ℚ K) (I : Ideal (𝓞 K))]
    exact ⟨⟨_, rfl⟩⟩
  · omega

noncomputable def nine_equiv :
    (Polynomial ℤ ⧸ Ideal.span {(X ^ 6 + X ^ 3 + 1 : Polynomial ℤ)}) ≃+* 𝓞 K := by
  have hz := IsCyclotomicExtension.zeta_spec (3 ^ 2) ℚ K
  have he : X ^ 6 + X ^ 3 + 1 = minpoly ℤ (IsCyclotomicExtension.zeta (3 ^ 2) ℚ K) := by
    rw [← cyclotomic_eq_minpoly hz (by decide)]
    rw [cyclotomic_prime_pow_eq_geom_sum (n := 1) Nat.prime_three]
    simp [Finset.sum_range_succ]
    ring
  rw [he]
  exact ((minpoly.equivAdjoin (hz.isIntegral (by decide))).trans
    hz.adjoinEquivRingOfIntegers).toRingEquiv

end CMGoldNine
