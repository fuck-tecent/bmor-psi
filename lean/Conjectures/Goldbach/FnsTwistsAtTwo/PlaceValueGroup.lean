import Conjectures.Goldbach.FnsTwistsAtTwo.FiniteInertia

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open IsDedekindDomain
open scoped NumberField

variable {K Γ₀ : Type*} [Field K] [NumberField K] [LinearOrderedCommGroupWithZero Γ₀]

private def primeTwo : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {2}
  isPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  ne_bot := Ideal.span_singleton_eq_bot.not.mpr (by decide : (2 : ℤ) ≠ 0)

private theorem valuation_primeTwo_two : primeTwo.valuation ℚ 2 = WithZero.exp (-1 : ℤ) := by
  have he : primeTwo.valuation ℚ 2 = primeTwo.intValuation 2 := by
    simpa only [map_ofNat] using primeTwo.valuation_of_algebraMap (K := ℚ) 2
  rw [he, primeTwo.intValuation_eq_exp_neg_multiplicity (by decide : (2 : ℤ) ≠ 0)]
  change WithZero.exp (-multiplicity primeTwo.asIdeal primeTwo.asIdeal : ℤ) = _
  rw [multiplicity_self (FiniteMultiplicity.of_prime_left primeTwo.prime primeTwo.ne_bot)]
  rfl

/-- The given valuation and the normalized valuation of its prime define the same
valuation ring. -/
theorem adicValuation_equiv_valuationPrime (v : Valuation K Γ₀) (h2 : v 2 < 1) :
    (HeightOneSpectrum.valuation K
      ⟨valuationPrime v, inferInstance, valuationPrime_ne_bot v h2⟩).IsEquiv v := by
  let q : HeightOneSpectrum (𝓞 K) := ⟨valuationPrime v, inferInstance, valuationPrime_ne_bot v h2⟩
  apply Valuation.isEquiv_of_val_le_one
  intro x
  constructor
  · intro hx
    obtain ⟨n, d, he⟩ := q.exists_primeCompl_mul_eq_of_integer x hx
    have hd : v (algebraMap (𝓞 K) K d.val) = 1 :=
      (valuation_le_one_of_algebraicInteger v _).antisymm
        (not_lt.mp fun h => d.property ((mem_valuationPrime v _).mpr h))
    have h := congrArg v he
    rw [map_mul, hd, mul_one] at h
    rw [h]
    exact valuation_le_one_of_algebraicInteger v _
  · intro hx
    obtain ⟨n, d, hd, he⟩ := valuation_fraction v (valuationPrime v) (valuationPrime_ne_bot v h2)
      (mem_valuationPrime v) (valuation_le_one_of_algebraicInteger v) hx
    have hdc : d ∈ q.asIdeal.primeCompl := by
      intro hd'
      exact (lt_irrefl _) (hd ▸ (mem_valuationPrime v d).mp hd')
    have hd' : q.valuation K (algebraMap (𝓞 K) K d) = 1 := by
      rw [q.valuation_of_algebraMap, q.intValuation_eq_one_iff_mem_primeCompl]
      exact hdc
    have hh := congrArg (q.valuation K) he
    rw [map_mul, hd', mul_one] at hh
    rw [hh]
    exact q.valuation_le_one (K := K) n

/-- At a prime of ramification index one over two, the value of a nonzero element
is an integer power of the value of two. -/
theorem exists_zpow_of_ramification_one (v : Valuation K Γ₀) (h2 : v 2 < 1)
    (he : (valuationPrime v).ramificationIdx ℤ = 1) {x : K} (hx : x ≠ 0) :
    ∃ j : ℤ, v x = v 2 ^ j := by
  let q : HeightOneSpectrum (𝓞 K) := ⟨valuationPrime v, inferInstance, valuationPrime_ne_bot v h2⟩
  have : q.asIdeal.LiesOver primeTwo.asIdeal := ⟨(valuationPrime_under_int v h2).symm⟩
  have hq : WithZero.exp (-1 : ℤ) = q.valuation K 2 := by
    simpa only [map_ofNat, show q.asIdeal.ramificationIdx ℤ = 1 from he, pow_one,
      valuation_primeTwo_two] using primeTwo.valuation_liesOver K q (2 : ℚ)
  let j := -(q.valuation K x).log
  have hqeq : q.valuation K x = q.valuation K ((2 : K) ^ j) := by
    rw [map_zpow₀, ← hq, ← WithZero.exp_zsmul]
    simpa [j, Int.zsmul_eq_mul] using
      (WithZero.exp_log ((map_ne_zero (q.valuation K)).mpr hx)).symm
  have hv : (q.valuation K).IsEquiv v := adicValuation_equiv_valuationPrime v h2
  exact ⟨j, by rw [← map_zpow₀]; exact le_antisymm ((hv x _).mp hqeq.le) ((hv _ x).mp hqeq.ge)⟩

end Conjectures.Goldbach.FnsTwistsAtTwoAux
