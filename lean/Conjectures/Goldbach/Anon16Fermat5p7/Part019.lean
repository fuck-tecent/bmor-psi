import Conjectures.Goldbach.Anon16Fermat5p7.Part017
import Conjectures.Goldbach.Anon16Fermat5p7.Part018

noncomputable section
namespace Fermat57.DSeptic
open NumberField Polynomial Module Algebra Fermat57.Descent
open scoped NumberField Real

variable {K : Type} [Field K] [NumberField K]

theorem pure_irreducible {n : ℕ} (hn : n = 320 ∨ n = 31250) :
    Irreducible (X^7 - C (n : ℚ)) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro y he
  have hp := congrArg (padicValRat 2) he
  have ht : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hf : padicValRat 2 5 = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  rw [padicValRat.pow] at hp
  rcases hn with rfl | rfl
  · rw [show ((320:ℕ):ℚ) = 2^6 * 5 by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, ht,hf] at hp
    norm_num at hp
    omega
  · rw [show ((31250:ℕ):ℚ) = 2 * 5^6 by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, ht,hf] at hp
    norm_num at hp
    omega

theorem discr_dvd {x : 𝓞 K} {n : ℕ} (hd : finrank ℚ K = 7)
    (hn : n = 320 ∨ n = 31250) (hx : x^7=n) :
    (NumberField.discr K).natAbs ∣ 7^7 * n^6 := by
  have hm : minpoly ℚ (x:K) = X^7 - C (n : ℚ) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic (pure_irreducible hn) _ (monic_X_pow_sub_C _ (by decide))
    rw [map_sub,map_pow,aeval_X,aeval_C,map_natCast,sub_eq_zero]
    simpa only [map_pow,map_natCast,←RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 K) K) hx
  have hmz : minpoly ℤ x = X^7 - C (n:ℤ) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (by exact Int.cast_injective)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K x.isIntegral,
      ← RingOfIntegers.coe_eq_algebraMap, hm]
    simp [map_natCast]
  have ha : Algebra.adjoin ℚ ({algebraMap (𝓞 K) K x}:Set K) = ⊤ := by
    rw [← RingOfIntegers.coe_eq_algebraMap]
    have hS : (Algebra.adjoin ℚ ({(x:K)}:Set K)).toSubmodule = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      change finrank ℚ ↥(Algebra.adjoin ℚ ({(x:K)}:Set K)) = _
      rw [(Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ (x:K))).finrank,
        Algebra.adjoin.powerBasis_dim, hm, natDegree_X_pow_sub_C, hd]
    ext t
    change t ∈ (Algebra.adjoin ℚ ({(x:K)}:Set K)).toSubmodule ↔ _
    rw [hS]
    simp
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K x ha
  rw [hmz, derivative_sub, derivative_X_pow, derivative_C] at h
  have hi : (7:𝓞 K)*x^6 ∈ differentIdeal ℤ (𝓞 K) := by simpa [map_ofNat] using h
  have hl := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hi)
  have h7 : Algebra.norm ℤ (7:𝓞 K) = 7^7 := by
    simpa only [Nat.cast_ofNat, RingOfIntegers.rank,hd] using
      Algebra.norm_natCast (R:=ℤ) (S:=𝓞 K) 7
  have hn' := congrArg (Algebra.norm ℤ) hx
  rw [map_pow,Algebra.norm_natCast,RingOfIntegers.rank,hd] at hn'
  have hx2 : Algebra.norm ℤ x = n := (by decide : Odd 7).pow_injective hn'
  rw [Ideal.absNorm_span_singleton,map_mul,map_pow,hx2,h7,
      Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow, Int.natAbs_natCast] at hl
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K (𝓞 K),
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact hl

local instance dprime : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩
abbrev D7Field := AdjoinRoot (septic (5^9))
def u : D7Field := AdjoinRoot.root (septic (5^9))

theorem u_eq : u^7 = -(5^9 / 4 : D7Field) := by
  have h := AdjoinRoot.eval₂_root (septic (5^9))
  change (X^7-C (-(5^9/4):ℚ)).eval₂ (AdjoinRoot.of (septic (5^9))) u = 0 at h
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  have hn : AdjoinRoot.of (septic (5^9)) (-(5^9/4):ℚ) = -(5^9/4:D7Field) := by
    rw [map_neg, map_div₀, map_pow, map_ofNat, map_ofNat]
  exact h.trans hn

def alpha : D7Field := 4*u^4/5^5
def mu : D7Field := 10/alpha

theorem alpha_power : alpha^7 = 320 := by
  rw [alpha, div_pow,mul_pow,←pow_mul, Nat.mul_comm 4 7, pow_mul,u_eq]
  norm_num
theorem mu_power : mu^7 = 31250 := by
  rw [mu,div_pow,alpha_power]
  norm_num
def a : 𝓞 D7Field := ⟨alpha, X^7-C 320,monic_X_pow_sub_C _ (by decide), by
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_ofNat,alpha_power,sub_self]⟩
def b : 𝓞 D7Field := ⟨mu, X^7-C 31250,monic_X_pow_sub_C _ (by decide), by
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_ofNat,mu_power,sub_self]⟩

theorem a_power : a^7 = 320 := by
  apply Subtype.ext
  change (a:D7Field)^7 = 320
  exact alpha_power

theorem b_power : b^7 = 31250 := by
  apply Subtype.ext
  change (b:D7Field)^7 = 31250
  exact mu_power

theorem degree : finrank ℚ D7Field = 7 :=
  finrank_quotient_span_eq_natDegree.trans (natDegree_X_pow_sub_C (-(5^9/4)))

theorem discr_bound : (NumberField.discr D7Field).natAbs ∣ 823543000000 := by
  have h1 := discr_dvd (x:=a) (n:=320) degree (.inl rfl) (by simpa only [Nat.cast_ofNat] using a_power)
  have h2 := discr_dvd (x:=b) (n:=31250) degree (.inr rfl) (by simpa only [Nat.cast_ofNat] using b_power)
  have hg := Nat.dvd_gcd h1 h2
  rw [show Nat.gcd (7^7*320^6) (7^7*31250^6) = 823543000000 by decide] at hg
  exact hg

theorem minkowski_bound :
    ⌊(4 / π)^InfinitePlace.nrComplexPlaces D7Field *
      ((finrank ℚ D7Field).factorial / (finrank ℚ D7Field) ^ (finrank ℚ D7Field) *
      √|NumberField.discr D7Field|)⌋₊ ≤ 11463 := by
  have hd' : |(NumberField.discr D7Field:ℝ)| ≤ 823543000000 := by
    have h := Nat.le_of_dvd (by decide) discr_bound
    have hc : |NumberField.discr D7Field| ≤ 823543000000 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    exact_mod_cast hc
  have hc : InfinitePlace.nrComplexPlaces D7Field ≤ 3 := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank D7Field
    have := degree
    omega
  have hp : 4 / π ≤ (4 / 3.14159 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d6])
  have hu : (4/π)^InfinitePlace.nrComplexPlaces D7Field ≤ (4/3.14159:ℝ)^3 :=
    (pow_le_pow_left₀ (by positivity) hp _).trans (pow_le_pow_right₀ (by norm_num) hc)
  have hs : √|(NumberField.discr D7Field:ℝ)| ≤ 907493 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hd'.trans (by norm_num)⟩
  rw [degree]
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt (by positivity)]
  calc
    _ ≤ (4/3.14159:ℝ)^3 * (((7:ℕ).factorial:ℝ) / (7:ℝ)^7 * 907493) := by gcongr; norm_num
    _ < _ := by norm_num [Nat.factorial]
end Fermat57.DSeptic
