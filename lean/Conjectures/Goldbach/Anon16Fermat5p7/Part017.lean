import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

noncomputable section
namespace Fermat57.Septic
open NumberField Polynomial Module Algebra
open scoped NumberField Real

variable {K : Type} [Field K] [NumberField K]

theorem irreducible : Irreducible (X^7 - C (2 : ℚ)) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro y he
  have hi : IsIntegral ℤ (y^7) := by
    rw [he]
    exact ⟨X - C 2, monic_X_sub_C _, by simp⟩
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ) (by decide : 0 < 7) hi
  rw [← ht] at he
  change (t:ℚ)^7 = 2 at he
  have hz : t^7 = 2 := by exact_mod_cast he
  have hn := congrArg Int.natAbs hz
  rw [Int.natAbs_pow] at hn
  change t.natAbs ^ 7 = 2 at hn
  by_cases h : t.natAbs ≤ 1
  · have := Nat.pow_le_pow_left h 7
    omega
  · have := Nat.pow_le_pow_left (by omega : 2 ≤ t.natAbs) 7
    omega

theorem minroot {x : 𝓞 K} (hx : x^7=2) : minpoly ℚ (x : K) = X^7 - C 2 := by
  symm
  apply minpoly.eq_of_irreducible_of_monic irreducible _ (monic_X_pow_sub_C _ (by decide))
  simp only [map_sub,map_pow,aeval_X,map_ofNat]
  exact sub_eq_zero.mpr (by simpa only [map_pow,map_ofNat,←RingOfIntegers.coe_eq_algebraMap] using congrArg (algebraMap (𝓞 K) K) hx)

theorem minrootZ {x : 𝓞 K} (hx : x^7=2) : minpoly ℤ x = X^7 - C 2 := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (by exact Int.cast_injective)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K x.isIntegral,
    ← RingOfIntegers.coe_eq_algebraMap, minroot hx]
  simp [map_ofNat]

private theorem gen {y : K} (hd : finrank ℚ K = 7) (h : (minpoly ℚ y).natDegree = 7) :
    Algebra.adjoin ℚ ({y}:Set K) = ⊤ := by
  have hS : (Algebra.adjoin ℚ ({y}:Set K)).toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change finrank ℚ ↥(Algebra.adjoin ℚ ({y}:Set K)) = _
    rw [(Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ y)).finrank,
      Algebra.adjoin.powerBasis_dim, h, hd]
  ext t
  change t ∈ (Algebra.adjoin ℚ ({y}:Set K)).toSubmodule ↔ _
  rw [hS]
  simp

theorem linearNorm {x : 𝓞 K} (hx : x^7=2) (hd : finrank ℚ K = 7) (r : ℕ) :
    Algebra.norm ℤ (x - r) = 2 - (r : ℤ)^7 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  have hm : minpoly ℚ ((x:K)-r) = (X + C (r:ℚ))^7 - C 2 := by
    have hs := minpoly.sub_algebraMap (x:K) (r:ℚ)
    rw [minroot hx, sub_comp, pow_comp, X_comp, C_comp, map_natCast] at hs
    exact hs
  have hn : (minpoly ℚ ((x:K)-r)).natDegree = 7 := by
    rw [hm, natDegree_sub_C, natDegree_pow, natDegree_X_add_C, mul_one]
  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ _) (gen hd hn)
  have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [← pb.finrank, hd, show pb.gen = (x:K)-r by rfl, hm, coeff_zero_eq_eval_zero] at hpb
  push_cast
  rw [hpb]
  simp
  ring

theorem discr_bound {x : 𝓞 K} (hx : x^7=2) (hd : finrank ℚ K = 7) :
    (NumberField.discr K).natAbs ≤ 52706752 := by
  have ha : Algebra.adjoin ℚ ({algebraMap (𝓞 K) K x}:Set K) = ⊤ := by
    rw [← RingOfIntegers.coe_eq_algebraMap]
    exact gen hd (by rw [minroot hx, natDegree_X_pow_sub_C])
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K x ha
  rw [minrootZ hx, derivative_sub, derivative_X_pow, derivative_C] at h
  have hi : (7:𝓞 K)*x^6 ∈ differentIdeal ℤ (𝓞 K) := by simpa [map_ofNat] using h
  have hl := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hi)
  have h7 : Algebra.norm ℤ (7:𝓞 K) = 7^7 := by
    simpa only [Nat.cast_ofNat, RingOfIntegers.rank,hd] using
      Algebra.norm_natCast (R:=ℤ) (S:=𝓞 K) 7
  have hx2 : Algebra.norm ℤ x = 2 := by simpa using linearNorm hx hd 0
  rw [Ideal.absNorm_span_singleton,map_mul,map_pow,hx2,h7] at hl
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K (𝓞 K),
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) hl

theorem minkowski_bound {x : 𝓞 K} (hx : x^7=2) (hd : finrank ℚ K = 7) :
    ⌊(4 / π)^InfinitePlace.nrComplexPlaces K *
      ((finrank ℚ K).factorial / (finrank ℚ K) ^ (finrank ℚ K) * √|NumberField.discr K|)⌋₊ ≤ 92 := by
  have hd' : |(NumberField.discr K:ℝ)| ≤ 52706752 := by
    have h := discr_bound hx hd
    have hc : |NumberField.discr K| ≤ 52706752 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    exact_mod_cast hc
  have hc : InfinitePlace.nrComplexPlaces K ≤ 3 := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hp : 4 / π ≤ (4 / 3.14 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d2.le
  have hu : (4/π)^InfinitePlace.nrComplexPlaces K ≤ (4/3.14:ℝ)^3 :=
    (pow_le_pow_left₀ (by positivity) hp _).trans (pow_le_pow_right₀ (by norm_num) hc)
  have hs : √|(NumberField.discr K:ℝ)| ≤ 7261 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hd'.trans (by norm_num)⟩
  rw [hd]
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt (by positivity)]
  calc
    _ ≤ (4/3.14:ℝ)^3 * (((7:ℕ).factorial:ℝ) / (7:ℝ)^7 * 7261) := by gcongr; norm_num
    _ < _ := by norm_num [Nat.factorial]
end Fermat57.Septic
