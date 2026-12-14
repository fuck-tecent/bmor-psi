import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowBase
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm
import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Density

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from modules below under
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach

A Rosser upper weight for the moving differences L-pqs. Based on
Goldbach-Proofs, Apache-2.0, PortWangSieveS7ThirdBandSingleMarkUpper/Mark.lean
and PortWangSieveS1BaseCountLowerPremise/UpperWeights.lean.
There is no marked prime in this weight. The two levels depend on the
shorter of the two factors of the switched product.
-/
noncomputable section
namespace ChenBox.Switch
open Finset Filter WangSieve Dyadic2k.RI

def z : ℝ := 19/100

structure Tier where
  d : ℝ
  t : ℝ
  c : ℝ
  min_s : 3/2 ≤ t
  max_s : t ≤ 3
  gap : z * t < d
  cap : d ≤ 56495/100000
  margin : 4/(z*t) < c

def normal : Tier where
  d := 5648/10000
  t := 5647/1900
  c := 709/100
  min_s := by norm_num
  max_s := by norm_num
  gap := by norm_num [z]
  cap := by norm_num
  margin := by norm_num [z]

def middle : Tier where
  d := 5346/10000
  t := 5345/1900
  c := 749/100
  min_s := by norm_num
  max_s := by norm_num
  gap := by norm_num [z]
  cap := by norm_num
  margin := by norm_num [z]

def D (T : Tier) (L : ℕ) := ⌊(L:ℝ)^T.d⌋₊

def W (T : Tier) (η : ℝ) (L : ℕ) (s : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  s * rosserArithmeticWeight (band η z L) (D T L) true

variable {k L : ℕ} {η e : ℝ} {s a : ArithmeticFunction ℝ}

theorem t_pos (T : Tier) : 0 < T.t := by linarith [T.min_s]

theorem d_gt (T : Tier) : z < T.d := by
  have h := T.gap
  unfold z at *
  linarith [T.min_s]

theorem d_pos (T : Tier) : 0 < T.d := lt_trans (by norm_num [z]) (d_gt T)

theorem level_ready (T : Tier) :
    ∀ᶠ L : ℕ in atTop, 1 < D T L ∧ ∀ η : ℝ, ∀ p ∈ band η z L, p < D T L := by
  filter_upwards [cut_level (by norm_num [z] : 0 ≤ z) zero_lt_one
      (by simpa only [mul_one] using d_gt T : z*1 < T.d),
    (floor_power_tendsto (d_pos T)).eventually_ge_atTop 2] with L hcut hD
  rw [div_one, Real.rpow_one] at hcut
  exact ⟨hD, fun _ _ hp =>
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)⟩

theorem weight_budget (T : Tier) (hu : L ≤ 2^k) : smallLevel L * D T L ≤ level k := by
  have h1 := radius_one k
  have h0 := radius_pos k
  have hn : (L:ℝ) ≤ radius k := Nat.cast_le.mpr hu
  have hg (r : ℝ) (hr : 0 ≤ r) : (⌊(L:ℝ)^r⌋₊ : ℝ) ≤ radius k ^ r :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr)
  apply Nat.le_floor
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul (hg _ (by norm_num : (0:ℝ) ≤ 1/100000))
    (hg _ (d_pos T).le) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [T.cap])

theorem support (T : Tier) (hu : L ≤ 2^k) (hs : Seed η L s) :
    Supported (level k) (W T η L s) :=
  oddSupport_convolution (weight_budget T hu) hs.support
    (rosser_support (fun _ h => band_info h) le_rfl)

theorem large_prime (T : Tier) (η : ℝ) (L : ℕ) :
    HasPrimeSupport (band η z L) (rosserArithmeticWeight (band η z L) (D T L) true) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ h => band_info h) hn).2.2.2

theorem coprime (T : Tier) (hL : 1 ≤ L) (hη : η ≤ z) (hs : Seed η L s)
    (r : ℕ) (hr : W T η L s r ≠ 0) : Nat.Coprime L r := by
  have hp : HasPrimeSupport (primeSet z L) (W T η L s) := by
    rw [← band_union hL hη]
    exact prime_support_mul (prime_support_le hs.prime subset_union_left)
      (prime_support_le (large_prime T η L) subset_union_right)
  exact prime_support_coprime (fun p h => (primeSet_mem.mp h).2.2.1) hp hr

theorem bound (T : Tier) (hs : Seed η L s) :
    ∀ r, |W T η L s r| ≤ (r.divisors.card:ℝ)^1 :=
  convolution_abs_le_divisors_pow (f := s)
    (g := rosserArithmeticWeight (band η z L) (D T L) true) (J := 0) (K := 0)
    (fun r => by simpa only [pow_zero] using hs.bounded r)
    (fun r => by simpa only [pow_zero] using (rosserArithmeticWeight_abs_le_one (band η z L) (D T L) true r))

theorem mass_identity (T : Tier) (hu : L ≤ 2^k) (hs : Seed η L s) :
    oddTotientMass (level k) (W T η L s) =
      oddTotientMass (smallLevel L) s *
        oddTotientMass (D T L) (rosserArithmeticWeight (band η z L) (D T L) true) :=
  oddTotientMass_convolution (weight_budget T hu) hs.support
    (rosser_support (fun _ h => band_info h) le_rfl)
    (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η z L)
      hs.prime (large_prime T η L))

theorem indicator_upper (T : Tier) (hL : 1 ≤ L) (hη : η ≤ z)
    (hs : SeedPair η e L a s) (hD : 1 < D T L) (hcut : ∀ p ∈ band η z L, p < D T L)
    (m : ℕ) (hm : m ≠ 0) :
    sieveSetIndicator (primeSet z L) m ≤ divisorSum (W T η L s) m := by
  have hzero : HasPrimeSupport (band η z L) 0 := fun _ h => False.elim (h rfl)
  have hz : divisorSum (0 : ArithmeticFunction ℝ) m ≤ sieveSetIndicator (band η z L) m := by
    simp only [divisorSum, zero_apply, sum_const_zero, sieveSetIndicator]
    split <;> norm_num
  have hu := (rosser_divisor_sum_sandwich (band η z L) (D T L) hm
    (fun _ h => (band_info h).1) hcut hD).2
  have ht := (presievedRosser_pointwise (band_disjoint η z L) a s 0 _
    hs.lower.prime hs.upper.prime hzero (large_prime T η L) hm (hs.pointwise _ hm) ⟨hz,hu⟩).2
  rwa [band_union hL hη] at ht

theorem prime_upper (T : Tier) (hL : 1 ≤ L) (hη : η ≤ z)
    (hs : SeedPair η e L a s) (hD : 1 < D T L) (hcut : ∀ p ∈ band η z L, p < D T L)
    (m : ℕ) (hm : (L:ℝ)^z < (m:ℝ)) :
    (if m.Prime then (1:ℝ) else 0) ≤ divisorSum (W T η L s) m := by
  have hpos : 0 < m := Nat.cast_pos.mp ((Real.rpow_nonneg (Nat.cast_nonneg L) _).trans_lt hm)
  refine le_trans ?_ (indicator_upper T hL hη hs hD hcut m hpos.ne')
  unfold sieveSetIndicator
  split_ifs with h h'
  · exact le_rfl
  · exfalso
    apply h'
    intro p hp hd
    have hp' := primeSet_mem.mp hp
    rcases (Nat.dvd_prime h).mp hd with he | he
    · exact hp'.1.ne_one he
    · subst p
      exact hm.not_ge hp'.2.2.2
  · exact zero_le_one
  · exact le_rfl

end ChenBox.Switch
end
