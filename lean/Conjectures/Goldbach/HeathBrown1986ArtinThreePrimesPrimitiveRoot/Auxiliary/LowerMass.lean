import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerDefs
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Cstar
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserProfiles
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveLayers
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SupportLevels
import Conjectures.Goldbach.RoughFifthMass

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LowerMass.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo
open Dyadic2k.RI.ForBaseTwo

/-!
# The lower Rosser main term for the primes above five

Adapted from logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI.LowerRosserMass,
FullDensity and PresievedMassBasics, revision 0cfc678b7 (Apache-2.0).
The twin constant comes from the same author's Dyadic2kLitP3starUpperSieveGrh.Proof1,
revision 8332c4292 (Apache-2.0).

We use the linear sieve on the first interval with parameter 2.1987.
The inequality 2.1987 times 0.2501 < 0.5499 absorbs the floor at the sieve
level. The small primes 3 and 5 are absent from the sieve, yielding a factor
of 8/3 compared with the product over all odd primes.
-/

noncomputable section
namespace HBFixedSieve

open Filter Finset Dyadic2k.RI
open Dyadic2k.P3star.ForBaseTwo (twinConstant twinConstant_pos)
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

private lemma lower_amp_pos : 0 < suzukiLowerSieveAmplitude := by
  rw [rosserSieveAmplitude_eq]
  positivity

/-- The first two terms of the odd power series for the logarithm suffice. -/
private lemma lower_log_bound :
    (8242 : ℝ) / 100000 ≤ Real.log ((21987 : ℝ) / 10000 - 1) / (21987 / 10000) := by
  have h := Real.sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 1987 / 21987)
    (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private lemma lower_profile_bound :
    suzukiLowerSieveAmplitude * (8241 / 100000) ≤
      suzukiContinuousLowerFactor (21987 / 10000) -
        suzukiLowerSieveAmplitude * (1 / 100000) := by
  have hs : (2 : ℝ) ≤ 21987 / 10000 := by norm_num
  have ht : (21987 : ℝ) / 10000 ≤ 4 := by norm_num
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract hs ht,
    suzukiLowerSieveFactorFirstInterval_eq_log hs ht]
  linarith only [mul_le_mul_of_nonneg_left lower_log_bound lower_amp_pos.le]

private lemma upper_profile_eq :
    suzukiContinuousUpperFactor 2 + suzukiLowerSieveAmplitude * (1 / 100000) =
      suzukiLowerSieveAmplitude * (1 / 2 + 1 / 100000) := by
  rw [suzukiUpperFactor_eq_rosserUpperProfile (by norm_num : (1 : ℝ) < 2) (by norm_num)]
  norm_num [rosserUpperProfile, profilePrimitive]
  ring

/-- Loss caused by the small-prime sieve and the two Rosser density errors. -/
private lemma lower_density_loss :
    suzukiLowerSieveAmplitude * (8238 / 100000) ≤
      suzukiLowerSieveAmplitude * (8241 / 100000) -
        (Real.exp (1 / 100000) - 1 + (1 / 100000) * Real.exp (1 / 100000)) *
          (suzukiLowerSieveAmplitude * (1 / 2 + 1 / 100000)) := by
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ 1 / 100000) (by norm_num)
  have h : (8238 : ℝ) / 100000 ≤
      8241 / 100000 - (Real.exp (1 / 100000) - 1 + 1 / 100000 * Real.exp (1 / 100000)) *
        (1 / 2 + 1 / 100000) := by
    linarith only [he]
  exact (mul_le_mul_of_nonneg_left h lower_amp_pos.le).trans_eq (by ring)

private lemma lower_cut {s : ℝ} (hs : 0 < s) (hgap : s * (2501 / 10000) < 5499 / 10000) :
    ∀ᶠ k : ℕ in atTop, ⌈((2 ^ k : ℕ) : ℝ) ^ ((2501 : ℝ) / 10000)⌉₊ ≤
      ⌈(lowerD k : ℝ) ^ (1 / s)⌉₊ := by
  filter_upwards [eventually_power_floor_dominates (by positivity) hgap] with k hk
  apply Nat.ceil_mono
  have h := Real.rpow_le_rpow (by positivity) hk (by positivity : 0 ≤ (1 : ℝ) / s)
  rw [← Real.rpow_mul (by positivity),
    show s * (2501 / 10000) * (1 / s) = 2501 / 10000 by field_simp] at h
  exact h

private lemma lower_large_estimates (η : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      let Q := lowerQ η k
      let D := lowerD k
      rosserDensityProduct Q * (suzukiLowerSieveAmplitude * (8241 / 100000)) ≤
        oddTotientMass D (rosserArithmeticWeight Q D false) ∧
      oddTotientMass D (rosserArithmeticWeight Q D true) ≤
        rosserDensityProduct Q * (suzukiLowerSieveAmplitude * (1 / 2 + 1 / 100000)) := by
  have hD : Tendsto lowerD atTop atTop := dyadicFloorPower_tendsto (by norm_num)
  have herr : 0 < suzukiLowerSieveAmplitude * (1 / 100000) :=
    mul_pos lower_amp_pos (by norm_num)
  have hL := hD.eventually (rosser_lower_density (by norm_num : (2 : ℝ) ≤ 21987 / 10000) herr)
  have hU := hD.eventually (rosser_upper_density (s := 2) (by norm_num) (by norm_num) herr)
  filter_upwards [hL, hU, lower_cut (s := 21987 / 10000) (by norm_num) (by norm_num),
    lower_cut (s := 2) (by norm_num) (by norm_num)] with k hl hu hk hk'
  have hQ (p : ℕ) (hp : p ∈ lowerQ η k) : p.Prime ∧ 2 < p :=
    ⟨(largeRosserPrimes_mem hp).1, (largeRosserPrimes_mem hp).2.1⟩
  have hV := rosserDensityProduct_nonneg (lowerQ η k) (fun p hp => (hQ p hp).2)
  constructor
  · exact (mul_le_mul_of_nonneg_left lower_profile_bound hV).trans
      (hl _ hQ (fun _ hp => (largeRosserPrimes_mem hp).2.2.trans_le hk))
  · have h := hu _ hQ (fun _ hp => (largeRosserPrimes_mem hp).2.2.trans_le hk')
    rw [upper_profile_eq] at h
    exact h

private lemma lower_product {η : ℝ} {k : ℕ}
    (hz : 5 ≤ dyadicFloorPower η k)
    (hz' : dyadicFloorPower η k < ⌈((2 ^ k : ℕ) : ℝ) ^ ((2501 : ℝ) / 10000)⌉₊) :
    lowerV η k * rosserDensityProduct (lowerQ η k) =
      8 / 3 * goldbachEulerProduct (⌈((2 ^ k : ℕ) : ℝ) ^ ((2501 : ℝ) / 10000)⌉₊ - 1) := by
  have h5 : goldbachEulerProduct 5 = 3 / 8 := by
    have h : oddPrimesUpTo 5 = {3, 5} := by decide
    norm_num [goldbachEulerProduct, h]
  have h := goldbachEulerProduct_mul_large (Nat.lt_succ_of_le hz)
  rw [h5, Nat.succ_sub_one] at h
  change 3 / 8 * lowerV η k = goldbachEulerProduct (dyadicFloorPower η k) at h
  rw [← goldbachEulerProduct_mul_large hz', ← h]
  unfold lowerQ
  ring

/-- Only a lower bound is required, so the upper bound on the logarithm of
the rounded cutoff suffices to transport the Mertens limit. -/
private lemma lower_mertens :
    ∀ᶠ k : ℕ in atTop,
      (658 / 1000 : ℝ) * (30 / 8) * Cstar ≤ Real.log ((2 ^ k : ℕ) : ℝ) *
        (8 / 3 * goldbachEulerProduct (⌈((2 ^ k : ℕ) : ℝ) ^ ((2501 : ℝ) / 10000)⌉₊ - 1) *
          (suzukiLowerSieveAmplitude * (8238 / 100000))) := by
  let β : ℝ := 2501 / 10000
  let c : ℝ := 8 / 3 * (suzukiLowerSieveAmplitude * (8238 / 100000))
  have hβ : 0 < β := by norm_num [β]
  have hc : 0 < c := mul_pos (by norm_num) (mul_pos lower_amp_pos (by norm_num))
  have heq : 2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant * c =
      (87872 / 100000 : ℝ) * twinConstant := by
    dsimp [c]
    have h := (Real.exp_pos Real.eulerMascheroniConstant).ne'
    rw [rosserSieveAmplitude_eq, Real.exp_neg]
    field_simp
    ring
  have htarget : β * ((658 / 1000 : ℝ) * (30 / 8) * Cstar) <
      2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant * c := by
    rw [heq, Cstar]
    dsimp [β]
    linarith only [twinConstant_pos]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((goldbachEulerProduct_log_tendsto.mul_const c).eventually_const_lt htarget)
  filter_upwards [((tendsto_rpow_atTop hβ).comp dyadicCast_tendsto_atTop).eventually_gt_atTop
    ((N + 2 : ℕ) : ℝ)] with k hk
  let H : ℝ := ((2 ^ k : ℕ) : ℝ)
  let z := ⌈H ^ β⌉₊ - 1
  have hz : N + 2 < ⌈H ^ β⌉₊ := Nat.lt_ceil.mpr hk
  have hz' : (z : ℝ) < H ^ β := Nat.lt_ceil.mp (by dsimp [z]; omega)
  have hzpos : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by dsimp [z]; omega)
  have hlog := Real.log_le_log hzpos hz'.le
  rw [Real.log_rpow (by dsimp [H]; positivity)] at hlog
  apply (mul_le_mul_iff_right₀ hβ).mp
  calc
    _ ≤ Real.log (z : ℝ) * goldbachEulerProduct z * c :=
      (hN z (by dsimp [z]; omega)).le
    _ ≤ β * Real.log H * goldbachEulerProduct z * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog
        (goldbachEulerProduct_nonneg z)) hc.le
    _ = β * (Real.log H * (8 / 3 * goldbachEulerProduct z *
          (suzukiLowerSieveAmplitude * (8238 / 100000)))) := by dsimp [c]; ring

private lemma lower_presieved_identity {η : ℝ} {k : ℕ} {sL sU : ArithmeticFunction ℝ}
    (hs : LowerBrun η k sL sU) {T : ℕ} (hT : lowerA k * lowerD k ≤ T) :
    oddTotientMass T (lowerW η k sL sU) =
      oddTotientMass (lowerA k) sU *
          oddTotientMass (lowerD k) (rosserArithmeticWeight (lowerQ η k) (lowerD k) false) +
        (oddTotientMass (lowerA k) sL - oddTotientMass (lowerA k) sU) *
          oddTotientMass (lowerD k) (rosserArithmeticWeight (lowerQ η k) (lowerD k) true) := by
  let Q := lowerQ η k
  let D := lowerD k
  have hp (p : ℕ) (h : p ∈ Q) : p.Prime ∧ Odd p := by
    obtain ⟨hp, h2, _⟩ := largeRosserPrimes_mem h
    exact ⟨hp, Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2.ne')⟩
  have hPQ : Disjoint (lowerP η k) Q := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    have h := (mem_sdiff.mp h₁).1
    rw [Nat.add_sub_cancel] at h
    exact (mem_sdiff.mp h₂).2 h
  have hsQ (t : Bool) : HasPrimeSupport Q (rosserArithmeticWeight Q D t) :=
    fun _ hn => (rosserArithmeticWeight_support Q D t hp hn).2.2.2
  have hr (t : Bool) (n : ℕ) (hn : ¬ (Odd n ∧ n ≤ D)) :
      rosserArithmeticWeight Q D t n = 0 := by
    by_contra h
    obtain ⟨_, hodd, hlt, _⟩ := rosserArithmeticWeight_support Q D t hp h
    exact hn ⟨hodd, hlt.le⟩
  exact (presievedRosser_totient_mass hPQ sL sU _ _ hs.primeL hs.primeU
    (hsQ false) (hsQ true) hT (fun n hn => (hs.support n hn).1)
    (fun n hn => (hs.support n hn).2) (hr false) (hr true)).1

/-- The lower main term, uniform in the admissible small-prime coefficients. -/
theorem lower_mass {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 100000) :
    ∀ᶠ k : ℕ in atTop, ∀ sL sU, LowerBrun η k sL sU →
      ∀ T, lowerA k * lowerD k ≤ T →
        (658 / 1000 : ℝ) * (30 / 8) * Cstar ≤
          Real.log ((2 ^ k : ℕ) : ℝ) * oddTotientMass T (lowerW η k sL sU) := by
  filter_upwards [lower_large_estimates η, lower_mertens,
    (dyadicFloorPower_tendsto hη).eventually_ge_atTop 5,
    dyadicCast_tendsto_atTop.eventually_gt_atTop 1] with k hlarge hmain hz hH
  intro sL sU hs T hT
  have hz' : dyadicFloorPower η k < ⌈((2 ^ k : ℕ) : ℝ) ^ ((2501 : ℝ) / 10000)⌉₊ := by
    apply Nat.lt_ceil.mpr
    exact (Nat.floor_le (by positivity)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hH (hη'.trans (by norm_num)))
  have hV : 0 ≤ lowerV η k :=
    rosserDensityProduct_nonneg (lowerP η k) (fun _ h => (largeRosserPrimes_mem h).2.1)
  have hQ : 0 ≤ rosserDensityProduct (lowerQ η k) :=
    rosserDensityProduct_nonneg _ (fun _ h => (largeRosserPrimes_mem h).2.1)
  have hcomp := (presievedRosser_density_bounds hV hQ
    (mul_nonneg lower_amp_pos.le (by norm_num)) (mul_nonneg lower_amp_pos.le (by norm_num))
    hs.massL hs.massU hs.le_massU hs.mono hlarge.1 hlarge.2).1
  rw [← lower_product hz hz'] at hmain
  rw [lower_presieved_identity hs hT]
  exact hmain.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left lower_density_loss (mul_nonneg hV hQ)).trans hcomp)
    (Real.log_natCast_nonneg _))

end HBFixedSieve
