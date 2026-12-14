import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerDefs
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.HighDefs
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveDensity

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LowerSplit.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo
open Dyadic2k.RI.ForBaseTwo

/-!
# Factorization of a presieved lower Rosser weight

Adapted from logtrusoul's Dyadic2kLitRiNarrowStripSieve, in particular
RI.DesignedReady, RI.DesignedBilinear, RI.PresievedRosser and RI.SupportLevels (Apache-2.0).
A strict gap between the sum of the two sieve levels and the dispersion
level absorbs both the dyadic box constants and the floors, uniformly
over the allowed division of the modulus.
-/

noncomputable section
namespace HBFixedSieve
open Filter Dyadic2k.RI

private theorem rosser_budget {σ d θ : ℝ} (h : σ + d < θ) (R : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ θ →
      dyadicFloorPower σ k * (2 ^ (R + 2) * dyadicFloorPower d k) ≤
        dyadicFloorPower x k * dyadicFloorPower (θ - x) k := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp dyadicCast_tendsto_atTop
  filter_upwards [ht.eventually_ge_atTop (4 * 2 ^ (R + 2)),
    dyadicCast_tendsto_atTop.eventually_ge_atTop (1 : ℝ)] with k hk hH
  intro x hx hxt
  let H : ℝ := (2 ^ k : ℕ)
  have hpos : 0 < H := zero_lt_one.trans_le hH
  change (4 : ℝ) * 2 ^ (R + 2) ≤ H ^ (θ - (σ + d)) at hk
  have hl : (dyadicFloorPower σ k : ℝ) ≤ H ^ σ := Nat.floor_le (by positivity)
  have hd : (dyadicFloorPower d k : ℝ) ≤ H ^ d := Nat.floor_le (by positivity)
  have hf := floored_power_product_lower hH hx (sub_nonneg.mpr hxt)
  rw [add_sub_cancel] at hf
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ hf)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  calc
    _ = (4 * 2 ^ (R + 2)) * ((dyadicFloorPower σ k : ℝ) * dyadicFloorPower d k) := by ring
    _ ≤ H ^ (θ - (σ + d)) * (H ^ σ * H ^ d) := by
      apply mul_le_mul hk _ (by positivity) (by positivity)
      exact mul_le_mul hl hd (by positivity) (by positivity)
    _ = H ^ θ := by rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, sub_add_cancel]

private theorem rosser_cost (R : ℕ) :
    ∃ J : ℕ, 3 ≤ J ∧ R + 1 ≤ J ∧
      ∀ᶠ k : ℕ in atTop, 3 * wholeRosserCost k R ≤ (1 + (k : ℝ)) ^ J := by
  obtain ⟨C, _, hbound⟩ := rosserWholeCost_dyadic R
  let j := (R + 1) ^ 2
  let J := max 3 (max (R + 1) (j + 1))
  refine ⟨J, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (⌈3 * C⌉₊ : ℕ)] with k hk
  have hc : 3 * C ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  calc
    _ ≤ 3 * (C * (1 + (k : ℝ)) ^ j) := mul_le_mul_of_nonneg_left (hbound k) (by norm_num)
    _ = 3 * C * (1 + (k : ℝ)) ^ j := by rw [mul_assoc]
    _ ≤ (1 + (k : ℝ)) * (1 + (k : ℝ)) ^ j :=
      mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
    _ = (1 + (k : ℝ)) ^ (j + 1) := (pow_succ' _ _).symm
    _ ≤ (1 + (k : ℝ)) ^ J :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
        ((le_max_right _ _).trans (le_max_right _ _))

/-- Uniform well-factorability, with a fixed polynomial cost and a
fixed divisor exponent, for every admissible choice of both seed weights. -/
theorem rosser_factorable {η σ d θ : ℝ} (hη : 0 < η) (hd : 0 < d) (hd' : d ≤ 1)
    (hgap : σ + d < θ) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ ((2 ^ k : ℕ) : ℝ) ^ η ≤ p ∧
        p ^ 2 ≤ dyadicFloorPower d k) →
      ∀ sL sU : ArithmeticFunction ℝ,
        (∀ n, dyadicFloorPower σ k < n → sL n = 0 ∧ sU n = 0) →
        (∀ n, |sL n| ≤ 1 ∧ |sU n| ≤ 1) →
      ∀ x : ℝ, 0 ≤ x → σ ≤ x → x ≤ θ → ∀ S : Finset ℕ,
        RealBilinearExpansion S (presievedLower sL sU
          (rosserArithmeticWeight Q (dyadicFloorPower d k) false)
          (rosserArithmeticWeight Q (dyadicFloorPower d k) true))
          (dyadicFloorPower x k) (dyadicFloorPower (θ - x) k) J ((1 + (k : ℝ)) ^ J) := by
  let R := ⌈1 / η⌉₊
  obtain ⟨J, hJ, hRJ, hcost⟩ := rosser_cost R
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hcost, rosser_budget hgap R,
    (dyadicFloorPower_tendsto hd).eventually_ge_atTop 2,
    dyadicCast_tendsto_atTop.eventually_ge_atTop (1 : ℝ)] with k hc hbudget hD hH
  intro Q hQ sL sU hs hb x hx hsx hxt S
  have hDN : dyadicFloorPower d k ≤ 2 ^ k := by
    have hpow := (Real.rpow_le_rpow_of_exponent_le hH hd').trans_eq (Real.rpow_one _)
    exact Nat.floor_le_of_le hpow
  have hPr (p : ℕ) (hp : p ∈ Q) :
      p.Prime ∧ ((2 ^ k : ℕ) : ℝ) ^ η ≤ p ∧ p ≤ 2 ^ k := by
    obtain ⟨hpr, hlo, hhi⟩ := hQ p hp
    exact ⟨hpr, hlo, (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans (hhi.trans hDN)⟩
  have hu : dyadicFloorPower σ k ≤ dyadicFloorPower x k :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH hsx)
  have hB : 1 ≤ dyadicFloorPower (θ - x) k :=
    Nat.le_floor (Real.one_le_rpow hH (sub_nonneg.mpr hxt))
  have he := presievedLower_real_expansion hη hD hDN (le_refl R) Q hPr
    (fun p hp => (hQ p hp).2.2) (hbudget x hx hxt) sL sU S hu hB
    (fun n hn => (hs n hn).1) (fun n hn => (hs n hn).2)
    (fun n => (hb n).1) (fun n => (hb n).2)
  exact (he.exponent_mono (Nat.succ_pos _) hRJ).cost_mono hc

open Finset

/-- The lower endpoint gives the sparse prime condition. At the upper
endpoint the square of each prime still fits the Rosser level. -/
theorem lowerQ_split {η : ℝ} {k p : ℕ} (hp : p ∈ lowerQ η k) :
    p.Prime ∧ ((2 ^ k : ℕ) : ℝ) ^ η ≤ p ∧ p ^ 2 ≤ lowerD k := by
  let H : ℝ := (2 ^ k : ℕ)
  have hH : 1 ≤ H := by
    unfold H
    exact_mod_cast (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ)) : 1 ≤ 2 ^ k)
  obtain ⟨hpm, hnot⟩ := mem_sdiff.mp hp
  obtain ⟨hr, hpr, hodd⟩ := mem_filter.mp hpm
  have hlo : dyadicFloorPower η k < p := by
    by_contra! h
    exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), hpr, hodd⟩)
  have hhi : p < ⌈H ^ (2501 / 10000 : ℝ)⌉₊ := by
    have hmax : p < ⌈H ^ (2501 / 10000 : ℝ)⌉₊ - 1 + 1 := mem_range.mp hr
    have := hpr.two_le
    omega
  refine ⟨hpr, ((Nat.floor_lt (by positivity : 0 ≤ H ^ η)).mp hlo).le, Nat.le_floor ?_⟩
  rw [Nat.cast_pow]
  calc
    _ ≤ (H ^ (2501 / 10000 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (Nat.lt_ceil.mp hhi).le _
    _ = H ^ ((2501 / 10000 : ℝ) * (2 : ℕ)) :=
      (Real.rpow_mul_natCast (zero_le_one.trans hH) _ 2).symm
    _ ≤ H ^ (5499 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)

/-- This coefficient bound holds at every modulus, including those not
coprime to 30. -/
theorem lowerW_bound {η : ℝ} {k : ℕ} {sL sU : ArithmeticFunction ℝ}
    (h : LowerBrun η k sL sU) {J : ℕ} (hJ : 2 ≤ J) (n : ℕ) :
    |lowerW η k sL sU n| ≤ (J + 1 : ℝ) * (n.divisors.card : ℝ) ^ J := by
  by_cases hn : n = 0
  · rw [hn, ArithmeticFunction.map_zero, abs_zero]
    positivity
  have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  have h3 : (3 : ℝ) ≤ J + 1 := by exact_mod_cast (by omega : 3 ≤ J + 1)
  have hb := (presievedRosser_abs_bounds sL sU _ _ (fun d => (h.bounded d).1)
    (fun d => (h.bounded d).2) (rosserArithmeticWeight_abs_le_one (lowerQ η k) (lowerD k) false)
    (rosserArithmeticWeight_abs_le_one (lowerQ η k) (lowerD k) true) n).1
  refine hb.trans (mul_le_mul h3 ?_ (by positivity) (by positivity))
  simpa using pow_le_pow_right₀ h1 (show 1 ≤ J by omega)

/-- One exponent works simultaneously for every small-prime sieve and
every requested cut. The expansion includes every odd modulus. -/
theorem lower_splittings {η : ℝ} (hη : 0 < η) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ sL sU : ArithmeticFunction ℝ,
      LowerBrun η k sL sU → ArtinSplittings J k (lowerW η k sL sU) := by
  obtain ⟨J, hJ, hfac⟩ := rosser_factorable (σ := 1 / 100000) (d := 5499 / 10000)
    (θ := 55 / 100) hη (by norm_num) (by norm_num) (by norm_num)
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hfac] with k hf
  intro sL sU h x hx hxt
  exact hf (lowerQ η k) (fun _ hp => lowerQ_split hp) sL sU
    (fun n hn => h.support n (fun h' => hn.not_ge h'.2)) h.bounded x
    (le_trans (by norm_num) hx) (le_trans (by norm_num) hx) hxt (artinOdd k)

open Goldbach.Dyadic2k.HighModulus (weightedError scale) in
/-- Dispersion with the preceding uniform factorization controls the
high-modulus contribution of every admissible lower weight. -/
theorem lower_high_error (hh : HighStatement) (hGRH : Goldbach.Dyadic2k.HighModulus.DirichletGRH)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ sL sU : ArithmeticFunction ℝ, LowerBrun η k sL sU →
      |weightedError (artinHigh k) (lowerW η k sL sU) (artinError (2 ^ k))| ≤ ε * scale k := by
  obtain ⟨J, hJ, hfac⟩ := lower_splittings hη
  obtain ⟨K, _, hK⟩ := hh hGRH J ε hε
  filter_upwards [hfac, eventually_ge_atTop K] with k hf hk
  intro sL sU h
  exact hK k hk _ ⟨fun r _ => lowerW_bound h (by omega) r, hf sL sU h⟩

end HBFixedSieve
