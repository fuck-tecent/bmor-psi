import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerDefs

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LowerWeights.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo
open Dyadic2k.RI.ForBaseTwo

/-!
Pointwise control for the lower sieve in the progression 53 modulo 120.
The Rosser support and convolution arguments adapt logtrusoul's
Dyadic2kLitRiNarrowStripSieve.RI.RosserDesign and TotientDensity (Apache-2.0).
-/

noncomputable section
namespace HBFixedSieve
open Dyadic2k.RI Filter Finset

variable {η : ℝ} {k : ℕ} {sL sU : ArithmeticFunction ℝ}

private theorem lower_disjoint (η : ℝ) (k : ℕ) : Disjoint (lowerP η k) (lowerQ η k) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h := (mem_sdiff.mp hp).1
  simp only [Nat.add_sub_cancel] at h
  exact (mem_sdiff.mp hq).2 h

private theorem lower_large_prime (η : ℝ) (k : ℕ) (p : ℕ) (hp : p ∈ lowerQ η k) :
    p.Prime ∧ Odd p := by
  have h := (mem_filter.mp (mem_sdiff.mp hp).1).2
  exact h

private theorem lower_large_support (η : ℝ) (k : ℕ) (t : Bool) :
    HasPrimeSupport (lowerQ η k) (rosserArithmeticWeight (lowerQ η k) (lowerD k) t) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (lower_large_prime η k) hn).2.2.2

private theorem lower_prime_coprime {z z₀ : ℕ} (hz : 5 ≤ z) {f : ArithmeticFunction ℝ}
    (h : HasPrimeSupport (largeRosserPrimes z z₀) f) {d : ℕ} (hd : f d ≠ 0) :
    Nat.Coprime 30 d := by
  have hd0 : d ≠ 0 := fun h0 => hd (by simp [h0])
  apply Nat.coprime_of_dvd
  intro p hp h30 hpd
  obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp (h d hd (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩))
  have hpodd := (mem_filter.mp hp₁).2.2
  have hpmem : p = 2 ∨ p = 3 ∨ p = 5 := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by decide, hp.dvd_mul, hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp (by decide), Nat.prime_dvd_prime_iff_eq hp (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by decide)] at h30
    exact h30
  exact hp₂ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpodd⟩)

private theorem lower_conv_zero {f g : ArithmeticFunction ℝ}
    (hf : ∀ a, f a ≠ 0 → Nat.Coprime 30 a) (hg : ∀ b, g b ≠ 0 → Nat.Coprime 30 b)
    {d : ℕ} (hd : ¬ Nat.Coprime 30 d) : (f * g) d = 0 := by
  rw [convolution_apply]
  apply sum_eq_zero
  intro a ha
  by_contra! hne
  have hc := (hf a (left_ne_zero_of_mul hne)).mul_right (hg _ (right_ne_zero_of_mul hne))
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1] at hc
  exact hd hc

theorem lowerW_coprime (hz : 5 ≤ dyadicFloorPower η k) (h : LowerBrun η k sL sU)
    {d : ℕ} (hd : lowerW η k sL sU d ≠ 0) : Nat.Coprime 30 d := by
  have hsL : ∀ n, sL n ≠ 0 → Nat.Coprime 30 n :=
    fun _ hn => lower_prime_coprime le_rfl h.primeL hn
  have hsU : ∀ n, sU n ≠ 0 → Nat.Coprime 30 n :=
    fun _ hn => lower_prime_coprime le_rfl h.primeU hn
  have hr (t : Bool) : ∀ n, rosserArithmeticWeight (lowerQ η k) (lowerD k) t n ≠ 0 →
      Nat.Coprime 30 n := fun _ hn => lower_prime_coprime hz (lower_large_support η k t) hn
  by_contra hnc
  apply hd
  rw [lowerW, presievedLower, sub_mul, add_apply, sub_apply, lower_conv_zero hsU (hr false) hnc,
    lower_conv_zero hsL (hr true) hnc, lower_conv_zero hsU (hr true) hnc, sub_zero, add_zero]

theorem lowerW_support (h : LowerBrun η k sL sU) {T : ℕ} (hT : lowerA k * lowerD k ≤ T)
    {d : ℕ} (hd : lowerW η k sL sU d ≠ 0) : Odd d ∧ d ≤ T := by
  have hr (t : Bool) (n : ℕ) (hn : ¬ (Odd n ∧ n ≤ lowerD k)) :
      rosserArithmeticWeight (lowerQ η k) (lowerD k) t n = 0 := by
    by_contra hne
    obtain ⟨_, hod, hlt, _⟩ := rosserArithmeticWeight_support _ _ _ (lower_large_prime η k) hne
    exact hn ⟨hod, hlt.le⟩
  by_contra hbad
  exact hd (presievedRosser_support sL sU _ _ hT (fun n hn => (h.support n hn).1)
    (fun n hn => (h.support n hn).2) (hr false) (hr true) d hbad).1

theorem lowerW_pointwise (h : LowerBrun η k sL sU) (hD : 1 < lowerD k)
    (hlev : ((2 ^ k : ℕ) : ℝ) ^ (2501 / 10000 : ℝ) ≤ (lowerD k : ℝ))
    {m : ℕ} (hm : m ≠ 0) :
    divisorSum (lowerW η k sL sU) m ≤ sieveSetIndicator (lowerP η k ∪ lowerQ η k) m := by
  have hprime (p : ℕ) (hp : p ∈ lowerQ η k) := (lower_large_prime η k p hp).1
  have hlt (p : ℕ) (hp : p ∈ lowerQ η k) : p < lowerD k := by
    have hpz := mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
    have hp2 := (hprime p hp).two_le
    have hb := Nat.ceil_le.mpr hlev
    omega
  have hw := rosser_divisor_sum_sandwich _ _ hm hprime hlt hD
  exact (presievedRosser_pointwise (lower_disjoint η k) sL sU _ _ h.primeL h.primeU
    (lower_large_support η k false) (lower_large_support η k true) hm (h.pointwise m hm) hw).1

private theorem progression_factor_gt_five {n q : ℕ} (hn : n % 120 = 53)
    (hprime : q.Prime) (hq : q ∣ (n - 1) / 4) : 5 < q := by
  by_contra! hle
  interval_cases q <;> norm_num at hprime <;> omega

theorem lowerSet_of_avoid {n : ℕ} (hn : n < 2 ^ k) (hp : n.Prime) (hr : n % 120 = 53)
    (h : ∀ p ∈ lowerP η k ∪ lowerQ η k, ¬p ∣ n - 1) : n ∈ lowerSet (2 ^ k) := by
  classical
  refine mem_filter.mpr ⟨mem_range.mpr hn, hp, hr, ?_⟩
  intro q hq hdiv
  have hq5 := progression_factor_gt_five hr hq hdiv
  have hodd := hq.odd_of_ne_two (by omega)
  by_contra! hlt
  have hceil := Nat.lt_ceil.mpr hlt
  have hmem : q ∈ lowerP η k ∪ lowerQ η k := by
    by_cases hsmall : q ≤ dyadicFloorPower η k
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hq, hodd⟩, ?_⟩
      intro hbad
      have := mem_range.mp (mem_filter.mp hbad).1
      omega
    · apply mem_union_right
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hq, hodd⟩, ?_⟩
      intro hbad
      have := mem_range.mp (mem_filter.mp hbad).1
      omega
  exact h q hmem (hdiv.trans (Nat.div_dvd_of_dvd (by omega : 4 ∣ n - 1)))

end HBFixedSieve
