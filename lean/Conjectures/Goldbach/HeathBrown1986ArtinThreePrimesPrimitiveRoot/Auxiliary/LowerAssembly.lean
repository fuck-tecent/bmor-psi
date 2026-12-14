import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerWeights
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.HighDefs

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LowerAssembly.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo
open Dyadic2k.RI.ForBaseTwo

/-!
Expansion of the lower sieve on a fixed arithmetic progression. The sieve
acts on n minus one. Its supported moduli are coprime to thirty, so the
factor four and the two excluded odd primes never enter its main term.
-/

noncomputable section
namespace HBFixedSieve
open Dyadic2k.RI Goldbach.Dyadic2k.HighModulus Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

def lowerT (k : ℕ) : ℕ := dyadicFloorPower (55 / 100) k

theorem lower_level (k : ℕ) : lowerA k * lowerD k ≤ lowerT k := by
  let H : ℝ := (2 ^ k : ℕ)
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by decide))
  apply (Nat.le_floor_iff (by positivity)).mpr
  change (↑(⌊H ^ (1 / 100000 : ℝ)⌋₊ * ⌊H ^ (5499 / 10000 : ℝ)⌋₊) : ℝ) ≤ H ^ (55 / 100 : ℝ)
  rw [Nat.cast_mul]
  calc
    _ ≤ H ^ (1 / 100000 : ℝ) * H ^ (5499 / 10000 : ℝ) :=
      mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by positivity : 0 < H)]
      exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)

private def lowerAP (H : ℕ) := (Ico 1 H).filter (fun n => n % 120 = 53)

private def lowerSum (H : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ lowerAP H, vonMangoldt n * divisorSum w (n - 1)

private theorem lower_divisorSum {T : ℕ} (w : ArithmeticFunction ℝ)
    (hsupp : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ T) {n : ℕ} (hn : n % 120 = 53) :
    divisorSum w (n - 1) = ∑ d ∈ oddModuli T with n % d = 1 % d, w d := by
  have hn1 : 1 < n := by omega
  have hiff (d : ℕ) : d ∣ n - 1 ↔ n % d = 1 % d := by
    rw [← Nat.modEq_iff_dvd' hn1.le]
    exact eq_comm
  apply sum_congr_of_eq_on_inter
  · intro d hd hnot
    by_contra hne
    obtain ⟨ho, hl⟩ := hsupp d hne
    have hd0 := Nat.pos_of_mem_divisors hd
    exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, hl⟩, ho⟩,
      (hiff d).mp (Nat.dvd_of_mem_divisors hd)⟩)
  · intro d hd hnot
    exact False.elim (hnot (Nat.mem_divisors.mpr ⟨(hiff d).mpr (mem_filter.mp hd).2, by omega⟩))
  · exact fun _ _ _ => rfl

private theorem lower_expansion (H T : ℕ) (w : ArithmeticFunction ℝ)
    (hsupp : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ T) :
    lowerSum H w = (H : ℝ) / 32 * oddTotientMass T w +
      weightedError (oddModuli T) w (artinError H) := by
  calc
    _ = ∑ n ∈ lowerAP H, ∑ d ∈ oddModuli T,
          w d * (if n % d = 1 % d then vonMangoldt n else 0) := by
      apply sum_congr rfl
      intro n hn
      rw [lower_divisorSum w hsupp (mem_filter.mp hn).2, mul_comm, sum_filter, sum_mul]
      apply sum_congr rfl
      intro d _
      split <;> simp
    _ = ∑ d ∈ oddModuli T, w d *
          (∑ n ∈ Ico 1 H with n % 120 = 53 ∧ n % d = 1 % d, vonMangoldt n) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← mul_sum, ← sum_filter, lowerAP, filter_filter]
    _ = _ := by
      unfold oddTotientMass weightedError
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      unfold artinError
      rw [← div_div]
      ring

private theorem lower_split_error (k : ℕ) (w : ArithmeticFunction ℝ)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime 30 d) :
    weightedError (oddModuli (lowerT k)) w (artinError (2 ^ k)) =
      weightedError (artinLow k) w (artinError (2 ^ k)) +
      weightedError (artinHigh k) w (artinError (2 ^ k)) := by
  have hlow : lowCutoff k ≤ lowerT k := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le _ (by norm_num)
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by decide))
  have hh (d : ℕ) : d ∈ artinHigh k ↔
      (lowCutoff k < d ∧ d ≤ lowerT k) ∧ Odd d ∧ Nat.Coprime 30 d := by
    simp only [artinHigh, artinOdd, oddInterval, lowCutoff, lowerT, dyadicFloorPower,
      mem_filter, mem_Ioc, and_assoc]
  have hl (d : ℕ) : d ∈ artinLow k ↔ (0 < d ∧ d ≤ lowCutoff k) ∧ Nat.Coprime 30 d := by
    simp only [artinLow, mem_filter, mem_Ioc]
  have hdis : Disjoint (artinLow k) (artinHigh k) := by
    exact disjoint_left.mpr (fun d hd hd' => (not_lt_of_ge ((hl d).mp hd).1.2) ((hh d).mp hd').1.1)
  have hun (d : ℕ) : d ∈ artinLow k ∪ artinHigh k ↔
      d ∈ oddModuli (lowerT k) ∧ Nat.Coprime 30 d := by
    rw [mem_union, hl, hh, oddModuli, mem_filter, mem_Icc]
    constructor
    · rintro (⟨⟨hd0, hd⟩, hcop⟩ | ⟨⟨hd0, hd⟩, ho, hcop⟩)
      · exact ⟨⟨⟨hd0, hd.trans hlow⟩, Nat.coprime_two_left.mp
          (hcop.of_dvd_left (by decide : 2 ∣ 30))⟩, hcop⟩
      · exact ⟨⟨⟨by omega, hd⟩, ho⟩, hcop⟩
    · rintro ⟨⟨⟨hd0, hd⟩, ho⟩, hcop⟩
      rcases le_or_gt d (lowCutoff k) with h|h
      · exact Or.inl ⟨⟨hd0, h⟩, hcop⟩
      · exact Or.inr ⟨⟨h, hd⟩, ho, hcop⟩
  unfold weightedError
  rw [← sum_union hdis]
  symm
  refine sum_subset (fun d hd => ((hun d).mp hd).1) ?_
  intro d hd hnot
  have hw : w d = 0 := by
    by_contra hne
    exact hnot ((hun d).mpr ⟨hd, hc d hne⟩)
  rw [hw, zero_mul]

private theorem lower_sum_le {η : ℝ} {k : ℕ} {sL sU : ArithmeticFunction ℝ}
    (h : LowerBrun η k sL sU) (hD : 1 < lowerD k)
    (hlev : ((2 ^ k : ℕ) : ℝ) ^ (2501 / 10000 : ℝ) ≤ (lowerD k : ℝ)) :
    lowerSum (2 ^ k) (lowerW η k sL sU) ≤
      ((lowerSet (2 ^ k)).card : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) +
      ∑ n ∈ Ico 1 (2 ^ k) with ¬n.Prime, vonMangoldt n := by
  classical
  let H : ℕ := 2 ^ k
  have hlog : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg H
  calc
    _ ≤ ∑ n ∈ lowerAP H, ((if n ∈ lowerSet H then Real.log H else 0) +
          (if ¬n.Prime then vonMangoldt n else 0)) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn, hr⟩ := mem_filter.mp hn
      obtain ⟨hn0, hnH⟩ := mem_Ico.mp hn
      have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      refine le_trans (mul_le_mul_of_nonneg_left
        (lowerW_pointwise h hD hlev (m := n - 1) (by omega)) hv) ?_
      unfold sieveSetIndicator
      split
      · rename_i havoid
        rw [mul_one]
        by_cases hp : n.Prime
        · have hmem := lowerSet_of_avoid hnH hp hr havoid
          rw [ite_eq_left hmem, ite_eq_right (not_not.mpr hp), add_zero]
          exact vonMangoldt_le_log.trans (Real.log_le_log
            (by exact_mod_cast (show 0 < n from hn0)) (by exact_mod_cast hnH.le))
        · rw [ite_eq_left hp]
          exact le_add_of_nonneg_left (by split <;> positivity)
      · rw [mul_zero]
        exact add_nonneg (by split <;> positivity) (by split <;> positivity)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      apply add_le_add
      · have hsub : (lowerAP H).filter (fun n => n ∈ lowerSet H) ⊆ lowerSet H :=
          fun _ hn => (mem_filter.mp hn).2
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hlog
      · apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
        · exact fun _ _ _ => vonMangoldt_nonneg

theorem lower_sieve_ineq {η : ℝ} {k : ℕ} {sL sU : ArithmeticFunction ℝ}
    (h : LowerBrun η k sL sU) (hz : 5 ≤ dyadicFloorPower η k) (hD : 1 < lowerD k)
    (hlev : ((2 ^ k : ℕ) : ℝ) ^ (2501 / 10000 : ℝ) ≤ (lowerD k : ℝ)) :
    ((2 ^ k : ℕ) : ℝ) / 32 * oddTotientMass (lowerT k) (lowerW η k sL sU) +
      (weightedError (artinLow k) (lowerW η k sL sU) (artinError (2 ^ k)) +
      weightedError (artinHigh k) (lowerW η k sL sU) (artinError (2 ^ k))) ≤
      ((lowerSet (2 ^ k)).card : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) +
      ∑ n ∈ Ico 1 (2 ^ k) with ¬n.Prime, vonMangoldt n := by
  have hu := lower_sum_le h hD hlev
  rw [lower_expansion _ _ _ (fun d hd => lowerW_support h (lower_level k) hd),
    lower_split_error k _ (fun _ hd => lowerW_coprime hz h hd)] at hu
  exact hu

end HBFixedSieve
