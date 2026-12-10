import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P003
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P004

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Sieve.
Source SHA256 a42843e22728a20898503d3a67cad4d72d6177ed169a7c39d140b9180c801312; Git blob 7224fea7c4fd247cfd08a2a348050ad20de6bc28.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Rough numbers in an interval (for the bound (I.10.5) of the fixed-shift paper)

The integers of `(a, b]` with no prime factor up to `z` number at most
`1 + 2 (b - a) / log z + z^8 (1 + 4 log z)^4`.  This is the Selberg upper bound
`KcMult.sift_bound` with the sifting level `y = ⌊z⌋`.
-/

namespace KcShiftTII
namespace C2Red

open Finset

lemma coprime_primorial_of_rough {y m : ℕ} (hm : y < m.minFac) :
    Nat.Coprime (primorial y) m := by
  rw [Nat.coprime_comm, Nat.Coprime, ← Nat.coprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro p hp hpm hpy
  have h1 : p ≤ y := (hp.dvd_primorial_iff).mp hpy
  have h2 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
  omega

/-- The rough-number count. -/
theorem rough_count_le (a b : ℕ) (z : ℝ) (hz : 2 ≤ z) (hab : a ≤ b) :
    ((((Finset.Ioc a b).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      1 + 2 * ((b : ℝ) - (a : ℝ)) / Real.log z + z ^ 8 * (1 + 4 * Real.log z) ^ 4 := by
  set y := ⌊z⌋₊ with hy
  have hy2 : 2 ≤ y := Nat.le_floor (by exact_mod_cast hz)
  have hyz : (y : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hzy : z < (y : ℝ) + 1 := Nat.lt_floor_add_one z
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
  set S := (Finset.Ioc a (a + (b - a))).filter (fun x => (primorial y).Coprime x) with hS
  have hsub : (Finset.Ioc a b).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)) ⊆ insert 1 S := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases hm.2 with h1 | h2
    · rw [h1]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [hS, Finset.mem_filter, Nat.add_sub_cancel' hab]
      refine ⟨hm.1, coprime_primorial_of_rough ?_⟩
      have : (y : ℝ) < (m.minFac : ℝ) := lt_of_le_of_lt hyz h2
      exact_mod_cast this
  have hcard : (((Finset.Ioc a b).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).card : ℝ) ≤
      1 + (S.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le 1 S
    have : ((Finset.Ioc a b).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).card ≤ 1 + S.card := by
      omega
    exact_mod_cast this
  have hsift := KcMult.sift_bound a (b - a) y hy2
  rw [← hS] at hsift
  have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by push_cast [Nat.cast_sub hab]; ring
  rw [hba] at hsift
  have hba0 : 0 ≤ (b : ℝ) - (a : ℝ) := by rw [← hba]; exact Nat.cast_nonneg _
  have hlog1 : Real.log z ≤ Real.log ((y : ℝ) + 1) := Real.log_le_log hzpos hzy.le
  have hA : 2 * ((b : ℝ) - (a : ℝ)) / Real.log ((y : ℝ) + 1) ≤
      2 * ((b : ℝ) - (a : ℝ)) / Real.log z :=
    div_le_div_of_nonneg_left (by linarith) hlogz hlog1
  have hy4 : ((y ^ 4 : ℕ) : ℝ) = (y : ℝ) ^ 4 := by push_cast; ring
  have hlogy : Real.log ((y : ℝ) ^ 4) = 4 * Real.log (y : ℝ) := by
    rw [Real.log_pow]; push_cast; ring
  have hlogy0 : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg hy1
  have hlogyz : Real.log (y : ℝ) ≤ Real.log z := Real.log_le_log (by linarith) hyz
  have hB : ((y ^ 4 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 4 : ℕ) : ℝ)) ^ 4 ≤
      z ^ 8 * (1 + 4 * Real.log z) ^ 4 := by
    rw [hy4, hlogy]
    have h1 : ((y : ℝ) ^ 4) ^ 2 ≤ z ^ 8 := by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) hyz 8
    have h2 : (1 + 4 * Real.log (y : ℝ)) ^ 4 ≤ (1 + 4 * Real.log z) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

end C2Red
end KcShiftTII

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Mert.
Source SHA256 d098f74a884f80ef95971a7daaec1f6d8cddd62efbd0b993f4550acc38fd0a9d; Git blob 55c71c56055d56dc8bd09b97582a483a90ced143.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-!
# `Σ_(p ≤ z) 1/(p - 1) ≤ log log z + O(1)` (from Mertens' theorem on main)
-/

namespace KcShiftP71.TypeI

open Finset

theorem sum_inv_mul_pred_le (K : ℕ) :
    ∑ n ∈ Icc 2 K, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  have key : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Icc 2 K, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (K : ℝ) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), ih]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring]
      push_cast
      field_simp
      ring
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · subst h0; simp
  · rw [key K hK]
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

/-- `Σ_(p ≤ z) 1/(p - 1) ≤ log log z + C`. -/
theorem sum_prime_inv_pred_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 2 ≤ z →
    ∑ p ∈ (Icc 1 (Nat.floor z)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
      Real.log (Real.log z) + C := by
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨|C| + 1, by positivity, fun z hz => ?_⟩
  have h1 := hC z hz
  have hset : (Icc 1 (Nat.floor z)).filter Nat.Prime = (Ioc 0 (Nat.floor z)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
  rw [hset]
  have hsplit : ∀ p ∈ (Ioc 0 (Nat.floor z)).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h2 : ∑ p ∈ (Ioc 0 (Nat.floor z)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    refine le_trans ?_ (sum_inv_mul_pred_le (Nat.floor z))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.two_le, hp.1.2⟩
    · intro n hn _
      rw [Finset.mem_Icc] at hn
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
      have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      positivity
  have h3 := (abs_le.mp h1).2
  have h4 : C ≤ |C| := le_abs_self C
  linarith

end KcShiftP71.TypeI

end SourcePart002

