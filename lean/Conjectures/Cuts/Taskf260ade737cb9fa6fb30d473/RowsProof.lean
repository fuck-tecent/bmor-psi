import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BaseProofs
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows

open scoped BigOperators
noncomputable section

namespace F260
namespace RowSieve
open Finset PackedWord HistSieve

theorem nz32_scalar {v : ℕ} (hv : v < 2 ^ 32) (hpop : pop32Scalar v ≤ 1) :
    v ≤ 2 ^ 31 ∧ ((v + 0x7fffffff) >>> 31) &&& 1 = pop32Scalar v := by
  rw [pop32Scalar_eq_card hv] at hpop ⊢
  set S := (range 32).filter (fun j => v.testBit j)
  by_cases hv0 : v = 0
  · subst hv0
    have hS : S = ∅ := by ext j; simp [S]
    rw [hS, Finset.card_empty]
    refine ⟨by norm_num, ?_⟩
    rw [Nat.zero_add, Nat.shiftRight_eq_div_pow, show (1 : ℕ) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  · have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hv0; apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.zero_testBit]
      by_cases ht : t < 32
      · by_contra hbt
        have hmem : t ∈ S := mem_filter.mpr ⟨mem_range.mpr ht, by cases h : v.testBit t <;> simp_all⟩
        rw [hempty] at hmem; exact Finset.notMem_empty t hmem
      · exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have hcard : S.card = 1 := le_antisymm hpop (Finset.card_pos.mpr hne)
    obtain ⟨j0, hSj⟩ := Finset.card_eq_one.mp hcard
    have hj0_mem : j0 ∈ S := by rw [hSj]; exact Finset.mem_singleton_self j0
    have hj0_lt : j0 < 32 := (mem_range.mp (mem_filter.mp hj0_mem).1)
    have hv_eq : v = 2 ^ j0 := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_two_pow]
      by_cases htj : t = j0
      · subst htj; rw [decide_eq_true rfl]; exact (mem_filter.mp hj0_mem).2
      · rw [decide_eq_false (Ne.symm htj)]
        by_cases ht : t < 32
        · by_contra hbt
          have hmem : t ∈ S := mem_filter.mpr ⟨mem_range.mpr ht, by cases h : v.testBit t <;> simp_all⟩
          rw [hSj, Finset.mem_singleton] at hmem; exact htj hmem
        · exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have hpow_le : 2 ^ j0 ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_pos : 1 ≤ 2 ^ j0 := Nat.one_le_two_pow
    rw [hv_eq, hcard]
    refine ⟨hpow_le, ?_⟩
    rw [Nat.shiftRight_eq_div_pow, show (0x7fffffff : ℕ) = 2 ^ 31 - 1 by decide]
    have hdiv : (2 ^ j0 + (2 ^ 31 - 1)) / 2 ^ 31 = 1 := by omega
    rw [hdiv, show (1 : ℕ) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; norm_num
theorem cntW9_le_one_of_q17 {q l e a : ℕ} (hq : 17 ≤ q) (hodd : Odd q) (hw : e - l ≤ 32) :
    cntW9 q l e a ≤ 1 := by
  unfold cntW9
  refine Finset.card_le_one.mpr fun m1 hm1 m2 hm2 => ?_
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hodd
  have hcop2q : Nat.Coprime 2 q := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  by_contra hne
  have hcontra : ∀ x y, x ∈ (Ioc l e).filter (fun m => m.Coprime W9 ∧ m % q = a) →
      y ∈ (Ioc l e).filter (fun m => m.Coprime W9 ∧ m % q = a) → x < y → False := by
    intro x y hx hy hlt
    rw [mem_filter, mem_Ioc] at hx hy
    have hodd1 : x % 2 = 1 := by
      have h2 : x.Coprime 2 := hx.2.1.coprime_dvd_right (by unfold W9; norm_num : 2 ∣ W9)
      have : ¬ 2 ∣ x := fun hd => by have := Nat.dvd_gcd hd (dvd_refl 2); rw [h2] at this; omega
      omega
    have hodd2 : y % 2 = 1 := by
      have h2 : y.Coprime 2 := hy.2.1.coprime_dvd_right (by unfold W9; norm_num : 2 ∣ W9)
      have : ¬ 2 ∣ y := fun hd => by have := Nat.dvd_gcd hd (dvd_refl 2); rw [h2] at this; omega
      omega
    have hdiff : y = x + (y - x) := by omega
    have hd2 : 2 ∣ (y - x) := by omega
    have hdq : q ∣ (y - x) := by
      have h1 : y % q = x % q := hy.2.2.trans hx.2.2.symm
      have h2 : (x + (y - x)) % q = x % q := hdiff ▸ h1
      have h3 : (x % q + (y - x) % q) % q = x % q := by rwa [Nat.add_mod] at h2
      have hx_q : x % q < q := Nat.mod_lt _ (by omega)
      have hdx_q : (y - x) % q < q := Nat.mod_lt _ (by omega)
      have hsplit : (x % q + (y - x) % q) % q =
          if x % q + (y - x) % q < q then x % q + (y - x) % q else x % q + (y - x) % q - q := by
        split_ifs with hs
        · exact Nat.mod_eq_of_lt hs
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsplit] at h3
      exact Nat.dvd_of_mod_eq_zero (by split_ifs at h3 <;> omega)
    have hd2q : 2 * q ∣ (y - x) := hcop2q.mul_dvd_of_dvd_of_dvd hd2 hdq
    have hle2q : 2 * q ≤ y - x := Nat.le_of_dvd (by omega) hd2q
    have hm_lt : y - x < e - l := by omega
    omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hcontra m1 m2 hm1 hm2 hlt
  · exact hcontra m2 m1 hm2 hm1 hlt

theorem nz32_word {g c : ℕ → ℕ} (hg : ∀ j < 4 * NROW, g j < 2 ^ 32)
    (hc : ∀ j < 4 * NROW, pop32Scalar (g j) = c j) (hc1 : ∀ j < 4 * NROW, c j ≤ 1) :
    (((word (2 ^ 32) (4 * NROW) g + (ones32 * 0x7fffffff)) >>> 31) &&& ones32) =
      word (2 ^ 32) (4 * NROW) c := by
  have h1 : ones32 * 0x7fffffff = word (2 ^ 32) (4 * NROW) (fun _ => 0x7fffffff) := ones32_mul_word 0x7fffffff
  have hle : ∀ j < 4 * NROW, g j ≤ 2 ^ 31 ∧ ((g j + 0x7fffffff) >>> 31) &&& 1 = c j := fun j hj => by
    have hnz := nz32_scalar (hg j hj) (by rw [hc j hj]; exact hc1 j hj)
    exact ⟨hnz.1, hnz.2.trans (hc j hj)⟩
  have hsum_lt : ∀ j < 4 * NROW, g j + 0x7fffffff < 2 ^ 32 := fun j hj => by
    have := (hle j hj).1; omega
  rw [h1, word_add, ones32_eq]
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases ht : t < 32 * (4 * NROW)
  · set j := t / 32; set u := t % 32
    have hj : j < 4 * NROW := by omega
    have hu : u < 32 := Nat.mod_lt t (by decide)
    rw [← Nat.div_add_mod t 32, word_testBit (fun _ _ => (by decide : 1 < 2 ^ 32)) hj hu,
      word_testBit (fun k hk => (hc1 k hk).trans_lt (by decide)) hj hu]
    by_cases hu0 : u = 0
    · have htm : t % 32 = 0 := hu0
      have htd : t / 32 = j := rfl
      rw [hu0, htm, htd, show (1 : ℕ).testBit 0 = true by decide, Bool.and_true, Nat.add_zero,
        Nat.add_comm 31 (32 * j), word_testBit hsum_lt hj (by decide)]
      have hbit := congrArg (fun z : ℕ => z.testBit 0) (hle j hj).2
      simpa [Nat.testBit_and, Nat.testBit_shiftRight] using hbit
    · have h1f : (1 : ℕ).testBit u = false := Nat.testBit_lt_two_pow ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hcf : (c j).testBit u = false := Nat.testBit_lt_two_pow (((hc1 j hj).trans_lt (by decide : 1 < 2 ^ 1)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1f, Bool.and_false, hcf]
  · rw [high_word _ (fun _ _ => (by decide : 1 < 2 ^ 32)) (by unfold NROW at *; omega), Bool.and_false,
      high_word _ (fun k hk => (hc1 k hk).trans_lt (by decide)) (by unfold NROW at *; omega)]
theorem lane32_bad_zero {S M B badM : ℕ} (hS : 128 ≤ S) (hB : B < 2 ^ 32) (hbad_lt : badM < 2 ^ 32)
    (hbad_iff : ∀ v ≤ B, v &&& badM = 0 → v ≤ 1)
    {d0 d1 d2 d3 : ℕ → ℕ}
    (hd : ∀ q < M, d0 q ≤ B ∧ d1 q ≤ B ∧ d2 q ≤ B ∧ d3 q ≤ B)
    (hz : (word (2 ^ S) M (fun q => d0 q + d1 q * 2 ^ 32 + d2 q * 2 ^ 64 + d3 q * 2 ^ 96) &&&
      repW S M (badM + (badM <<< 32) + (badM <<< 64) + (badM <<< 96))) = 0) :
    ∀ q < M, d0 q ≤ 1 ∧ d1 q ≤ 1 ∧ d2 q ≤ 1 ∧ d3 q ≤ 1 := by
  have hSpos : 0 < S := by omega
  have hfl : ∀ q < M, d0 q + d1 q * 2 ^ 32 + d2 q * 2 ^ 64 + d3 q * 2 ^ 96 < 2 ^ S := fun q hq => by
    have := hd q hq
    have h128 : d0 q + d1 q * 2 ^ 32 + d2 q * 2 ^ 64 + d3 q * 2 ^ 96 < 2 ^ 128 := by omega
    exact h128.trans_le (Nat.pow_le_pow_right (by decide) hS)
  have hml : badM + (badM <<< 32) + (badM <<< 64) + (badM <<< 96) < 2 ^ S := by
    simp only [Nat.shiftLeft_eq]
    have h128 : badM + badM * 2 ^ 32 + badM * 2 ^ 64 + badM * 2 ^ 96 < 2 ^ 128 := by omega
    exact h128.trans_le (Nat.pow_le_pow_right (by decide) hS)
  rw [repW_eq S M _ hSpos, word_and_zero_iff hfl (fun _ _ => hml)] at hz
  intro q hq
  have hzq := hz q hq
  simp only [Nat.shiftLeft_eq] at hzq
  have hw4 : ∀ (a0 a1 a2 a3 : ℕ), a0 + a1 * 2 ^ 32 + a2 * 2 ^ 64 + a3 * 2 ^ 96 =
      word (2 ^ 32) 4 (fun k => if k = 0 then a0 else if k = 1 then a1 else if k = 2 then a2 else a3) := fun a0 a1 a2 a3 => by
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceEqDiff, ↓reduceIte]; ring
  rw [hw4, hw4, word_and_zero_iff (fun k _ => by have := hd q hq; split_ifs <;> omega) (fun _ _ => by split_ifs <;> exact hbad_lt)] at hzq
  have h0 := hzq 0 (by decide); simp only [↓reduceIte] at h0
  have h1 := hzq 1 (by decide); simp only [OfNat.one_ne_ofNat, ↓reduceIte] at h1
  have h2 := hzq 2 (by decide); simp only [Nat.reduceEqDiff, ↓reduceIte] at h2
  have h3 := hzq 3 (by decide); simp only [Nat.reduceEqDiff, ↓reduceIte] at h3
  have hdq := hd q hq
  exact ⟨hbad_iff _ hdq.1 h0, hbad_iff _ hdq.2.1 h1, hbad_iff _ hdq.2.2.1 h2, hbad_iff _ hdq.2.2.2 h3⟩

theorem word_nibHi3_zero {S M : ℕ} (hS : 16 ≤ S) {f0 f1 f2 f3 : ℕ → ℕ}
    (hf : ∀ i < M, f0 i < 8 ∧ f1 i < 8 ∧ f2 i < 8 ∧ f3 i < 8) :
    (word (2 ^ S) M (pack4Fn 4 f0 f1 f2 f3) &&& nibHi3 S M) = 0 := by
  have hSpos : 0 < S := by omega
  have hfv : ∀ i < M, pack4Fn 4 f0 f1 f2 f3 i < 2 ^ S := fun i hi =>
    (by have := hf i hi; unfold pack4Fn; omega : _ < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) hS)
  have hmv : (0x8888 : ℕ) < 2 ^ S := (by decide : 0x8888 < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) hS)
  unfold nibHi3; rw [repW_eq S M 0x8888 hSpos, word_and_zero_iff hfv (fun _ _ => hmv)]
  intro i hi; have h := hf i hi
  have hb : ∀ u < 8, u &&& 8 = 0 := fun u hu => by interval_cases u <;> decide
  have h4 := (nib4_and_mask (by decide : 8 < 16) (h.1.trans (by decide)) (h.2.1.trans (by decide))
    (h.2.2.1.trans (by decide)) (h.2.2.2.trans (by decide))).mpr ⟨hb _ h.1, hb _ h.2.1, hb _ h.2.2.1, hb _ h.2.2.2⟩
  simpa [pack4Fn] using h4
theorem word_nibBad1_zero {S M : ℕ} (hS : 16 ≤ S) {f0 f1 f2 f3 : ℕ → ℕ}
    (hf : ∀ i < M, f0 i ≤ 1 ∧ f1 i ≤ 1 ∧ f2 i ≤ 1 ∧ f3 i ≤ 1) :
    (word (2 ^ S) M (pack4Fn 4 f0 f1 f2 f3) &&& nibBad S M 1) = 0 := by
  have hSpos : 0 < S := by omega
  have hfv : ∀ i < M, pack4Fn 4 f0 f1 f2 f3 i < 2 ^ S := fun i hi =>
    (by have := hf i hi; unfold pack4Fn; omega : _ < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) hS)
  have hmv : (0xeeee : ℕ) < 2 ^ S := (by decide : 0xeeee < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) hS)
  unfold nibBad; simp only [↓reduceIte]
  rw [repW_eq S M 0xeeee hSpos, word_and_zero_iff hfv (fun _ _ => hmv)]
  intro i hi; have h := hf i hi
  have hb : ∀ u ≤ 1, u &&& 14 = 0 := fun u hu => by interval_cases u <;> decide
  have h4 := (nib4_and_mask (by decide : 14 < 16) (by omega) (by omega) (by omega) (by omega)).mpr
    ⟨hb _ h.1, hb _ h.2.1, hb _ h.2.2.1, hb _ h.2.2.2⟩
  simpa [pack4Fn] using h4

theorem lane32_bad_zero_garb {S M B badM : ℕ} (hS : 128 ≤ S) (hB : B < 2 ^ 32) (hbad_lt : badM < 2 ^ 32)
    (hbad_iff : ∀ v ≤ B, v &&& badM = 0 → v ≤ 1)
    {d0 d1 d2 d3 G : ℕ → ℕ}
    (hd : ∀ q < M, d0 q ≤ B ∧ d1 q ≤ B ∧ d2 q ≤ B ∧ d3 q ≤ B)
    (hG : ∀ q < M, d0 q + d1 q * 2 ^ 32 + d2 q * 2 ^ 64 + d3 q * 2 ^ 96 + G q * 2 ^ 128 < 2 ^ S)
    (hz : (word (2 ^ S) M (fun q => d0 q + d1 q * 2 ^ 32 + d2 q * 2 ^ 64 + d3 q * 2 ^ 96 + G q * 2 ^ 128) &&&
      repW S M (badM + (badM <<< 32) + (badM <<< 64) + (badM <<< 96))) = 0) :
    ∀ q < M, d0 q ≤ 1 ∧ d1 q ≤ 1 ∧ d2 q ≤ 1 ∧ d3 q ≤ 1 := by
  have hSpos : 0 < S := by omega
  have hm128 : badM + (badM <<< 32) + (badM <<< 64) + (badM <<< 96) < 2 ^ 128 := by
    simp only [Nat.shiftLeft_eq]; omega
  have hmS : badM + (badM <<< 32) + (badM <<< 64) + (badM <<< 96) < 2 ^ S :=
    hm128.trans_le (Nat.pow_le_pow_right (by decide) hS)
  have hL128 : ∀ q < M, d0 q + d1 q * 2 ^ 32 + d2 q * 2 ^ 64 + d3 q * 2 ^ 96 < 2 ^ 128 := fun q hq => by
    have := hd q hq; omega
  have hLS : ∀ q < M, d0 q + d1 q * 2 ^ 32 + d2 q * 2 ^ 64 + d3 q * 2 ^ 96 < 2 ^ S := fun q hq =>
    (hL128 q hq).trans_le (Nat.pow_le_pow_right (by decide) hS)
  have heq : (word (2 ^ S) M (fun q => d0 q + d1 q * 2 ^ 32 + d2 q * 2 ^ 64 + d3 q * 2 ^ 96) &&&
      repW S M (badM + (badM <<< 32) + (badM <<< 64) + (badM <<< 96))) = 0 := by
    rw [repW_eq S M _ hSpos, word_and _ _ hLS (fun _ _ => hmS)]
    rw [repW_eq S M _ hSpos, word_and _ _ hG (fun _ _ => hmS)] at hz
    rw [← hz]
    exact word_congr fun q hq => (add_high128_and (hL128 q hq) hm128).symm
  exact lane32_bad_zero hS hB hbad_lt hbad_iff hd heq
theorem rechunk2_W128 {Q : ℕ → ℕ} (hQ : ∀ i < NROW, Q i < 2 ^ 98) :
    W128 Q = word (2 ^ 256) (NROW / 2) (fun q => Q (2 * q) + Q (2 * q + 1) * 2 ^ 128) ∧
    ∀ q < NROW / 2, Q (2 * q) + Q (2 * q + 1) * 2 ^ 128 < 2 ^ 226 := by
  have hQ128 : ∀ i < 2 * (NROW / 2), Q i < 2 ^ 128 := fun i hi =>
    (hQ i (by unfold NROW at *; omega)).trans (by decide)
  refine ⟨?_, fun q hq => by
    have h0 := hQ (2 * q) (by unfold NROW at *; omega)
    have h1 := hQ (2 * q + 1) (by unfold NROW at *; omega)
    omega⟩
  unfold W128
  rw [show NROW = 2 * (NROW / 2) by decide,
    ← word_rechunk (w := 128) (k := 2) (M := NROW / 2) (by decide) (by decide) Q hQ128]
  refine word_congr fun q _ => by
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, mul_one, pow_one, mul_comm q 2]
theorem rechunk4_W128 {Q : ℕ → ℕ} (hQ : ∀ i < NROW, Q i < 2 ^ 99) :
    W128 Q = word (2 ^ 512) (NROW / 4)
      (fun q => Q (4 * q) + (Q (4 * q + 1) + Q (4 * q + 2) * 2 ^ 128 + Q (4 * q + 3) * 2 ^ 256) * 2 ^ 128) ∧
    ∀ q < NROW / 4, Q (4 * q) + (Q (4 * q + 1) + Q (4 * q + 2) * 2 ^ 128 + Q (4 * q + 3) * 2 ^ 256) * 2 ^ 128 < 2 ^ 483 := by
  have hQ128 : ∀ i < 4 * (NROW / 4), Q i < 2 ^ 128 := fun i hi =>
    (hQ i (by unfold NROW at *; omega)).trans (by decide)
  refine ⟨?_, fun q hq => by
    have h0 := hQ (4 * q) (by unfold NROW at *; omega)
    have h1 := hQ (4 * q + 1) (by unfold NROW at *; omega)
    have h2 := hQ (4 * q + 2) (by unfold NROW at *; omega)
    have h3 := hQ (4 * q + 3) (by unfold NROW at *; omega)
    have h256 : 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
    have h483 : 2 ^ 483 = 2 ^ 99 * (2 ^ 128 * 2 ^ 256) := by rw [← pow_add, ← pow_add]
    have hstep1 : Q (4 * q) + Q (4 * q + 1) * 2 ^ 128 < 2 ^ 128 * 2 ^ 128 := by nlinarith [Nat.two_pow_pos 128]
    have hstep2 : Q (4 * q) + (Q (4 * q + 1) + Q (4 * q + 2) * 2 ^ 128) * 2 ^ 128 < 2 ^ 256 * 2 ^ 128 := by
      rw [h256]; nlinarith [Nat.two_pow_pos 128]
    rw [h483]; nlinarith [Nat.two_pow_pos 128, Nat.two_pow_pos 256]⟩
  unfold W128
  rw [show NROW = 4 * (NROW / 4) by decide,
    ← word_rechunk (w := 128) (k := 4) (M := NROW / 4) (by decide) (by decide) Q hQ128]
  refine word_congr fun q _ => by
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, mul_one, pow_one, mul_comm q 4]
    rw [show (2 ^ 128) ^ 2 = 2 ^ 128 * 2 ^ 128 by rw [sq],
      show (2 ^ 128) ^ 3 = 2 ^ 256 * 2 ^ 128 by rw [← pow_mul, ← pow_add]]
    ring
theorem unpackDe_eq {d : ℕ} {spec : List (ℕ × Bool)}
    (hd : 0 < d) (hsp : ∀ p ∈ spec, 2 ^ p.1 * 4 ≤ 32) (hsum : (spec.map Prod.fst).sum = d)
    {g : ℕ → ℕ → ℕ} (hg : ∀ t < 8, ∀ q < 2 ^ d, g t q < 2 ^ 4) :
    ∀ (k off : ℕ), off + k ≤ 8 →
      unpackDe (mkCB 32 4 d spec) (repW 32 (2 ^ d) 15)
        (word (2 ^ 32) (2 ^ d) (fun q => word (2 ^ 4) 8 (fun t => g t q))) (4 * off) k =
      (List.range k).map (fun j => word (2 ^ 4) (2 ^ d) (fun q => g (off + j) q))
  | 0, _, _ => rfl
  | k + 1, off, hle => by
    unfold unpackDe
    rw [extract_nib32_word (by omega) hg,
      compactBlocks_mkCB spec 32 4 d (fun q => g off q) (by decide) (by decide) (hg off (by omega)) hsp hsum,
      show 4 * off + 4 = 4 * (off + 1) by ring,
      unpackDe_eq hd hsp hsum hg k (off + 1) (by omega),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def, show ∀ j, off + 1 + j = off + (j + 1) by intro j; omega]
theorem foldAndPack4_b1_eval {sh : ℕ} (hsh : sh = 1 ∨ sh = 2)
    {c0 c1 c2 c3 : ℕ → ℕ} (hle : ∀ i < NROW, c0 i ≤ 1 ∧ c1 i ≤ 1 ∧ c2 i ≤ 1 ∧ c3 i ≤ 1)
    {f0 f1 f2 f3 : ℕ → ℕ} {d : ℕ}
    (hspec : (sh = 1 ∧ d = 14 ∧ ∀ q < 2 ^ 14,
        f0 q = c0 (2 * q) + c0 (2 * q + 1) ∧ f1 q = c1 (2 * q) + c1 (2 * q + 1) ∧
        f2 q = c2 (2 * q) + c2 (2 * q + 1) ∧ f3 q = c3 (2 * q) + c3 (2 * q + 1)) ∨
      (sh = 2 ∧ d = 13 ∧ ∀ q < 2 ^ 13,
        f0 q = c0 (4 * q) + c0 (4 * q + 1) + c0 (4 * q + 2) + c0 (4 * q + 3) ∧
        f1 q = c1 (4 * q) + c1 (4 * q + 1) + c1 (4 * q + 2) + c1 (4 * q + 3) ∧
        f2 q = c2 (4 * q) + c2 (4 * q + 1) + c2 (4 * q + 2) + c2 (4 * q + 3) ∧
        f3 q = c3 (4 * q) + c3 (4 * q + 1) + c3 (4 * q + 2) + c3 (4 * q + 3)))
    (hf1 : ∀ q < 2 ^ d, f0 q ≤ 1 ∧ f1 q ≤ 1 ∧ f2 q ≤ 1 ∧ f3 q ≤ 1) :
    foldAndPack4 sh 1 (getCM (mkGroupMasks 1) sh) (W128 (pack4Fn 4 c0 c1 c2 c3)) =
      some (word (2 ^ 4) (2 ^ d) (pack4Fn 1 f0 f1 f2 f3)) := by
  let d0 := fun q => c0 (2 * q) + c0 (2 * q + 1)
  let d1 := fun q => c1 (2 * q) + c1 (2 * q + 1)
  let d2 := fun q => c2 (2 * q) + c2 (2 * q + 1)
  let d3 := fun q => c3 (2 * q) + c3 (2 * q + 1)
  have hd_le2 : ∀ q < NROW / 2, d0 q ≤ 2 ∧ d1 q ≤ 2 ∧ d2 q ≤ 2 ∧ d3 q ≤ 2 := fun q hq => by
    have ha := hle (2 * q) (by unfold NROW at *; omega); have hb := hle (2 * q + 1) (by unfold NROW at *; omega)
    dsimp only [d0, d1, d2, d3]; omega
  have hfs1 : foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 c0 c1 c2 c3)) =
      some (word (2 ^ 256) (NROW / 2) (pack4Fn 4 d0 d1 d2 d3)) := by
    have hW1 : W128 (pack4Fn 4 c0 c1 c2 c3) = word (2 ^ 128) (2 * (NROW / 2)) (pack4Fn 4 c0 c1 c2 c3) := by
      conv_lhs => unfold W128; rw [show NROW = 2 * (NROW / 2) by decide]
    have hz : (word (2 ^ 128) (2 * (NROW / 2)) (pack4Fn 4 c0 c1 c2 c3) &&& nibHi3 128 (2 * (NROW / 2))) = 0 :=
      word_nibHi3_zero (by decide) (fun i hi => by have := hle i (by unfold NROW at *; omega); omega)
    have h1 : foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 c0 c1 c2 c3)) =
        some ((W128 (pack4Fn 4 c0 c1 c2 c3) &&& repW 256 (NROW / 2) 0xffff) +
          ((W128 (pack4Fn 4 c0 c1 c2 c3) >>> 128) &&& repW 256 (NROW / 2) 0xffff)) := by
      unfold foldSafeStep; rw [beq_iff_eq.mpr (by rw [hW1]; exact hz)]; rfl
    obtain ⟨heq, _⟩ := foldSafeStep_spec (S := 128) (M := NROW / 2) (by decide)
      (fun i hi => by have := hle i (by unfold NROW at *; omega); omega) (hW1 ▸ h1)
    rw [h1, hW1, heq]
  rcases hspec with ⟨rfl, rfl, hfeq⟩ | ⟨rfl, rfl, hfeq⟩
  · have hd1 : ∀ q < NROW / 2, d0 q ≤ 1 ∧ d1 q ≤ 1 ∧ d2 q ≤ 1 ∧ d3 q ≤ 1 := fun q hq => by
      have hq' : q < 2 ^ 14 := by unfold NROW at hq; omega
      have h1 := hfeq q hq'; have h2 := hf1 q hq'
      dsimp only [d0, d1, d2, d3]; omega
    have hnb : (word (2 ^ 256) (NROW / 2) (pack4Fn 4 d0 d1 d2 d3) &&& nibBad 256 (NROW / 2) 1) = 0 :=
      word_nibBad1_zero (by decide) hd1
    have hpn_some : ∃ z, pack4Nib 256 (NROW / 2) 1 (word (2 ^ 256) (NROW / 2) (pack4Fn 4 d0 d1 d2 d3)) = some z := by
      unfold pack4Nib; rw [beq_iff_eq.mpr hnb]; exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hpn_some
    obtain ⟨hzeq, _⟩ := pack4Nib_spec (by decide) (Or.inl rfl) (fun q hq => by have := hd1 q hq; omega) hz
    change (foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 c0 c1 c2 c3))).bind (fun y1 =>
      (pack4Nib 256 (NROW / 2) 1 y1).map (compactWithMasks 256 4 0 (mkCompactMasks 256 4 (NROW / 2) 0 14))) = _
    rw [hfs1, Option.bind_some, hz]; simp only [Option.map_some, Option.some.injEq]
    have hdlt : ∀ q < 2 ^ 14, pack4Fn 1 d0 d1 d2 d3 q < 2 ^ 4 := fun q hq => by
      have := hd1 q (by unfold NROW; omega); unfold pack4Fn; omega
    rw [hzeq, show NROW / 2 = 2 ^ 14 by decide, compactWithMasks_zero,
      compactN_word (by decide) (by decide) (by decide) _ hdlt]
    exact word_congr fun q hq => by
      have := hfeq q hq; unfold pack4Fn; dsimp only [d0, d1, d2, d3]; rw [this.1, this.2.1, this.2.2.1, this.2.2.2]
  · let e0 := fun q => d0 (2 * q) + d0 (2 * q + 1)
    let e1 := fun q => d1 (2 * q) + d1 (2 * q + 1)
    let e2 := fun q => d2 (2 * q) + d2 (2 * q + 1)
    let e3 := fun q => d3 (2 * q) + d3 (2 * q + 1)
    have h4sum : ∀ (a : ℕ → ℕ) (q : ℕ),
        a (2 * (2 * q)) + a (2 * (2 * q) + 1) + (a (2 * (2 * q + 1)) + a (2 * (2 * q + 1) + 1)) =
          a (4 * q) + a (4 * q + 1) + a (4 * q + 2) + a (4 * q + 3) := fun a q => by
      rw [show 2 * (2 * q) = 4 * q by omega, show 2 * (2 * q + 1) = 4 * q + 2 by omega,
        show 4 * q + 2 + 1 = 4 * q + 3 by omega]; omega
    have he1 : ∀ q < NROW / 4, e0 q ≤ 1 ∧ e1 q ≤ 1 ∧ e2 q ≤ 1 ∧ e3 q ≤ 1 := fun q hq => by
      have hq' : q < 2 ^ 13 := by unfold NROW at hq; omega
      have h1 := hfeq q hq'; have h2 := hf1 q hq'
      dsimp only [e0, e1, e2, e3, d0, d1, d2, d3]
      rw [h4sum c0 q, h4sum c1 q, h4sum c2 q, h4sum c3 q]; omega
    have hfs2 : foldSafeStep 256 (NROW / 4) (word (2 ^ 256) (NROW / 2) (pack4Fn 4 d0 d1 d2 d3)) =
        some (word (2 ^ 512) (NROW / 4) (pack4Fn 4 e0 e1 e2 e3)) := by
      have hW2 : word (2 ^ 256) (NROW / 2) (pack4Fn 4 d0 d1 d2 d3) =
          word (2 ^ 256) (2 * (NROW / 4)) (pack4Fn 4 d0 d1 d2 d3) := by
        conv_lhs => rw [show NROW / 2 = 2 * (NROW / 4) by decide]
      have hz : (word (2 ^ 256) (2 * (NROW / 4)) (pack4Fn 4 d0 d1 d2 d3) &&& nibHi3 256 (2 * (NROW / 4))) = 0 :=
        word_nibHi3_zero (by decide) (fun q hq => by have := hd_le2 q (by unfold NROW at *; omega); omega)
      have h2 : foldSafeStep 256 (NROW / 4) (word (2 ^ 256) (NROW / 2) (pack4Fn 4 d0 d1 d2 d3)) =
          some ((word (2 ^ 256) (NROW / 2) (pack4Fn 4 d0 d1 d2 d3) &&& repW 512 (NROW / 4) 0xffff) +
            ((word (2 ^ 256) (NROW / 2) (pack4Fn 4 d0 d1 d2 d3) >>> 256) &&& repW 512 (NROW / 4) 0xffff)) := by
        unfold foldSafeStep; rw [beq_iff_eq.mpr (by rw [hW2]; exact hz)]; rfl
      obtain ⟨heq, _⟩ := foldSafeStep_spec (S := 256) (M := NROW / 4) (by decide)
        (fun q hq => by have := hd_le2 q (by unfold NROW at *; omega); omega) (hW2 ▸ h2)
      rw [h2, hW2, heq]
    have hnb : (word (2 ^ 512) (NROW / 4) (pack4Fn 4 e0 e1 e2 e3) &&& nibBad 512 (NROW / 4) 1) = 0 :=
      word_nibBad1_zero (by decide) he1
    have hpn_some : ∃ z, pack4Nib 512 (NROW / 4) 1 (word (2 ^ 512) (NROW / 4) (pack4Fn 4 e0 e1 e2 e3)) = some z := by
      unfold pack4Nib; rw [beq_iff_eq.mpr hnb]; exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hpn_some
    obtain ⟨hzeq, _⟩ := pack4Nib_spec (by decide) (Or.inl rfl) (fun q hq => by have := he1 q hq; omega) hz
    change (foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 c0 c1 c2 c3))).bind (fun y1 =>
      (foldSafeStep 256 (NROW / 4) y1).bind (fun y2 =>
        (pack4Nib 512 (NROW / 4) 1 y2).map (compactWithMasks 512 4 0 (mkCompactMasks 512 4 (NROW / 4) 0 13)))) = _
    rw [hfs1, Option.bind_some, hfs2, Option.bind_some, hz]; simp only [Option.map_some, Option.some.injEq]
    have helt : ∀ q < 2 ^ 13, pack4Fn 1 e0 e1 e2 e3 q < 2 ^ 4 := fun q hq => by
      have := he1 q (by unfold NROW; omega); unfold pack4Fn; omega
    rw [hzeq, show NROW / 4 = 2 ^ 13 by decide, compactWithMasks_zero,
      compactN_word (by decide) (by decide) (by decide) _ helt]
    exact word_congr fun q hq => by
      have := hfeq q hq; unfold pack4Fn; dsimp only [e0, e1, e2, e3, d0, d1, d2, d3]
      rw [h4sum c0 q, h4sum c1 q, h4sum c2 q, h4sum c3 q, this.1, this.2.1, this.2.2.1, this.2.2.2]
theorem extract4_nz_eq {l_f c0 c1 c2 c3 : ℕ → ℕ} {maskQ a0 a1 a2 a3 : ℕ}
    (hl : ∀ i < NROW, l_f i < 2 ^ 32)
    (hc0 : ∀ i < NROW, pop32Scalar (l_f i &&& ((maskQ >>> a0) >>> (128 * i))) = c0 i)
    (hc1 : ∀ i < NROW, pop32Scalar (l_f i &&& ((maskQ >>> a1) >>> (128 * i))) = c1 i)
    (hc2 : ∀ i < NROW, pop32Scalar (l_f i &&& ((maskQ >>> a2) >>> (128 * i))) = c2 i)
    (hc3 : ∀ i < NROW, pop32Scalar (l_f i &&& ((maskQ >>> a3) >>> (128 * i))) = c3 i)
    (hle : ∀ i < NROW, c0 i ≤ 1 ∧ c1 i ≤ 1 ∧ c2 i ≤ 1 ∧ c3 i ≤ 1) :
    extract4 (W128 l_f) maskQ a0 a1 a2 a3 = W128 (pack4Fn 4 c0 c1 c2 c3) ∧
    let x := (W128 l_f &&& (maskQ >>> a0)) ||| ((W128 l_f &&& (maskQ >>> a1)) <<< 32) |||
             ((W128 l_f &&& (maskQ >>> a2)) <<< 64) ||| ((W128 l_f &&& (maskQ >>> a3)) <<< 96)
    (((x + ones32 * 0x7fffffff) >>> 31) &&& ones32) =
      W128 (fun i => c0 i + c1 i * 2 ^ 32 + c2 i * 2 ^ 64 + c3 i * 2 ^ 96) := by
  let g0 := fun i => l_f i &&& ((maskQ >>> a0) >>> (128 * i))
  let g1 := fun i => l_f i &&& ((maskQ >>> a1) >>> (128 * i))
  let g2 := fun i => l_f i &&& ((maskQ >>> a2) >>> (128 * i))
  let g3 := fun i => l_f i &&& ((maskQ >>> a3) >>> (128 * i))
  have hg0 : ∀ i < NROW, g0 i < 2 ^ 32 := fun i hi => Nat.and_le_left.trans_lt (hl i hi)
  have hg1 : ∀ i < NROW, g1 i < 2 ^ 32 := fun i hi => Nat.and_le_left.trans_lt (hl i hi)
  have hg2 : ∀ i < NROW, g2 i < 2 ^ 32 := fun i hi => Nat.and_le_left.trans_lt (hl i hi)
  have hg3 : ∀ i < NROW, g3 i < 2 ^ 32 := fun i hi => Nat.and_le_left.trans_lt (hl i hi)
  obtain ⟨hor, _⟩ := assemble4_32 hg0 hg1 hg2 hg3
  set g : ℕ → ℕ := fun j => match j % 4 with | 0 => g0 (j / 4) | 1 => g1 (j / 4) | 2 => g2 (j / 4) | _ => g3 (j / 4)
  set c : ℕ → ℕ := fun j => match j % 4 with | 0 => c0 (j / 4) | 1 => c1 (j / 4) | 2 => c2 (j / 4) | _ => c3 (j / 4)
  have hg : ∀ j < 4 * NROW, g j < 2 ^ 32 := fun j hj => by
    dsimp only [g]; have hq : j / 4 < NROW := by omega
    have hr : j % 4 < 4 := Nat.mod_lt j (by decide)
    interval_cases (j % 4); exact hg0 _ hq; exact hg1 _ hq; exact hg2 _ hq; exact hg3 _ hq
  have hpop : ∀ j < 4 * NROW, pop32Scalar (g j) = c j := fun j hj => by
    dsimp only [g, c]; have hq : j / 4 < NROW := by omega
    have hr : j % 4 < 4 := Nat.mod_lt j (by decide)
    interval_cases (j % 4); exact hc0 _ hq; exact hc1 _ hq; exact hc2 _ hq; exact hc3 _ hq
  have hc1' : ∀ j < 4 * NROW, c j ≤ 1 := fun j hj => by
    dsimp only [c]; have hq : j / 4 < NROW := by omega
    have hr : j % 4 < 4 := Nat.mod_lt j (by decide)
    interval_cases (j % 4); exact (hle _ hq).1; exact (hle _ hq).2.1; exact (hle _ hq).2.2.1; exact (hle _ hq).2.2.2
  have hx_eq : (W128 l_f &&& (maskQ >>> a0)) ||| ((W128 l_f &&& (maskQ >>> a1)) <<< 32) |||
      ((W128 l_f &&& (maskQ >>> a2)) <<< 64) ||| ((W128 l_f &&& (maskQ >>> a3)) <<< 96) =
      word (2 ^ 32) (4 * NROW) g := by
    rw [W128_and_lt32 hl (maskQ >>> a0), W128_and_lt32 hl (maskQ >>> a1),
      W128_and_lt32 hl (maskQ >>> a2), W128_and_lt32 hl (maskQ >>> a3)]; exact hor
  refine ⟨?_, ?_⟩
  · rw [← extract4F_eq (b := 1) hl maskQ a0 a1 a2 a3]
    unfold extract4F; dsimp only; rw [show (mkRowMasks 1).mffff_128 = ones128 * 0xffff from rfl, hx_eq,
      pop32F_eq hg, pack4_32to16 (fun j _ => Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4))]
    refine word_congr fun i hi => ?_
    have h4 : (4 * i) % 4 = 0 ∧ (4 * i + 1) % 4 = 1 ∧ (4 * i + 2) % 4 = 2 ∧ (4 * i + 3) % 4 = 3 ∧
        (4 * i) / 4 = i ∧ (4 * i + 1) / 4 = i ∧ (4 * i + 2) / 4 = i ∧ (4 * i + 3) / 4 = i := by omega
    rw [hpop (4 * i) (by omega), hpop (4 * i + 1) (by omega), hpop (4 * i + 2) (by omega), hpop (4 * i + 3) (by omega)]
    dsimp only [c]
    rw [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2]
    simp only
    have hli := hle i hi
    have ha15 : ∀ u ≤ 1, u &&& 15 = u := fun u hu => by interval_cases u <;> decide
    rw [ha15 _ hli.1, ha15 _ hli.2.1, ha15 _ hli.2.2.1, ha15 _ hli.2.2.2]
    unfold pack4Fn; ring
  · dsimp only; rw [hx_eq, nz32_word hg hpop hc1']
    unfold W128
    rw [← word_rechunk (w := 32) (k := 4) (M := NROW) (by decide) (by decide) c (fun j hj => (hc1' j hj).trans_lt (by decide))]
    refine word_congr fun i _ => ?_
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, mul_one]
    dsimp only [c]
    have hm : (i * 4) % 4 = 0 ∧ (i * 4 + 1) % 4 = 1 ∧ (i * 4 + 2) % 4 = 2 ∧ (i * 4 + 3) % 4 = 3 ∧
        (i * 4) / 4 = i ∧ (i * 4 + 1) / 4 = i ∧ (i * 4 + 2) / 4 = i ∧ (i * 4 + 3) / 4 = i := by omega
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2]; simp only; ring
theorem mapOption_eq_range {α β : Type} (f : α → Option β) (g : ℕ → β) :
    ∀ (xs : List α), (∀ (t : ℕ) (ht : t < xs.length), f (xs[t]'ht) = some (g t)) →
      mapOption f xs = some ((List.range xs.length).map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [mapOption, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have h0 := h 0 (by simp); simp only [List.getElem_cons_zero] at h0
    have hrest := mapOption_eq_range f (fun t => g (t + 1)) xs (fun t ht => by
      have := h (t + 1) (by simp; omega); simpa using this)
    rw [h0, hrest]; rfl
theorem fusedBatch8_sound {sh : ℕ} {grps : List (ℕ × ℕ × ℕ × ℕ)} {out : List ℕ}
    (hsh : sh = 1 ∨ sh = 2) (hlen : grps.length ≤ 8)
    {l_f : ℕ → ℕ} {cf : ℕ → ℕ → ℕ} {maskQ : ℕ}
    (hl : ∀ i < NROW, l_f i < 2 ^ 32)
    (hpop : ∀ g ∈ grps, ∀ a ∈ [g.1, g.2.1, g.2.2.1, g.2.2.2], ∀ i < NROW,
      pop32Scalar (l_f i &&& ((maskQ >>> a) >>> (128 * i))) = cf a i)
    (hle : ∀ g ∈ grps, ∀ a ∈ [g.1, g.2.1, g.2.2.1, g.2.2.2], ∀ i < NROW, cf a i ≤ 1)
    (hrun : fusedBatch8 (mkRowMasks 1) sh (W128 l_f) maskQ grps = some out) :
    mapOption (fun (a0, a1, a2, a3) =>
      foldAndPack4 sh 1 (getCM (mkGroupMasks 1) sh) (extract4 (W128 l_f) maskQ a0 a1 a2 a3)) grps = some out := by
  let aOf : ℕ → ℕ × ℕ × ℕ × ℕ := fun t => grps.getD t (0, 0, 0, 0)
  let c0 : ℕ → ℕ → ℕ := fun t i => cf (aOf t).1 i
  let c1 : ℕ → ℕ → ℕ := fun t i => cf (aOf t).2.1 i
  let c2 : ℕ → ℕ → ℕ := fun t i => cf (aOf t).2.2.1 i
  let c3 : ℕ → ℕ → ℕ := fun t i => cf (aOf t).2.2.2 i
  have hmem : ∀ (t : ℕ) (ht : t < grps.length), aOf t = grps[t]'ht := fun t ht =>
    List.getD_eq_getElem grps (0, 0, 0, 0) ht
  have hc_le : ∀ t < grps.length, ∀ i < NROW, c0 t i ≤ 1 ∧ c1 t i ≤ 1 ∧ c2 t i ≤ 1 ∧ c3 t i ≤ 1 := fun t ht i hi => by
    have hm : aOf t ∈ grps := by rw [hmem t ht]; exact List.getElem_mem ht
    exact ⟨hle _ hm _ (by simp) i hi, hle _ hm _ (by simp) i hi, hle _ hm _ (by simp) i hi, hle _ hm _ (by simp) i hi⟩
  have hext_p : ∀ (t : ℕ) (ht : t < grps.length),
      extract4 (W128 l_f) maskQ (aOf t).1 (aOf t).2.1 (aOf t).2.2.1 (aOf t).2.2.2 =
        W128 (pack4Fn 4 (c0 t) (c1 t) (c2 t) (c3 t)) ∧
      let P := fun i => c0 t i + c1 t i * 2 ^ 32 + c2 t i * 2 ^ 64 + c3 t i * 2 ^ 96
      let x := (W128 l_f &&& (maskQ >>> (aOf t).1)) ||| ((W128 l_f &&& (maskQ >>> (aOf t).2.1)) <<< 32) |||
               ((W128 l_f &&& (maskQ >>> (aOf t).2.2.1)) <<< 64) ||| ((W128 l_f &&& (maskQ >>> (aOf t).2.2.2)) <<< 96)
      (((x + ones32 * 0x7fffffff) >>> 31) &&& ones32) = W128 P := fun t ht => by
    have hm : aOf t ∈ grps := by rw [hmem t ht]; exact List.getElem_mem ht
    exact extract4_nz_eq hl (hpop _ hm _ (by simp)) (hpop _ hm _ (by simp))
      (hpop _ hm _ (by simp)) (hpop _ hm _ (by simp)) (hc_le t ht)
  let P : ℕ → ℕ → ℕ := fun t i => c0 t i + c1 t i * 2 ^ 32 + c2 t i * 2 ^ 64 + c3 t i * 2 ^ 96
  let Q1 : ℕ → ℕ → ℕ := fun t i => P t i + if i + 1 < NROW then P t (i + 1) else 0
  let Q2 : ℕ → ℕ → ℕ := fun t i => Q1 t i + if i + 2 < NROW then Q1 t (i + 2) else 0
  have hP97 : ∀ t < grps.length, ∀ i < NROW, P t i < 2 ^ 97 := fun t ht i hi => by
    have := hc_le t ht i hi; dsimp only [P]; omega
  unfold fusedBatch8 at hrun; dsimp only at hrun
  rw [show (mkRowMasks 1).m7f32 = ones32 * 0x7fffffff from rfl,
    show (mkRowMasks 1).bad32_sh1 = repW 256 (NROW / 2) (2 + (2 <<< 32) + (2 <<< 64) + (2 <<< 96)) from rfl,
    show (mkRowMasks 1).bad32_sh2 = repW 512 (NROW / 4) (6 + (6 <<< 32) + (6 <<< 64) + (6 <<< 96)) from rfl] at hrun
  rcases hsh with rfl | rfl
  · simp only [↓reduceIte] at hrun
    split_ifs at hrun with hbz
    simp only [Option.some.injEq] at hrun; subst hrun
    let L0 : ℕ → ℕ → ℕ := fun t q => c0 t (2 * q) + c0 t (2 * q + 1)
    let L1 : ℕ → ℕ → ℕ := fun t q => c1 t (2 * q) + c1 t (2 * q + 1)
    let L2 : ℕ → ℕ → ℕ := fun t q => c2 t (2 * q) + c2 t (2 * q + 1)
    let L3 : ℕ → ℕ → ℕ := fun t q => c3 t (2 * q) + c3 t (2 * q + 1)
    let G : ℕ → ℕ → ℕ := fun t q => Q1 t (2 * q + 1)
    set ss := grps.map fun (a0, a1, a2, a3) => toSB1 (ones32 * 0x7fffffff) 1 (W128 l_f) maskQ a0 a1 a2 a3
    have hss_len : ss.length = grps.length := List.length_map ..
    have hss_item : ∀ (t : ℕ) (ht : t < ss.length),
        ss[t] = word (2 ^ 256) (NROW / 2) (fun q => (L0 t q + L1 t q * 2 ^ 32 + L2 t q * 2 ^ 64 + L3 t q * 2 ^ 96) + G t q * 2 ^ 128) ∧
        (∀ q < NROW / 2, L0 t q ≤ 2 ∧ L1 t q ≤ 2 ∧ L2 t q ≤ 2 ∧ L3 t q ≤ 2) ∧
        (∀ q < NROW / 2, (L0 t q + L1 t q * 2 ^ 32 + L2 t q * 2 ^ 64 + L3 t q * 2 ^ 96) + G t q * 2 ^ 128 < 2 ^ (256 - 28)) := by
      intro t ht
      have htg : t < grps.length := hss_len ▸ ht
      have hfm1 := foldNoMask1_word (hP97 t htg)
      have hrc := rechunk2_W128 hfm1.2
      have hq1_even : ∀ q < NROW / 2, Q1 t (2 * q) = L0 t q + L1 t q * 2 ^ 32 + L2 t q * 2 ^ 64 + L3 t q * 2 ^ 96 := fun q hq => by
        dsimp only [Q1, P, L0, L1, L2, L3]
        rw [ite_eq_left (by unfold NROW at *; omega)]; ring
      have heq_t : ss[t] = word (2 ^ 256) (NROW / 2)
          (fun q => (L0 t q + L1 t q * 2 ^ 32 + L2 t q * 2 ^ 64 + L3 t q * 2 ^ 96) + G t q * 2 ^ 128) := by
        simp only [ss, List.getElem_map]
        rw [← hmem t htg]; unfold toSB1; dsimp only
        rw [ite_eq_left rfl, (hext_p t htg).2, hfm1.1, hrc.1]
        exact word_congr fun q hq => by change Q1 t (2 * q) + G t q * 2 ^ 128 = _; rw [hq1_even q hq]
      refine ⟨heq_t, fun q hq => by
        have ha := hc_le t htg (2 * q) (by unfold NROW at *; omega)
        have hb := hc_le t htg (2 * q + 1) (by unfold NROW at *; omega)
        dsimp only [L0, L1, L2, L3]; omega,
        fun q hq => by rw [← hq1_even q hq]; exact (hrc.2 q hq).trans (Nat.pow_lt_pow_right (by decide) (by decide))⟩
    have hL1 : ∀ t < grps.length, ∀ q < NROW / 2, L0 t q ≤ 1 ∧ L1 t q ≤ 1 ∧ L2 t q ≤ 1 ∧ L3 t q ≤ 1 := fun t ht => by
      have ht' : t < ss.length := hss_len.symm ▸ ht
      have h0 := orAll_and_zero (beq_iff_eq.mp hbz) ss[t] (List.getElem_mem ht')
      have hi := hss_item t ht'
      rw [hi.1] at h0
      exact lane32_bad_zero_garb (by decide) (by decide) (by decide)
        (fun v hv h => by interval_cases v <;> simp_all) hi.2.1
        (fun q hq => (hi.2.2 q hq).trans (Nat.pow_lt_pow_right (by decide) (by decide))) h0
    have hps_bit := packShift4_bit (S := 256) (M := NROW / 2) (L0 := L0) (L1 := L1) (L2 := L2) (L3 := L3) (G := G)
      (by decide) ss 0 (by omega) (fun t ht => by
        have hi := hss_item t ht; simp only [zero_add]
        exact ⟨hi.1, fun q hq => by
          have hl := hL1 t (hss_len ▸ ht) q hq
          exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, hi.2.2 q hq⟩⟩)
    simp only [Nat.mul_zero, zero_add, Nat.zero_le, true_and, hss_len] at hps_bit
    have hpk := pack32_fused_eq (S := 256) (M := NROW / 2) (K := grps.length) (by decide) hL1 hps_bit
    have hm32_eq : m32_1 = repW 256 (NROW / 2) 0xffffffff := by
      unfold m32_1; exact congrArg (fun n => repW 256 n 0xffffffff) (by decide)
    rw [hm32_eq, hpk]
    let gf : ℕ → ℕ → ℕ := fun t q => if t < grps.length then pack4Fn 1 (L0 t) (L1 t) (L2 t) (L3 t) q else 0
    have hgf_lt : ∀ t < 8, ∀ q < 2 ^ 14, gf t q < 2 ^ 4 := fun t _ q hq => by
      dsimp only [gf]; split_ifs with ht
      · have := hL1 t ht q (by unfold NROW; omega); unfold pack4Fn; omega
      · decide
    have hP32_lt : ∀ q < 2 ^ 14, word (2 ^ 4) 8 (fun t => gf t q) < 2 ^ 32 := fun q hq => by
      have := word_bound (2 ^ 4) 8 (fun t => gf t q) (by decide) (fun t ht => hgf_lt t ht q hq)
      rwa [show (2 ^ 4) ^ 8 = 2 ^ 32 by decide] at this
    have hcb_big : compactBlocks cb1_k8 (word (2 ^ 256) (NROW / 2) (fun q => word (2 ^ 4) 8 (fun t => gf t q))) =
        word (2 ^ 32) (2 ^ 14) (fun q => word (2 ^ 4) 8 (fun t => gf t q)) := by
      unfold cb1_k8; rw [show NROW / 2 = 2 ^ 14 by decide,
        compactBlocks_mkCB _ 256 32 14 _ (by decide) (by decide) hP32_lt (by decide) (by decide)]
    rw [hcb_big]
    have hunp := unpackDe_eq (d := 14) (spec := [(3, true), (3, true), (3, false), (3, false), (2, false)])
      (by decide) (by decide) (by decide) hgf_lt grps.length 0 (by omega)
    simp only [Nat.mul_zero, zero_add] at hunp
    have hm4_eq : m4_32_14 = repW 32 (2 ^ 14) 15 := by
      unfold m4_32_14; exact congrArg (fun n => repW 32 n 15) (by decide)
    rw [show de1_32 = mkCB 32 4 14 [(3, true), (3, true), (3, false), (3, false), (2, false)] from rfl,
      hm4_eq, hunp]
    refine mapOption_eq_range _ _ grps fun t ht => ?_
    rw [← hmem t ht]
    rcases heq_g : aOf t with ⟨a0, a1, a2, a3⟩
    dsimp only
    have hext := (hext_p t ht).1
    rw [heq_g] at hext
    rw [hext, foldAndPack4_b1_eval (Or.inl rfl) (hc_le t ht) (d := 14) (f0 := L0 t) (f1 := L1 t) (f2 := L2 t) (f3 := L3 t)
      (Or.inl ⟨rfl, rfl, fun q _ => ⟨rfl, rfl, rfl, rfl⟩⟩) (fun q hq => hL1 t ht q (by unfold NROW; omega))]
    exact congrArg some (word_congr fun q _ => by dsimp only [gf]; rw [ite_eq_left ht])
  · simp only [show ¬(2 = 1) by decide, ↓reduceIte] at hrun
    split_ifs at hrun with hbz
    simp only [Option.some.injEq] at hrun; subst hrun
    let L0 : ℕ → ℕ → ℕ := fun t q => c0 t (4 * q) + c0 t (4 * q + 1) + c0 t (4 * q + 2) + c0 t (4 * q + 3)
    let L1 : ℕ → ℕ → ℕ := fun t q => c1 t (4 * q) + c1 t (4 * q + 1) + c1 t (4 * q + 2) + c1 t (4 * q + 3)
    let L2 : ℕ → ℕ → ℕ := fun t q => c2 t (4 * q) + c2 t (4 * q + 1) + c2 t (4 * q + 2) + c2 t (4 * q + 3)
    let L3 : ℕ → ℕ → ℕ := fun t q => c3 t (4 * q) + c3 t (4 * q + 1) + c3 t (4 * q + 2) + c3 t (4 * q + 3)
    let G : ℕ → ℕ → ℕ := fun t q => Q2 t (4 * q + 1) + Q2 t (4 * q + 2) * 2 ^ 128 + Q2 t (4 * q + 3) * 2 ^ 256
    set ss := grps.map fun (a0, a1, a2, a3) => toSB1 (ones32 * 0x7fffffff) 2 (W128 l_f) maskQ a0 a1 a2 a3
    have hss_len : ss.length = grps.length := List.length_map ..
    have hss_item : ∀ (t : ℕ) (ht : t < ss.length),
        ss[t] = word (2 ^ 512) (NROW / 4) (fun q => (L0 t q + L1 t q * 2 ^ 32 + L2 t q * 2 ^ 64 + L3 t q * 2 ^ 96) + G t q * 2 ^ 128) ∧
        (∀ q < NROW / 4, L0 t q ≤ 4 ∧ L1 t q ≤ 4 ∧ L2 t q ≤ 4 ∧ L3 t q ≤ 4) ∧
        (∀ q < NROW / 4, (L0 t q + L1 t q * 2 ^ 32 + L2 t q * 2 ^ 64 + L3 t q * 2 ^ 96) + G t q * 2 ^ 128 < 2 ^ (512 - 28)) := by
      intro t ht
      have htg : t < grps.length := hss_len ▸ ht
      have hfm1 := foldNoMask1_word (hP97 t htg)
      have hfm2 := foldNoMask2_word hfm1.2
      have hrc := rechunk4_W128 hfm2.2
      have hq2_4 : ∀ q < NROW / 4, Q2 t (4 * q) = L0 t q + L1 t q * 2 ^ 32 + L2 t q * 2 ^ 64 + L3 t q * 2 ^ 96 := fun q hq => by
        dsimp only [Q2, Q1, P, L0, L1, L2, L3]
        rw [ite_eq_left (by unfold NROW at *; omega), ite_eq_left (by unfold NROW at *; omega),
          ite_eq_left (by unfold NROW at *; omega)]
        rw [show 4 * q + 2 + 1 = 4 * q + 3 by omega]; ring
      have heq_t : ss[t] = word (2 ^ 512) (NROW / 4)
          (fun q => (L0 t q + L1 t q * 2 ^ 32 + L2 t q * 2 ^ 64 + L3 t q * 2 ^ 96) + G t q * 2 ^ 128) := by
        simp only [ss, List.getElem_map]
        rw [← hmem t htg]; unfold toSB1; dsimp only
        rw [ite_eq_right (by decide : ¬(2 = 1)), (hext_p t htg).2, hfm1.1, hfm2.1, hrc.1]
        exact word_congr fun q hq => by change Q2 t (4 * q) + G t q * 2 ^ 128 = _; rw [hq2_4 q hq]
      refine ⟨heq_t, fun q hq => by
        have h0 := hc_le t htg (4 * q) (by unfold NROW at *; omega)
        have h1 := hc_le t htg (4 * q + 1) (by unfold NROW at *; omega)
        have h2 := hc_le t htg (4 * q + 2) (by unfold NROW at *; omega)
        have h3 := hc_le t htg (4 * q + 3) (by unfold NROW at *; omega)
        dsimp only [L0, L1, L2, L3]; omega,
        fun q hq => by rw [← hq2_4 q hq]; exact (hrc.2 q hq).trans (Nat.pow_lt_pow_right (by decide) (by decide))⟩
    have hL1 : ∀ t < grps.length, ∀ q < NROW / 4, L0 t q ≤ 1 ∧ L1 t q ≤ 1 ∧ L2 t q ≤ 1 ∧ L3 t q ≤ 1 := fun t ht => by
      have ht' : t < ss.length := hss_len.symm ▸ ht
      have h0 := orAll_and_zero (beq_iff_eq.mp hbz) ss[t] (List.getElem_mem ht')
      have hi := hss_item t ht'
      rw [hi.1] at h0
      exact lane32_bad_zero_garb (by decide) (by decide) (by decide)
        (fun v hv h => by interval_cases v <;> simp_all) hi.2.1
        (fun q hq => (hi.2.2 q hq).trans (Nat.pow_lt_pow_right (by decide) (by decide))) h0
    have hps_bit := packShift4_bit (S := 512) (M := NROW / 4) (L0 := L0) (L1 := L1) (L2 := L2) (L3 := L3) (G := G)
      (by decide) ss 0 (by omega) (fun t ht => by
        have hi := hss_item t ht; simp only [zero_add]
        exact ⟨hi.1, fun q hq => by
          have hl := hL1 t (hss_len ▸ ht) q hq
          exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, hi.2.2 q hq⟩⟩)
    simp only [Nat.mul_zero, zero_add, Nat.zero_le, true_and, hss_len] at hps_bit
    have hpk := pack32_fused_eq (S := 512) (M := NROW / 4) (K := grps.length) (by decide) hL1 hps_bit
    have hm32_eq : m32_2 = repW 512 (NROW / 4) 0xffffffff := by
      unfold m32_2; exact congrArg (fun n => repW 512 n 0xffffffff) (by decide)
    rw [hm32_eq, hpk]
    let gf : ℕ → ℕ → ℕ := fun t q => if t < grps.length then pack4Fn 1 (L0 t) (L1 t) (L2 t) (L3 t) q else 0
    have hgf_lt : ∀ t < 8, ∀ q < 2 ^ 13, gf t q < 2 ^ 4 := fun t _ q hq => by
      dsimp only [gf]; split_ifs with ht
      · have := hL1 t ht q (by unfold NROW; omega); unfold pack4Fn; omega
      · decide
    have hP32_lt : ∀ q < 2 ^ 13, word (2 ^ 4) 8 (fun t => gf t q) < 2 ^ 32 := fun q hq => by
      have := word_bound (2 ^ 4) 8 (fun t => gf t q) (by decide) (fun t ht => hgf_lt t ht q hq)
      rwa [show (2 ^ 4) ^ 8 = 2 ^ 32 by decide] at this
    have hcb_big : compactBlocks cb2_k8 (word (2 ^ 512) (NROW / 4) (fun q => word (2 ^ 4) 8 (fun t => gf t q))) =
        word (2 ^ 32) (2 ^ 13) (fun q => word (2 ^ 4) 8 (fun t => gf t q)) := by
      unfold cb2_k8; rw [show NROW / 4 = 2 ^ 13 by decide,
        compactBlocks_mkCB _ 512 32 13 _ (by decide) (by decide) hP32_lt (by decide) (by decide)]
    rw [hcb_big]
    have hunp := unpackDe_eq (d := 13) (spec := [(3, true), (3, true), (3, false), (3, false), (1, false)])
      (by decide) (by decide) (by decide) hgf_lt grps.length 0 (by omega)
    simp only [Nat.mul_zero, zero_add] at hunp
    have hm4_eq : m4_32_13 = repW 32 (2 ^ 13) 15 := by
      unfold m4_32_13; exact congrArg (fun n => repW 32 n 15) (by decide)
    rw [show de2_32 = mkCB 32 4 13 [(3, true), (3, true), (3, false), (3, false), (1, false)] from rfl,
      hm4_eq, hunp]
    refine mapOption_eq_range _ _ grps fun t ht => ?_
    rw [← hmem t ht]
    rcases heq_g : aOf t with ⟨a0, a1, a2, a3⟩
    dsimp only
    have hext := (hext_p t ht).1
    rw [heq_g] at hext
    rw [hext, foldAndPack4_b1_eval (Or.inr rfl) (hc_le t ht) (d := 13) (f0 := L0 t) (f1 := L1 t) (f2 := L2 t) (f3 := L3 t)
      (Or.inr ⟨rfl, rfl, fun q _ => ⟨rfl, rfl, rfl, rfl⟩⟩) (fun q hq => hL1 t ht q (by unfold NROW; omega))]
    exact congrArg some (word_congr fun q _ => by dsimp only [gf]; rw [ite_eq_left ht])
theorem fastGrpsB1_sound {sh : ℕ} {grps : List (ℕ × ℕ × ℕ × ℕ)} {out : List ℕ}
    (hsh : sh = 1 ∨ sh = 2) (hlen16 : grps.length ≤ 16)
    {l_f : ℕ → ℕ} {cf : ℕ → ℕ → ℕ} {maskQ : ℕ}
    (hl : ∀ i < NROW, l_f i < 2 ^ 32)
    (hpop : ∀ g ∈ grps, ∀ a ∈ [g.1, g.2.1, g.2.2.1, g.2.2.2], ∀ i < NROW,
      pop32Scalar (l_f i &&& ((maskQ >>> a) >>> (128 * i))) = cf a i)
    (hle : ∀ g ∈ grps, ∀ a ∈ [g.1, g.2.1, g.2.2.1, g.2.2.2], ∀ i < NROW, cf a i ≤ 1)
    (hrun : fastGrpsB1 (mkRowMasks 1) sh (W128 l_f) maskQ grps = some out) :
    mapOption (fun (a0, a1, a2, a3) =>
      foldAndPack4 sh 1 (getCM (mkGroupMasks 1) sh) (extract4 (W128 l_f) maskQ a0 a1 a2 a3)) grps = some out := by
  unfold fastGrpsB1 at hrun
  split_ifs at hrun with h8
  · exact fusedBatch8_sound hsh h8 hl hpop hle hrun
  · cases h1 : fusedBatch8 (mkRowMasks 1) sh (W128 l_f) maskQ (grps.take 8) with
    | none => simp [h1] at hrun
    | some a =>
      cases h2 : fusedBatch8 (mkRowMasks 1) sh (W128 l_f) maskQ (grps.drop 8) with
      | none => simp [h1, h2] at hrun
      | some b =>
        simp only [h1, h2, Option.some.injEq] at hrun; subst hrun
        have hm1 := fusedBatch8_sound hsh (by simp) hl
          (fun g hg => hpop g (List.mem_of_mem_take hg))
          (fun g hg => hle g (List.mem_of_mem_take hg)) h1
        have hm2 := fusedBatch8_sound hsh (by simp; omega) hl
          (fun g hg => hpop g (List.mem_of_mem_drop hg))
          (fun g hg => hle g (List.mem_of_mem_drop hg)) h2
        rw [← List.take_append_drop 8 grps]
        exact mapOption_append _ hm1 hm2

theorem hit_lane_eq {q pat : ℕ} {l_f e_f : ℕ → ℕ} {a i : ℕ}
    (hq : 3 ≤ q) (hq51 : q ≤ 52) (hpat_lt : ∀ r < q, pat <<< r < 2 ^ 128)
    (ha : 1 ≤ a ∧ a < q) (hl : l_f i < 2 ^ 32) (hi : i < NROW) :
    l_f i &&& (((W128 (fun j => pat <<< (e_f j % q))) >>> a) >>> (128 * i)) =
      l_f i &&& ((pat <<< (e_f i % q)) >>> a) := by
  apply Nat.eq_of_testBit_eq; intro u
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hu : u < 32
  · unfold W128
    rw [show a + (128 * i + u) = 128 * i + (a + u) by omega,
      word_testBit (fun j _ => hpat_lt _ (Nat.mod_lt _ (by omega))) hi (by omega)]
  · rw [Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_and, Bool.false_and]
theorem pop32Scalar_live_hit {q pat e d a : ℕ}
    (hq : 3 ≤ q) (hpat : modPatOk q pat) (ha : 1 ≤ a ∧ a < q) (hd : d ≤ 32) (hde : d ≤ e) :
    pop32Scalar (liveScalarW9 d e &&& ((pat <<< (e % q)) >>> a)) = cntW9 q (e - d) e a := by
  have hlt32 : liveScalarW9 d e &&& ((pat <<< (e % q)) >>> a) < 2 ^ 32 :=
    Nat.and_le_left.trans_lt (liveScalarW9_lt hd)
  rw [pop32Scalar_eq_card hlt32, cntW9]
  have hfilt : (range 32).filter (fun j => (liveScalarW9 d e &&& ((pat <<< (e % q)) >>> a)).testBit j) =
      (range d).filter (fun j => (e - j).Coprime W9 ∧ (e - j) % q = a) := by
    ext j; simp only [mem_filter, mem_range, Nat.testBit_and, Bool.and_eq_true]
    by_cases hj : j < 32
    · rw [liveScalarW9_bit hj hde]
      have hpbit := hpat ⟨e % q, Nat.mod_lt _ (by omega)⟩ ⟨a, ha.2⟩ ⟨j, hj⟩ ha.1
      dsimp only at hpbit; rw [hpbit, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨hjd, hcop⟩, hmod⟩
        refine ⟨hjd, hcop, ?_⟩
        have hje : j ≤ e := hjd.le.trans hde
        have hsum : e = (e - j) + j := (Nat.sub_add_cancel hje).symm
        have hme : e % q = ((e - j) % q + j % q) % q := by conv_lhs => rw [hsum, Nat.add_mod]
        have hmj : (j + a) % q = (a + j % q) % q := by rw [Nat.add_comm, Nat.add_mod, Nat.mod_eq_of_lt ha.2]
        rw [← hmod] at hme
        have h1 : (e - j) % q < q := Nat.mod_lt _ (by omega)
        have h2 : j % q < q := Nat.mod_lt _ (by omega)
        have hme2 : ((e - j) % q + j % q) % q = (a + j % q) % q := by rw [← hme, hmj]
        rw [add_mod_lt_eq h1 h2, add_mod_lt_eq ha.2 h2] at hme2
        split_ifs at hme2 <;> omega
      · rintro ⟨hjd, hcop, hmod⟩
        have hje : j ≤ e := hjd.le.trans hde
        refine ⟨hjd.trans_le hd, ⟨hjd, hcop⟩, ?_⟩
        have hsum : e = (e - j) + j := (Nat.sub_add_cancel hje).symm
        conv_rhs => rw [hsum, Nat.add_mod, hmod]
        rw [Nat.add_comm, Nat.add_mod, Nat.mod_eq_of_lt ha.2]
    · constructor
      · intro h; omega
      · intro h; omega
  rw [hfilt, window_count_eq e d hde (fun m => m.Coprime W9 ∧ m % q = a)]

theorem mapOption_imp {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α} {ys : List β},
      (∀ x ∈ xs, ∀ y, f x = some y → g x = some y) →
      mapOption f xs = some ys → mapOption g xs = some ys
  | [], ys, _, hf => by simpa [mapOption] using hf
  | x :: xs, ys, hfg, hf => by
    simp only [mapOption] at hf ⊢
    cases hfx : f x with
    | none => simp [hfx] at hf
    | some y =>
      cases hfxs : mapOption f xs with
      | none => simp [hfx, hfxs] at hf
      | some zs =>
        simp only [hfx, hfxs, Option.some.injEq] at hf; subst hf
        rw [hfg x (by simp) y hfx, mapOption_imp (fun a ha => hfg a (by simp [ha])) hfxs]

set_option maxRecDepth 200000 in
theorem extractRowForSpecF_sound {b : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 4)
    {sp : ModSpec} (hsv : SpecValid sp) (hq5 : 5 ≤ sp.q)
    {l_fn e_fn : ℕ → ℕ} {ps : List (ℕ × ℕ)} {out : List ℕ}
    (hpart : PassesPart sp.q l_fn e_fn ps)
    (hrun : extractRowForSpecF (mkRowMasks b) (ps.map fun x => (x.1, liveW9 x.1 x.2)) sp = some out) :
    extractRowForSpec (specGM (mkGroupMasks b) (mkGroupMasks (if b = 1 then 2 else 4)) sp)
      (ps.map fun x => (x.1, liveW9 x.1 x.2)) sp = some out := by
  unfold extractRowForSpecF at hrun
  by_cases hqle5 : sp.q ≤ 5
  · simp only [if_pos hqle5] at hrun
    have hgmw : (mkRowMasks b).gmW = mkGroupMasks (if b = 1 then 2 else 4) := rfl
    rw [specGM, if_pos hqle5, ← hgmw]
    exact hrun
  · simp only [if_neg hqle5] at hrun
    simp only [specGM, if_neg hqle5, extractRowForSpec]
    obtain ⟨fs, hflen, hfs_spec, _⟩ := hpart
    set lm := (ps.map fun x => (x.1, liveW9 x.1 x.2)).map fun p => (p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)
    have hlm_mem : ∀ p ∈ lm, ∃ l_f : ℕ → ℕ, p.1 = W128 l_f ∧ ∀ i < NROW, l_f i < 2 ^ 32 := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
      have htp : t < ps.length := by simpa [lm] using ht
      have htf : t < fs.length := by omega
      obtain ⟨hu, hd, hbd⟩ := hfs_spec t htp
      refine ⟨fun i => liveScalarW9 ((fs[t]'htf).2 i) ((fs[t]'htf).1 i), ?_, fun i hi => liveScalarW9_lt (hbd i hi).2.1⟩
      simp only [lm, List.getElem_map]
      rw [hu, hd, liveW9_eq (fun i hi => (hbd i hi).1) (fun i hi => (hbd i hi).2.1)]
    have hgm_eq : (mkRowMasks b).gm = mkGroupMasks b := rfl
    have hgmb_eq : (mkGroupMasks b).b = b := rfl
    cases hlm_eq : lm with
    | nil =>
      rw [hlm_eq] at hrun
      refine mapOption_imp (fun ⟨a0, a1, a2, a3⟩ _ y hy => ?_) hrun
      unfold sumGroupF at hy; simp only [List.foldl_nil] at hy
      rw [hgm_eq, fp4Fast_eq hb] at hy
      simp only [sumGroup, List.foldl_nil, hgmb_eq]; exact hy
    | cons p rest =>
      cases rest with
      | nil =>
        rcases p with ⟨l, maskQ⟩
        rw [hlm_eq] at hrun
        have hlen1 : ps.length = 1 := by
          have := congrArg List.length hlm_eq; simp [lm] at this; exact this
        have hfl1 : fs.length = 1 := by omega
        obtain ⟨hu0, hd0, hbd0⟩ := hfs_spec 0 (by omega)
        have hl_eq : l = W128 (fun i => liveScalarW9 ((fs[0]'(by omega)).2 i) ((fs[0]'(by omega)).1 i)) := by
          have h0 := congrArg (fun xs => xs.getD 0 (0, 0)) hlm_eq
          simp only [lm, List.map_map, List.getD_cons_zero] at h0
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map] at h0
          simp only [Function.comp_apply, Prod.mk.injEq] at h0
          rw [← h0.1, hu0, hd0, liveW9_eq (fun i hi => (hbd0 i hi).1) (fun i hi => (hbd0 i hi).2.1)]
        have hl_lt : ∀ i < NROW, liveScalarW9 ((fs[0]'(by omega)).2 i) ((fs[0]'(by omega)).1 i) < 2 ^ 32 :=
          fun i hi => liveScalarW9_lt (hbd0 i hi).2.1
        rw [show (mkRowMasks b).b = b from rfl] at hrun; split_ifs at hrun with hfast hsh2
        · obtain ⟨hb1, hq17, hphi64, hsh12⟩ := hfast
          rw [hb1] at hrun hgmb_eq ⊢
          have hmask_eq : maskQ = W128 (fun i => sp.patQ <<< ((fs[0]'(by omega)).1 i % sp.q)) := by
            have h0 := congrArg (fun xs => xs.getD 0 (0, 0)) hlm_eq
            simp only [lm, List.map_map, List.getD_cons_zero] at h0
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map] at h0
            simp only [Function.comp_apply, Prod.mk.injEq] at h0
            obtain ⟨_, hq51, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              hinv1, hinv2, hinv3, hbits, hqb, hpatsh, _, _⟩ := hsv
            rw [← h0.2, hu0, badP128_eq (fun i hi => (hbd0 i hi).1) (by omega) hq51 hinv1 hinv2 hinv3 hbits hqb hpatsh]
          obtain ⟨_, hq51, hodd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hel, _, _,
            _, _, _, _, _, _, hmkpat, hpatlt⟩ := hsv
          have hpatOk : modPatOk sp.q sp.patQ := modPatOk_of_eq (by omega) hmkpat
          have ha_ok : ∀ g ∈ classGroups sp, ∀ a ∈ [g.1, g.2.1, g.2.2.1, g.2.2.2], 1 ≤ a ∧ a < sp.q := by
            intro ⟨a0, a1, a2, a3⟩ hmem
            simp only [classGroups, List.mem_map, List.mem_range] at hmem
            obtain ⟨g, _, hgeq⟩ := hmem
            simp only [Prod.mk.injEq] at hgeq
            have hget : ∀ c, 1 ≤ (if c < sp.phi then elemIdx sp c else 1) ∧
                (if c < sp.phi then elemIdx sp c else 1) < sp.q := fun c => by
              by_cases hc : c < sp.phi
              · simp only [hc, ↓reduceIte]; have := hel c hc; exact ⟨this.1, this.2.1⟩
              · simp only [hc, ↓reduceIte]; omega
            intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl
            · rw [← hgeq.1]; exact hget _
            · rw [← hgeq.2.1]; exact hget _
            · rw [← hgeq.2.2.1]; exact hget _
            · rw [← hgeq.2.2.2]; exact hget _
          let cf : ℕ → ℕ → ℕ := fun a i =>
            cntW9 sp.q ((fs[0]'(by omega)).1 i - (fs[0]'(by omega)).2 i) ((fs[0]'(by omega)).1 i) a
          have hpop_a : ∀ g ∈ classGroups sp, ∀ a ∈ [g.1, g.2.1, g.2.2.1, g.2.2.2], ∀ i < NROW,
              pop32Scalar (liveScalarW9 ((fs[0]'(by omega)).2 i) ((fs[0]'(by omega)).1 i) &&&
                ((maskQ >>> a) >>> (128 * i))) = cf a i := fun g hg a ha i hi => by
            rw [hmask_eq, hit_lane_eq (l_f := fun j => liveScalarW9 ((fs[0]'(by omega)).2 j) ((fs[0]'(by omega)).1 j))
                (e_f := (fs[0]'(by omega)).1) (i := i) (by omega) hq51 hpatlt (ha_ok g hg a ha) (hl_lt i hi) hi,
              pop32Scalar_live_hit (by omega) hpatOk (ha_ok g hg a ha) (hbd0 i hi).2.1 (hbd0 i hi).2.2]
          have hle1 : ∀ g ∈ classGroups sp, ∀ a ∈ [g.1, g.2.1, g.2.2.1, g.2.2.2], ∀ i < NROW, cf a i ≤ 1 := fun _ _ _ _ i hi => by
            have hw32 : (fs[0]'(by omega)).1 i - ((fs[0]'(by omega)).1 i - (fs[0]'(by omega)).2 i) ≤ 32 := by
              rw [Nat.sub_sub_self (hbd0 i hi).2.2]; exact (hbd0 i hi).2.1
            exact cntW9_le_one_of_q17 hq17 hodd hw32
          have hcg16 : (classGroups sp).length ≤ 16 := by simp only [classGroups, List.length_map, List.length_range]; omega
          rw [hl_eq] at hrun ⊢
          have hres := fastGrpsB1_sound hsh12 hcg16 hl_lt hpop_a hle1 hrun
          refine mapOption_imp (fun ⟨a0, a1, a2, a3⟩ _ y hy => ?_) hres
          rw [hgmb_eq, sumGroup_singleton]; exact hy
        · refine mapOption_imp (fun ⟨a0, a1, a2, a3⟩ _ y hy => ?_) hrun
          obtain ⟨gf, hgf_eq, hgf_lt⟩ := extract4F_W128 b l maskQ a0 a1 a2 a3
          have h1 := congrArg (fp4FastV2 (mkRowMasks b) sp.shMin) hgf_eq
          have h2 := fp4FastV2_eq hb hsh2 hgf_lt
          have h3 := congrArg (foldAndPack4 sp.shMin b (getCM (mkGroupMasks b) sp.shMin))
            (hgf_eq.symm.trans ((congrArg (fun z => extract4F (mkRowMasks b) z maskQ a0 a1 a2 a3) hl_eq).trans
              ((extract4F_eq (b := b) hl_lt maskQ a0 a1 a2 a3).trans ((congrArg (fun z => extract4 z maskQ a0 a1 a2 a3) hl_eq.symm).trans
                (sumGroup_singleton l maskQ a0 a1 a2 a3).symm))))
          rw [hgmb_eq]; exact (h1.trans (h2.trans h3)).symm.trans hy
        · refine mapOption_imp (fun ⟨a0, a1, a2, a3⟩ _ y hy => ?_) hrun
          rw [hgm_eq, fp4Fast_eq hb] at hy
          have heq := (congrArg (fun z => extract4F (mkRowMasks b) z maskQ a0 a1 a2 a3) hl_eq).trans
            ((extract4F_eq (b := b) hl_lt maskQ a0 a1 a2 a3).trans ((congrArg (fun z => extract4 z maskQ a0 a1 a2 a3) hl_eq.symm).trans
              (sumGroup_singleton l maskQ a0 a1 a2 a3).symm))
          rw [hgmb_eq]; exact (congrArg (foldAndPack4 sp.shMin b (getCM (mkGroupMasks b) sp.shMin)) heq).symm.trans hy
      | cons p2 rest2 =>
        rw [hlm_eq] at hrun
        refine mapOption_imp (fun ⟨a0, a1, a2, a3⟩ _ y hy => ?_) hrun
        unfold sumGroupF at hy; rw [hgm_eq, fp4Fast_eq hb, sumGroupV2_eq a0 a1 a2 a3 _ 0 (hlm_eq ▸ hlm_mem)] at hy
        simp only [hgmb_eq]; exact hy

set_option maxRecDepth 200000 in
theorem extractOneRowF_to_All {b r : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 4) (hr : r < 234)
    {out : List (List ℕ)} (hrun : extractOneRowF (mkRowMasks b) allSpecs12 r = some out) :
    extractOneRowAllN (mkGroupMasks b) (mkGroupMasks (if b = 1 then 2 else 4)) r = some out := by
  unfold extractOneRowF at hrun
  unfold extractOneRowAllN
  obtain ⟨⟨v, pv, prev⟩, hre, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  dsimp only at hrun
  rw [hre]; simp only [Option.bind_some]
  obtain ⟨hv, hpv, hprev, hmono_e, hw_e⟩ := rowEnds_sound hr hre
  rw [hv] at hrun ⊢
  have heB : ∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i) ≤ BCUT := fun _ _ => min_le_left ..
  obtain ⟨_, _, hpv_eq, _⟩ := rowAnc_spec r (by omega)
  have hpvB : prev ≤ BCUT := by
    rw [hprev, hpv_eq]; unfold MicroGrid.left0; split_ifs
    · exact Nat.zero_le _
    · exact min_le_left ..
  have hpv_fn : ∀ i < NROW, (if i = 0 then prev else MicroGrid.endpoint0 (baseOrigin + r * NROW + (i - 1))) =
      MicroGrid.left0 (baseOrigin + r * NROW + i) := fun i _ => by
    split_ifs with hi0
    · subst hi0; rw [add_zero, hprev, hpv_eq]
    · unfold MicroGrid.left0; rw [ite_eq_right (by unfold baseOrigin; omega)]
      exact congrArg MicroGrid.endpoint0 (by omega)
  refine mapOption_imp (fun sp hsp y hy => ?_) hrun
  obtain ⟨qi, hqi, rfl⟩ := List.mem_iff_getElem.mp hsp
  have hqi12 : qi < 12 := by simpa [allSpecs12] using hqi
  have hspv := specValid_of_idx qi hqi12
  have hq5 : 5 ≤ allSpecs12[qi].q := by
    have hall : ∀ i (hi : i < allSpecs12.length), 5 ≤ allSpecs12[i].q := by decide
    exact hall qi hqi
  have hpart := rowPasses_part (q := allSpecs12[qi].q) heB hpvB
    (fun i hi => by rw [hpv_fn i hi]; exact hmono_e i hi)
    (fun i hi => by rw [hpv_fn i hi]; exact hw_e i hi)
  generalize rowPasses r (W128 (fun i => MicroGrid.endpoint0 (baseOrigin + r * NROW + i))) prev = ps at hpart hy ⊢
  exact extractRowForSpecF_sound hb hspv hq5 hpart hy

set_option maxRecDepth 200000 in
theorem extractOneRowF_append {rm : RowMasks} {s1 s2 : List ModSpec} {r : ℕ}
    {a1 a2 : List (List ℕ)}
    (h1 : extractOneRowF rm s1 r = some a1) (h2 : extractOneRowF rm s2 r = some a2) :
    extractOneRowF rm (s1 ++ s2) r = some (a1 ++ a2) := by
  unfold extractOneRowF at h1 h2 ⊢
  obtain ⟨⟨v, pv, prev⟩, hre, h1⟩ := Option.bind_eq_some_iff.mp h1
  rw [hre] at h2 ⊢
  exact mapOption_append _ h1 h2

theorem extractOneRowF_half_sound {rm : RowMasks} {b r : ℕ} (hrm : rm = mkRowMasks b)
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hbr : b = rowBits r) (hr : r < 234)
    {o0 o1 : Option (List (List ℕ))}
    (h0 : o0 = extractOneRowF rm spH0 r) (h1 : o1 = extractOneRowF rm spH1 r)
    (hs0 : o0.isSome = true) (hs1 : o1.isSome = true) :
    (∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i - 1) ≤ MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) ∧
    ∀ qi (hqi : qi < 12),
      RowModValid (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r
        (rowBitsOf (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r)
        ((o0.getD [] ++ o1.getD []).getD qi []) := by
  subst hrm
  cases o0 with
  | none => simp at hs0
  | some a0 =>
    cases o1 with
    | none => simp at hs1
    | some a1 =>
      have hc := extractOneRowF_append h0.symm h1.symm
      rw [show spH0 ++ spH1 = allSpecs12 from rfl] at hc
      have hs := extractOneRowAll_sound hbr (wideB_eq hb hbr) hr (extractOneRowF_to_All hb hr hc)
      exact ⟨hs.2.1, hs.2.2⟩

theorem extractOneRowF_quad_sound {rm : RowMasks} {b r : ℕ} (hrm : rm = mkRowMasks b)
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hbr : b = rowBits r) (hr : r < 234)
    {o0 o1 o2 o3 : Option (List (List ℕ))}
    (h0 : o0 = extractOneRowF rm spQ0 r) (h1 : o1 = extractOneRowF rm spQ1 r)
    (h2 : o2 = extractOneRowF rm spQ2 r) (h3 : o3 = extractOneRowF rm spQ3 r)
    (hs0 : o0.isSome = true) (hs1 : o1.isSome = true)
    (hs2 : o2.isSome = true) (hs3 : o3.isSome = true) :
    (∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i - 1) ≤ MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) ∧
    ∀ qi (hqi : qi < 12),
      RowModValid (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r
        (rowBitsOf (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r)
        ((o0.getD [] ++ o1.getD [] ++ o2.getD [] ++ o3.getD []).getD qi []) := by
  subst hrm
  cases o0 with
  | none => simp at hs0
  | some a0 =>
    cases o1 with
    | none => simp at hs1
    | some a1 =>
      cases o2 with
      | none => simp at hs2
      | some a2 =>
        cases o3 with
        | none => simp at hs3
        | some a3 =>
          have h01 := extractOneRowF_append h0.symm h1.symm
          have h012 := extractOneRowF_append h01 h2.symm
          have hc := extractOneRowF_append h012 h3.symm
          rw [show spQ0 ++ spQ1 ++ spQ2 ++ spQ3 = allSpecs12 from rfl] at hc
          have hs := extractOneRowAll_sound hbr (wideB_eq hb hbr) hr (extractOneRowF_to_All hb hr hc)
          exact ⟨hs.2.1, hs.2.2⟩

theorem extractOneRowF_single_sound {rm : RowMasks} {b r : ℕ} (hrm : rm = mkRowMasks b)
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hbr : b = rowBits r) (hr : r < 234)
    {o : Option (List (List ℕ))} (ho : o = extractOneRowF rm allSpecs12 r)
    (hs : o.isSome = true) :
    (∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i - 1) ≤ MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) ∧
    ∀ qi (hqi : qi < 12),
      RowModValid (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r
        (rowBitsOf (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r) ((o.getD []).getD qi []) := by
  subst hrm
  cases o with
  | none => simp at hs
  | some a =>
    have hres := extractOneRowAll_sound hbr (wideB_eq hb hbr) hr (extractOneRowF_to_All hb hr ho.symm)
    exact ⟨hres.2.1, hres.2.2⟩


end RowSieve
end F260

namespace F260
namespace F260Rows
open HistSieve RowSieve PackedWord Comp CompSlice

private def RowOk (r : ℕ) (row : List (List ℕ)) : Prop :=
  (∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i - 1) ≤
    MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) ∧
  ∀ qi (hqi : qi < 12),
    RowModValid (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r (rowBitsOf (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r) (row.getD qi [])

private def RowsFromOk : ℕ → List (List (List ℕ)) → Prop
  | _, [] => True
  | r, row :: rest => RowOk r row ∧ RowsFromOk (r + 1) rest

private theorem rowsFromOk_get :
    ∀ {start : ℕ} {rs : List (List (List ℕ))}, RowsFromOk start rs →
      ∀ i (hi : i < rs.length), RowOk (start + i) (rs.getD i [])
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | start, row :: rest, ⟨h0, _⟩, 0, _ => by simpa using h0
  | start, row :: rest, ⟨_, hr⟩, i + 1, hi => by
    have h := rowsFromOk_get hr i (Nat.lt_of_succ_lt_succ hi)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem kRowsAllSome : [
  rg0_v.isSome,
  rg1_v.isSome,
  rg2_v.isSome,
  rg3_v.isSome,
  rg4_v.isSome,
  rg5_v.isSome,
  rg6_v.isSome,
  rg7_v.isSome,
  rg8_v.isSome,
  rg9_v.isSome,
  rg10_v.isSome,
  rg11_v.isSome,
  rg12_v.isSome,
  rg13_v.isSome,
  rg14_v.isSome,
  rg15_v.isSome,
  rg16_v.isSome,
  rg17_v.isSome,
  rg18_v.isSome,
  rg19_v.isSome,
  rg20_v.isSome,
  rg21_v.isSome,
  rg22_v.isSome,
  rg23_v.isSome,
  rg24_v.isSome,
  rg25_v.isSome,
  rg26_v.isSome,
  rg27_v.isSome,
  rg28_v.isSome,
  rg29_v.isSome,
  rg30_v.isSome,
  rg31_v.isSome,
  rg32_v.isSome,
  rg33_v.isSome,
  rg34_v.isSome,
  rg35_v.isSome,
  rg36_v.isSome,
  rg37_v.isSome,
  rg38_v.isSome,
  rg39_v.isSome,
  rg40_v.isSome,
  rg41_v.isSome,
  rg42_v.isSome,
  rg43_v.isSome,
  rg44_v.isSome,
  rg45_v.isSome,
  rg46_v.isSome,
  rg47_v.isSome,
  rg48_v.isSome,
  rg49_v.isSome,
  rg50_v.isSome,
  rg51_v.isSome,
  rg52_v.isSome,
  rg53_v.isSome,
  rg54_v.isSome,
  rg55_v.isSome,
  rg56_v.isSome,
  rg57_v.isSome,
  rg58_v.isSome,
  rg59_v.isSome,
  rg60_v.isSome,
  rg61_v.isSome,
  rg62_v.isSome,
  rg63_v.isSome,
  rg64_v.isSome,
  rg65_v.isSome,
  rg66_v.isSome,
  rg67_v.isSome,
  rg68_v.isSome,
  rg69_v.isSome,
  rg70_v.isSome,
  rg71_v.isSome,
  rg72_v.isSome,
  rg73_v.isSome,
  rg74_v.isSome,
  rg75_v.isSome,
  rg76_v.isSome,
  rg77_v.isSome,
  rg78_v.isSome,
  rg79_v.isSome,
  rg80_v.isSome,
  rg81_v.isSome,
  rg82_v.isSome,
  rg83_v.isSome,
  rg84_v.isSome,
  rg85_v.isSome,
  rg86_v.isSome,
  rg87_v.isSome,
  rg88_v.isSome,
  rg89_v.isSome,
  rg90_v.isSome,
  rg91_v.isSome,
  rg92_v.isSome,
  rg93_v.isSome,
  rg94_v.isSome,
  rg95_v.isSome,
  rg96_v.isSome,
  rg97_v.isSome,
  rg98_v.isSome,
  rg99_v.isSome,
  rg100_v.isSome,
  rg101_v.isSome,
  rg102_v.isSome,
  rg103_v.isSome,
  rg104_v.isSome,
  rg105_v.isSome,
  rg106_v.isSome,
  rg107_v.isSome,
  rg108_v.isSome,
  rg109_v.isSome,
  rg110_v.isSome,
  rg111_v.isSome,
  rg112_v.isSome,
  rg113_v.isSome,
  rg114_v.isSome,
  rg115_v.isSome,
  rg116_v.isSome,
  rg117_v.isSome,
  rg118_v.isSome,
  rg119_v.isSome,
  rg120_v.isSome,
  rg121_v.isSome,
  rg122_v.isSome,
  rg123_v.isSome,
  rg124_v.isSome,
  rg125_v.isSome,
  rg126_v.isSome,
  rg127_v.isSome,
  rg128_v.isSome,
  rg129_v.isSome,
  rg130_v.isSome,
  rg131_v.isSome,
  rg132_v.isSome,
  rg133_v.isSome,
  rg134_v.isSome,
  rg135_v.isSome,
  rg136_v.isSome,
  rg137_v.isSome,
  rg138_v.isSome,
  rg139_v.isSome,
  rg140_v.isSome,
  rg141_v.isSome,
  rg142_v.isSome,
  rg143_v.isSome,
  rg144_v.isSome,
  rg145_v.isSome,
  rg146_v.isSome,
  rg147_v.isSome,
  rg148_v.isSome,
  rg149_v.isSome,
  rg150_v.isSome,
  rg151_v.isSome,
  rg152_v.isSome,
  rg153_v.isSome,
  rg154_v.isSome,
  rg155_v.isSome,
  rg156_v.isSome,
  rg157_v.isSome,
  rg158_v.isSome,
  rg159_v.isSome,
  rg160_v.isSome,
  rg161_v.isSome,
  rg162_v.isSome,
  rg163_v.isSome,
  rg164_v.isSome,
  rg165_v.isSome,
  rg166_v.isSome,
  rg167_v.isSome,
  rg168_v.isSome,
  rg169_v.isSome,
  rg170_v.isSome,
  rg171_v.isSome,
  rg172_v.isSome,
  rg173_v.isSome,
  rg174_v.isSome,
  rg175_v.isSome,
  rg176_v.isSome,
  rg177_v.isSome,
  rg178_v.isSome,
  rg179_v.isSome,
  rg180_v.isSome,
  rg181_v.isSome,
  rg182_v.isSome,
  rg183_v.isSome,
  rg184_v.isSome,
  rg185_v.isSome,
  rg186_v.isSome,
  rg187_v.isSome,
  rg188_v.isSome,
  rg189_v.isSome,
  rg190_v.isSome,
  rg191_v.isSome,
  rg192_v.isSome,
  rg193_v.isSome,
  rg194_v.isSome,
  rg195_v.isSome,
  rg196_0_v.isSome,
  rg196_1_v.isSome,
  rg197_0_v.isSome,
  rg197_1_v.isSome,
  rg198_0_v.isSome,
  rg198_1_v.isSome,
  rg199_0_v.isSome,
  rg199_1_v.isSome,
  rg200_0_v.isSome,
  rg200_1_v.isSome,
  rg201_0_v.isSome,
  rg201_1_v.isSome,
  rg202_0_v.isSome,
  rg202_1_v.isSome,
  rg203_0_v.isSome,
  rg203_1_v.isSome,
  rg204_0_v.isSome,
  rg204_1_v.isSome,
  rg205_0_v.isSome,
  rg205_1_v.isSome,
  rg206_0_v.isSome,
  rg206_1_v.isSome,
  rg207_0_v.isSome,
  rg207_1_v.isSome,
  rg208_0_v.isSome,
  rg208_1_v.isSome,
  rg209_0_v.isSome,
  rg209_1_v.isSome,
  rg210_0_v.isSome,
  rg210_1_v.isSome,
  rg211_0_v.isSome,
  rg211_1_v.isSome,
  rg212_0_v.isSome,
  rg212_1_v.isSome,
  rg213_0_v.isSome,
  rg213_1_v.isSome,
  rg214_0_v.isSome,
  rg214_1_v.isSome,
  rg215_0_v.isSome,
  rg215_1_v.isSome,
  rg216_0_v.isSome,
  rg216_1_v.isSome,
  rg217_0_v.isSome,
  rg217_1_v.isSome,
  rg218_0_v.isSome,
  rg218_1_v.isSome,
  rg219_0_v.isSome,
  rg219_1_v.isSome,
  rg220_0_v.isSome,
  rg220_1_v.isSome,
  rg221_0_v.isSome,
  rg221_1_v.isSome,
  rg222_0_v.isSome,
  rg222_1_v.isSome,
  rg223_0_v.isSome,
  rg223_1_v.isSome,
  rg223_2_v.isSome,
  rg223_3_v.isSome,
  rg224_0_v.isSome,
  rg224_1_v.isSome,
  rg224_2_v.isSome,
  rg224_3_v.isSome,
  rg225_0_v.isSome,
  rg225_1_v.isSome,
  rg225_2_v.isSome,
  rg225_3_v.isSome,
  rg226_0_v.isSome,
  rg226_1_v.isSome,
  rg226_2_v.isSome,
  rg226_3_v.isSome,
  rg227_0_v.isSome,
  rg227_1_v.isSome,
  rg227_2_v.isSome,
  rg227_3_v.isSome,
  rg228_0_v.isSome,
  rg228_1_v.isSome,
  rg228_2_v.isSome,
  rg228_3_v.isSome,
  rg229_0_v.isSome,
  rg229_1_v.isSome,
  rg229_2_v.isSome,
  rg229_3_v.isSome,
  rg230_0_v.isSome,
  rg230_1_v.isSome,
  rg230_2_v.isSome,
  rg230_3_v.isSome,
  rg231_0_v.isSome,
  rg231_1_v.isSome,
  rg231_2_v.isSome,
  rg231_3_v.isSome,
  rg232_0_v.isSome,
  rg232_1_v.isSome,
  rg232_2_v.isSome,
  rg232_3_v.isSome,
  rg233_0_v.isSome,
  rg233_1_v.isSome,
  rg233_2_v.isSome,
  rg233_3_v.isSome
].all id = true := by decide +kernel

private theorem bool_cons_all {b : Bool} {bs : List Bool}
    (h : (b :: bs).all id = true) : b = true ∧ bs.all id = true := by
  simp only [List.all_cons, id_eq, Bool.and_eq_true] at h; exact h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem allRows_ok : RowsFromOk 0 allRows234 := by
  have hs := kRowsAllSome
  unfold allRows234
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg0_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg1_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg2_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg3_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg4_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg5_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg6_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg7_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg8_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg9_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg10_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg11_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg12_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg13_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg14_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg15_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg16_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg17_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg18_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg19_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg20_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg21_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg22_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg23_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg24_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg25_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg26_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg27_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg28_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg29_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg30_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg31_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg32_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg33_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg34_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg35_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg36_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg37_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg38_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg39_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg40_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg41_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg42_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg43_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg44_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg45_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg46_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg47_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg48_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg49_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg50_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg51_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg52_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg53_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg54_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg55_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg56_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg57_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg58_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg59_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg60_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg61_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg62_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg63_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg64_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg65_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg66_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg67_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg68_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg69_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg70_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg71_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg72_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg73_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg74_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg75_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg76_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg77_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg78_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg79_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg80_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg81_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg82_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg83_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg84_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg85_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg86_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg87_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg88_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg89_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg90_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg91_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg92_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg93_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg94_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg95_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg96_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg97_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg98_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg99_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg100_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg101_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg102_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg103_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg104_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg105_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg106_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg107_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg108_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg109_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg110_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg111_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg112_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg113_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg114_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg115_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg116_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg117_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg118_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg119_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg120_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg121_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg122_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg123_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg124_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg125_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg126_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg127_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg128_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg129_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg130_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg131_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg132_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg133_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg134_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg135_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg136_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg137_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg138_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg139_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg140_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg141_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg142_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg143_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg144_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg145_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg146_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg147_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg148_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg149_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg150_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg151_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg152_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg153_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg154_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg155_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg156_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg157_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg158_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg159_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg160_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg161_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg162_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg163_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg164_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg165_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg166_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg167_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg168_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg169_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg170_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg171_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg172_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg173_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg174_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg175_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg176_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg177_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg178_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg179_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg180_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg181_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg182_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg183_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg184_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg185_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg186_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg187_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg188_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg189_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg190_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg191_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg192_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg193_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg194_eq.down hcur
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_single_sound rfl (Or.inl rfl) (by decide) (by decide) rg195_eq.down hcur
  clear hcur
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg196_0_eq.down rg196_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg197_0_eq.down rg197_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg198_0_eq.down rg198_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg199_0_eq.down rg199_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg200_0_eq.down rg200_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg201_0_eq.down rg201_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg202_0_eq.down rg202_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg203_0_eq.down rg203_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg204_0_eq.down rg204_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg205_0_eq.down rg205_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg206_0_eq.down rg206_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg207_0_eq.down rg207_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg208_0_eq.down rg208_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg209_0_eq.down rg209_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg210_0_eq.down rg210_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg211_0_eq.down rg211_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg212_0_eq.down rg212_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg213_0_eq.down rg213_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg214_0_eq.down rg214_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg215_0_eq.down rg215_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg216_0_eq.down rg216_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg217_0_eq.down rg217_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inl rfl)) (by decide) (by decide) rg218_0_eq.down rg218_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg219_0_eq.down rg219_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg220_0_eq.down rg220_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg221_0_eq.down rg221_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg222_0_eq.down rg222_1_eq.down hc0 hc1
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg223_0_eq.down rg223_1_eq.down rg223_2_eq.down rg223_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg224_0_eq.down rg224_1_eq.down rg224_2_eq.down rg224_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg225_0_eq.down rg225_1_eq.down rg225_2_eq.down rg225_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg226_0_eq.down rg226_1_eq.down rg226_2_eq.down rg226_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg227_0_eq.down rg227_1_eq.down rg227_2_eq.down rg227_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg228_0_eq.down rg228_1_eq.down rg228_2_eq.down rg228_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg229_0_eq.down rg229_1_eq.down rg229_2_eq.down rg229_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg230_0_eq.down rg230_1_eq.down rg230_2_eq.down rg230_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg231_0_eq.down rg231_1_eq.down rg231_2_eq.down rg231_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg232_0_eq.down rg232_1_eq.down rg232_2_eq.down rg232_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  obtain ⟨hc2, hs⟩ := bool_cons_all hs
  obtain ⟨hc3, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk] using extractOneRowF_quad_sound rfl (Or.inr (Or.inr rfl)) (by decide) (by decide) rg233_0_eq.down rg233_1_eq.down rg233_2_eq.down rg233_3_eq.down hc0 hc1 hc2 hc3
  clear hc0 hc1 hc2 hc3
  exact trivial

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rowsForMod_eq_map (qi : ℕ) :
    rowsForMod qi = allRows234.map (fun row => row.getD qi []) := by
  simp only [rowsForMod, allRows234, gR, gR2, gR4, List.map_cons, List.map_nil]

theorem allRows234_sound :
    allRows234.length = 234 ∧
    (∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1)) ∧
    ∀ qi (hqi : qi < 12),
      (rowsForMod qi).length = 234 ∧
      ∀ r < 234, RowModValid (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r (rowBitsOf (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r)
        ((rowsForMod qi).getD r []) := by
  have hlen : allRows234.length = 234 := rfl
  have hrow : ∀ r < 234, RowOk r (allRows234.getD r []) := fun r hr => by
    simpa using rowsFromOk_get allRows_ok r (hlen.symm ▸ hr)
  have hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1) :=
    mono_of_rows fun r hr => (hrow r hr).1
  refine ⟨hlen, hmono, fun qi hqi => ⟨by simp [rowsForMod_eq_map, hlen], fun r hr => ?_⟩⟩
  rw [List.getD_eq_getElem _ _ (by simp [rowsForMod_eq_map, hlen]; exact hr)]
  simp only [rowsForMod_eq_map, List.getElem_map]
  have hv := (hrow r hr).2 qi hqi
  rwa [List.getD_eq_getElem allRows234 [] (hlen.symm ▸ hr)] at hv

end F260Rows
end F260

namespace F260
namespace Certs
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

theorem hub_all_full : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ 7 →
    ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen9, hrows9⟩ := hmods 11 (by decide)
  exact checkU5_sound_full hmono hlen9 hrows9 kU12.down kU4.down kU3.down kU2.down kU1.down kU0.down

theorem hub_all : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
    ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k :=
  fun q a sh k hsh hk1 hkmax s hs =>
    hub_all_full q a sh k hsh hk1 (by split_ifs at hkmax <;> omega) s hs

theorem fco_base {d c0 : ℕ} {p0 : FCOpt}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hb : c0 ≤ nRowsF d)
    (heq : p0 = fC0 d c0) (hs : p0.isSome = true) :
    ∃ a0 pr0 pv0, p0 = some (a0, pr0, pv0, fCR p0) ∧
      FineChunkOk d 0 c0 a0 pr0 pv0 (fCR p0) := by
  cases p0 with
  | none => simp at hs
  | some v =>
    rcases v with ⟨a0, pr0, pv0, rs0⟩
    exact ⟨a0, pr0, pv0, rfl, extractFineChunkF_sound hd1 hd2 (by simpa using hb) (fineStateOk_zero hd1 hd2) heq.symm⟩

open F260.Fine35 in
theorem fco_step {d c1 c2 a1 pr1 pv1 : ℕ} {acc : List ℕ} {p1 p2 : FCOpt}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hb : c1 + c2 ≤ nRowsF d)
    (hp1 : p1 = some (a1, pr1, pv1, fCR p1))
    (h1 : FineChunkOk d 0 c1 a1 pr1 pv1 acc)
    (hstep : p2 = fCS d c2 c1 p1) (hs : p2.isSome = true) :
    ∃ a2 pr2 pv2, p2 = some (a2, pr2, pv2, fCR p2) ∧
      FineChunkOk d 0 (c1 + c2) a2 pr2 pv2 (acc ++ fCR p2) := by
  cases p2 with
  | none => simp at hs
  | some v =>
    rcases v with ⟨a2, pr2, pv2, rs2⟩
    rw [hp1] at hstep; simp only [fCS] at hstep
    have h2 := extractFineChunkF_sound hd1 hd2 (by simpa using hb) (by simpa using h1.1) hstep.symm
    exact ⟨a2, pr2, pv2, rfl, fineChunkOk_append h1 (by simpa [fCR, Nat.zero_add] using h2)⟩



end Certs
end F260
