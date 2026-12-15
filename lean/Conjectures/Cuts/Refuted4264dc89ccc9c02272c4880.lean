import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.ModEq

namespace G84
def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

def low (k : ℕ) := (1 <<< k) - 1

def grid (d : ℕ) := repMask d ((262988 / d).log2 + 1)

def row (d : ℕ) :=
  (grid d &&& (low 262988 ^^^ low (d+1))) |||
  ((grid d <<< (262988 % d)) &&& low (262988-d))

def sieve (i : ℕ) : ℕ → ℕ
  | 0 => row i
  | k+1 => sieve i k ||| sieve (i+2^k) k

def good := (low 262969 ^^^ low 20) &&& (low 262988 ^^^ sieve 2 9)

def tally (x r : ℕ) :=
  ((x &&& (repMask 84 12 <<< r)) % (1 <<< 262988) % (2^84-1) * 2^(84-r)) % (2^84-1)

def checkPairs (x : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => checkPairs x r && (tally x r == tally x (42+r))

theorem certificate : checkPairs good 42 = true := by exact Eq.refl true

theorem low_bit (k p : ℕ) : (low k).testBit p = decide (p < k) := by
  simp [low, Nat.shiftLeft_eq]

theorem grid_bit {d p : ℕ} (hd : 0 < d) (hp : p ≤ 262988) :
    (grid d).testBit p = true ↔ d ∣ p := by
  have h : 262988 < d * 2^((262988 / d).log2 + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp Nat.lt_log2_self
  rw [grid, testBit_repMask d hd, decide_eq_true_eq]
  exact and_iff_left (lt_of_le_of_lt hp h)

theorem rev_bit {d p : ℕ} (hd : 0 < d) (hp : p ≤ 262988) :
    (grid d <<< (262988 % d)).testBit p = true ↔ d ∣ 262988 - p := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, grid_bit hd (by omega)]
  have hm := Nat.mod_add_div 262988 d
  have hl := Nat.mod_lt 262988 hd
  constructor
  · rintro ⟨h, hdiv⟩
    have hle : p - 262988 % d ≤ d * (262988 / d) := by omega
    have he : 262988 - p = d * (262988 / d) - (p - 262988 % d) := by omega
    rw [he]
    exact (Nat.dvd_sub_iff_right hle (dvd_mul_right d _)).mpr hdiv
  · intro hdiv
    have hle : 262988 - p ≤ d * (262988 / d) := by
      obtain ⟨q, hq⟩ := hdiv
      have hq' : q ≤ 262988 / d := (Nat.le_div_iff_mul_le hd).mpr (by
        rw [Nat.mul_comm]; omega)
      rw [hq]
      exact Nat.mul_le_mul_left d hq'
    have he : p - 262988 % d = d * (262988 / d) - (262988 - p) := by omega
    refine ⟨by omega, ?_⟩
    rw [he]
    exact (Nat.dvd_sub_iff_right hle (dvd_mul_right d _)).mpr hdiv

def bad (p d : ℕ) := (d ∣ p ∧ d < p) ∨ (d ∣ 262988-p ∧ d < 262988-p)

theorem row_bit {d p : ℕ} (hd : 2 ≤ d) (hp : p < 262988) :
    (row d).testBit p = true ↔ bad p d := by
  simp only [row, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, low_bit,
    hp, decide_true, Bool.or_eq_true, Bool.and_eq_true, grid_bit (by omega : 0 < d) hp.le,
    rev_bit (by omega : 0 < d) hp.le, decide_eq_true_eq, bad]
  have h1 : (true ^^ decide (p < d+1)) = true ↔ d < p := by
    by_cases h : p < d+1 <;> simp [h] <;> omega
  rw [h1, show p < 262988-d ↔ d < 262988-p by omega]

theorem sieve_bit {p : ℕ} (hp : p < 262988) (k i : ℕ) (hi : 2 ≤ i) :
    (sieve i k).testBit p = true ↔ ∃ d, i ≤ d ∧ d < i + 2^k ∧ bad p d := by
  induction k generalizing i with
  | zero =>
    rw [sieve, row_bit hi hp, pow_zero]
    constructor
    · exact fun h => ⟨i, le_rfl, by omega, h⟩
    · rintro ⟨d, hd, hl, hb⟩
      rwa [show i = d by omega]
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih i hi, ih _ (hi.trans (Nat.le_add_right _ _)), pow_succ]
    constructor
    · rintro (⟨d, h, h', hb⟩ | ⟨d, h, h', hb⟩) <;> exact ⟨d, by omega, by omega, hb⟩
    · rintro ⟨d, h, h', hb⟩
      by_cases hmid : d < i + 2^k
      · exact Or.inl ⟨d, h, hmid, hb⟩
      · exact Or.inr ⟨d, by omega, by omega, hb⟩

theorem small_factor {p : ℕ} (hp : 2 ≤ p) (hl : p ≤ 262988) (hc : ¬ Nat.Prime p) :
    ∃ d, 2 ≤ d ∧ d < 514 ∧ d ∣ p ∧ d < p := by
  refine ⟨p.minFac, (Nat.minFac_prime (by omega : p ≠ 1)).two_le, ?_,
    Nat.minFac_dvd p, (Nat.not_prime_iff_minFac_lt hp).mp hc⟩
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  by_contra! h
  have ht := Nat.mul_le_mul h h
  rw [sq] at hs
  omega

theorem both_prime {p : ℕ} (hp : 19 < p) (hl : p+19 < 262988) :
    ¬ (sieve 2 9).testBit p = true ↔ Nat.Prime p ∧ Nat.Prime (262988-p) := by
  rw [sieve_bit (by omega : p < 262988) 9 2 le_rfl]
  constructor
  · intro h
    constructor
    · by_contra hc
      obtain ⟨d, h1, h2, h3⟩ := small_factor (by omega) (by omega) hc
      exact h ⟨d, h1, h2, Or.inl h3⟩
    · by_contra hc
      obtain ⟨d, h1, h2, h3⟩ := small_factor (by omega) (by omega) hc
      exact h ⟨d, h1, h2, Or.inr h3⟩
  · rintro ⟨h, h'⟩ ⟨d, hd, _, (⟨h1,h2⟩ | ⟨h1,h2⟩)⟩
    · exact Nat.not_prime_of_dvd_of_lt h1 hd h2 h
    · exact Nat.not_prime_of_dvd_of_lt h1 hd h2 h'

theorem good_bit {p : ℕ} (hp : p < 262988) :
    good.testBit p = true ↔
      19 < p ∧ p+19 < 262988 ∧ Nat.Prime p ∧ Nat.Prime (262988-p) := by
  rw [good, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, low_bit, low_bit,
    low_bit, Bool.and_eq_true]
  by_cases h : 19 < p
  · by_cases hl : p+19 < 262988
    · simp [h, hl, hp, show p < 262969 by omega, show ¬p < 20 by omega,
        ← both_prime h hl]
    · simp [hl, show ¬p < 262969 by omega, show ¬p < 20 by omega]
  · simp [h, show p < 262969 by omega, show p < 20 by omega]

open Finset

theorem bits_sum (x n : ℕ) :
    x % 2^n = ∑ p ∈ range n, if x.testBit p then 2^p else 0 := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ← ih, pow_succ]
    have hm := Nat.mod_add_div (x % (2^n * 2)) (2^n)
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at hm
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : x / 2^n % 2 = 1
    · simpa [h] using hm.symm
    · have h0 : x / 2^n % 2 = 0 := by omega
      simpa [h0] using hm.symm

def picks (x : ℕ) := (range 262988).filter fun p => x.testBit p = true

theorem mask_sum (x r : ℕ) (hr : r < 84) :
    (x &&& (repMask 84 12 <<< r)) % (1 <<< 262988) =
      ∑ p ∈ (picks x).filter (fun p => p % 84 = r), 2^p := by
  rw [Nat.shiftLeft_eq 1 262988, one_mul, bits_sum, picks, filter_filter, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h := mem_range.mp hp
  have he : (repMask 84 12 <<< r).testBit p = true ↔ p % 84 = r := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      testBit_repMask 84 (by omega), decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
    omega
  simp only [Nat.testBit_and, Bool.and_eq_true, he]

theorem weight_one (p r : ℕ) (hp : p % 84 = r) :
    2^p * 2^(84-r) ≡ 1 [MOD 2^84-1] := by
  rw [← pow_add, show p+(84-r) = 84*(p / 84+1) by omega, pow_mul]
  have he : 2^84 ≡ 1 [MOD 2^84-1] := by exact Eq.refl 1
  simpa only [one_pow] using he.pow (p / 84+1)

theorem tally_card (x r : ℕ) (hr : r < 84) :
    tally x r = ((picks x).filter fun p => p % 84 = r).card := by
  rw [tally, Nat.mod_mul_mod, mask_sum x r hr, sum_mul]
  let s := (picks x).filter fun p => p % 84 = r
  have hs : s.card < 2^84-1 := by
    have hl : s.card ≤ 262988 :=
      (card_filter_le _ _).trans ((card_filter_le _ _).trans (le_of_eq (card_range _)))
    omega
  have he : (∑ p ∈ s, 2^p * 2^(84-r)) ≡ ∑ _p ∈ s, 1 [MOD 2^84-1] := by
    apply Nat.ModEq.sum
    intro p hp
    exact weight_one p r (mem_filter.mp hp).2
  rw [sum_const, smul_eq_mul, mul_one] at he
  exact Eq.trans he (Nat.mod_eq_of_lt hs)

theorem paired (x k : ℕ) (h : checkPairs x k = true) :
    ∀ r < k, tally x r = tally x (42+r) := by
  induction k with
  | zero => intro r hr; omega
  | succ k ih =>
    rw [checkPairs, Bool.and_eq_true, beq_iff_eq] at h
    intro r hr
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hl | rfl
    · exact ih h.1 r hl
    · exact h.2

theorem cancel (x : ℕ) (hc : checkPairs x 42 = true) (z : ℂ) (hz : IsPrimitiveRoot z 84) :
    ∑ p ∈ picks x, z^p = 0 := by
  have hneg : z^42 = -1 := by
    have hs : (z^42)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
    exact (sq_eq_one_iff.mp hs).resolve_left fun h =>
      (by omega : ¬ 84 ∣ 42) (hz.dvd_of_pow_eq_one 42 h)
  have hh : ∀ r < 84, (∑ p ∈ (picks x).filter (fun p => p % 84 = r), z^p) =
      tally x r • z^r := by
    intro r hr
    rw [tally_card x r hr, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    rw [← (mem_filter.mp hp).2, hz.eq_orderOf, pow_mod_orderOf]
  have hm : ∀ p ∈ picks x, p % 84 ∈ range 84 :=
    fun p _ => mem_range.mpr (Nat.mod_lt p (by omega))
  rw [← sum_fiberwise_of_maps_to (g := fun p => p % 84) hm,
    show 84 = 42+42 by rfl, sum_range_add, ← sum_add_distrib]
  apply sum_eq_zero
  intro r hr
  have h := mem_range.mp hr
  rw [hh r (by omega), hh (42+r) (by omega), paired x 42 hc r h,
    pow_add, hneg, neg_one_mul, smul_neg, add_neg_cancel]

theorem witness (z : ℂ) (hz : IsPrimitiveRoot z 84) :
    (∑ p ∈ (range 262988).filter (fun p =>
      19 < p ∧ p+19 < 262988 ∧ Nat.Prime p ∧ Nat.Prime (262988-p)), z^p) = 0 := by
  have he : (range 262988).filter (fun p =>
      19 < p ∧ p+19 < 262988 ∧ Nat.Prime p ∧ Nat.Prime (262988-p)) = picks good := by
    exact filter_congr fun p hp => (good_bit (mem_range.mp hp)).symm
  rw [he]
  exact cancel good certificate z hz

end G84

theorem Conjectures.Cuts.Refuted4264dc89ccc9c02272c4880 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n + 1
      let R := fun i p : ℕ => k < p ∧ p+k < n ∧ Nat.Prime p ∧ Nat.Prime (n+6*i-p)
      let A := (Finset.range n).filter (R 0)
      ∀ m : ℕ, 64 ≤ m → m ≤ k^2 → ∀ z : ℂ, IsPrimitiveRoot z m →
        (∑ p ∈ A, z^p) ≠ 0) := by
  intro h
  have hlog : Nat.log 2 262988 = 18 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  have hn := h 262988 (by omega) ⟨131494, rfl⟩
  rw [hlog] at hn
  have hz := Complex.isPrimitiveRoot_exp 84 (by omega)
  exact hn 84 (by omega) (by omega) _ hz (G84.witness _ hz)
