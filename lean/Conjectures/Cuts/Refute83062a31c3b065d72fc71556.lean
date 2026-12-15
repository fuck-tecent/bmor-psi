import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace Septic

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


def N : ℕ := 286020

def low (n : ℕ) := (1 <<< n) - 1

def row (d : ℕ) : ℕ :=
  repMask d (Nat.log 2 (N / d) + 1) <<< (2*d)

def revRow (d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (N / d) + 1) <<< (N % d)) &&& low (N + 1 - 2*d)

def sieve (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sieve f k ||| f (k+2)

def primeBits := (low N ^^^ 7) ^^^ (sieve row 534 &&& (low N ^^^ 7))
def pairs := primeBits &&& (low (N-1) ^^^ (sieve revRow 534 &&& low (N-1)))

structure Seven where
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
  b5 : ℕ
  b6 : ℕ

def roll (w : ℕ) (s : Seven) : Seven :=
  let a0 := (s.b0 <<< w) ||| low w
  let a1 := s.b1 <<< w
  let a2 := s.b2 <<< w
  let a3 := s.b3 <<< w
  let a4 := s.b4 <<< w
  let a5 := s.b5 <<< w
  let a6 := s.b6 <<< w
  ⟨(s.b0 &&& a0) ||| (s.b1 &&& a6) ||| (s.b2 &&& a5) ||| (s.b3 &&& a4) ||| (s.b4 &&& a3) ||| (s.b5 &&& a2) ||| (s.b6 &&& a1),
   (s.b0 &&& a1) ||| (s.b1 &&& a0) ||| (s.b2 &&& a6) ||| (s.b3 &&& a5) ||| (s.b4 &&& a4) ||| (s.b5 &&& a3) ||| (s.b6 &&& a2),
   (s.b0 &&& a2) ||| (s.b1 &&& a1) ||| (s.b2 &&& a0) ||| (s.b3 &&& a6) ||| (s.b4 &&& a5) ||| (s.b5 &&& a4) ||| (s.b6 &&& a3),
   (s.b0 &&& a3) ||| (s.b1 &&& a2) ||| (s.b2 &&& a1) ||| (s.b3 &&& a0) ||| (s.b4 &&& a6) ||| (s.b5 &&& a5) ||| (s.b6 &&& a4),
   (s.b0 &&& a4) ||| (s.b1 &&& a3) ||| (s.b2 &&& a2) ||| (s.b3 &&& a1) ||| (s.b4 &&& a0) ||| (s.b5 &&& a6) ||| (s.b6 &&& a5),
   (s.b0 &&& a5) ||| (s.b1 &&& a4) ||| (s.b2 &&& a3) ||| (s.b3 &&& a2) ||| (s.b4 &&& a1) ||| (s.b5 &&& a0) ||| (s.b6 &&& a6),
   (s.b0 &&& a6) ||| (s.b1 &&& a5) ||| (s.b2 &&& a4) ||| (s.b3 &&& a3) ||| (s.b4 &&& a2) ||| (s.b5 &&& a1) ||| (s.b6 &&& a0)⟩

def scan : ℕ → Seven
  | 0 => ⟨low N ^^^ primeBits, primeBits, 0, 0, 0, 0, 0⟩
  | k+1 => roll (2^k) (scan k)

def ranks : Seven :=
  let s := scan 19
  ⟨(s.b0 <<< 1) ||| 1, s.b1 <<< 1, s.b2 <<< 1, s.b3 <<< 1,
    s.b4 <<< 1, s.b5 <<< 1, s.b6 <<< 1⟩

def Seven.get (s : Seven) (j : ℕ) : ℕ :=
  if j == 0 then s.b0 else if j == 1 then s.b1 else if j == 2 then s.b2 else if j == 3 then s.b3 else if j == 4 then s.b4 else if j == 5 then s.b5 else s.b6

def stripe : ℕ → ℕ
  | 0 => low 14
  | k+1 =>
    let a := stripe k
    a ||| (a <<< (98 * 2^k))

def bits (i j : ℕ) := pairs &&& (stripe 12 <<< (14*i)) &&& ranks.get j

def pop : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | k+1, x =>
    if x == 0 then 0 else
      let y := x >>> (2^k)
      let z := x &&& low (2^k)
      pop k (z ^^^ y) + 2 * pop k (z &&& y)

def count (i j : ℕ) := pop 19 (bits i j)

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k+1, f => every k f && f k

def entries : List ℕ := [188, 210, 194, 205, 191, 181, 165, 180, 187, 185, 172, 205, 185, 194, 208, 167, 183, 184, 169, 196, 201, 185, 192, 196, 177, 179, 206, 199, 195, 190, 182, 189, 176, 174, 184, 185, 166, 173, 172, 183, 200, 193, 190, 164, 194, 183, 192, 178, 189]
def entry (i j : ℕ) := entries[i*7+j]?.getD 0

def nextMask (j : ℕ) :=
  ((ranks.get j &&& (low N ^^^ primeBits)) |||
   (ranks.get ((j+6) % 7) &&& primeBits)) <<< 1 ||| (if j == 0 then 1 else 0)

def rankCheck := every 7 (fun j => ranks.get j == nextMask j)
def cardCheck := every 7 (fun i => every 7 (fun j => count i j == entry i j))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked : (rankCheck && cardCheck) = true := by rfl

theorem low_bit (n i : ℕ) : (low n).testBit i = decide (i < n) := by
  simp [low, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

theorem sieve_bit (f : ℕ → ℕ) (i k : ℕ) :
    (sieve f k).testBit i = true ↔ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ (f d).testBit i = true := by
  induction k with
  | zero => simp [sieve]; omega
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨d,a,b,c⟩|h)
      · exact ⟨d,a,by omega,c⟩
      · exact ⟨k+2,by omega,by omega,h⟩
    · rintro ⟨d,a,b,c⟩
      by_cases hd : d = k+2
      · subst d; exact Or.inr c
      · exact Or.inl ⟨d,a,by omega,c⟩

theorem bound {d : ℕ} (hd : 2 ≤ d) : N < d * 2 ^ (Nat.log 2 (N / d) + 1) := by
  rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul (by omega)]
  exact Nat.lt_pow_succ_log_self (by omega) _

theorem row_bit {d i : ℕ} (hd : 2 ≤ d) (hi : i ≤ N) :
    (row d).testBit i = true ↔ d ∣ i ∧ 2*d ≤ i := by
  have hb := bound hd
  simp only [row, Nat.testBit_shiftLeft, testBit_repMask d (by omega),
    Bool.and_eq_true, decide_eq_true_eq]
  by_cases he : 2*d ≤ i
  · rw [Nat.dvd_sub_iff_left he (dvd_mul_left d 2)]
    exact ⟨fun h => ⟨h.2.1,he⟩,fun h => ⟨he,h.1,by omega⟩⟩
  · simp [he]

theorem rev_bit {d i : ℕ} (hd : 2 ≤ d) (hi : i ≤ N) :
    (revRow d).testBit i = true ↔ d ∣ N-i ∧ 2*d ≤ N-i := by
  have hb := bound hd
  simp only [revRow, Nat.testBit_and, low_bit, Nat.testBit_shiftLeft,
    testBit_repMask d (by omega), Bool.and_eq_true, decide_eq_true_eq]
  rw [← Nat.modEq_iff_dvd' hi]
  constructor
  · rintro ⟨⟨hle,hdiv,_⟩,hlt⟩
    have ha := (Nat.modEq_iff_dvd' hle).mpr hdiv
    exact ⟨ha.symm.trans (Nat.mod_mod N d),by omega⟩
  · rintro ⟨he,hge⟩
    have hv : i % d = N % d := he
    have hle : N % d ≤ i := hv ▸ Nat.mod_le i d
    exact ⟨⟨hle, (Nat.modEq_iff_dvd' hle).mp ((show N % d ≡ N [MOD d] from
      Nat.mod_mod N d).trans he.symm),by omega⟩,by omega⟩

theorem composite {x : ℕ} (hx : 2 ≤ x) (hb : x ≤ N) :
    ¬ Nat.Prime x ↔ ∃ d, 2 ≤ d ∧ d ≤ 535 ∧ d ∣ x ∧ 2*d ≤ x := by
  constructor
  · intro h
    have hd := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) h
    have h2 := Nat.mul_le_mul_right x.minFac hd
    rw [sq] at hs
    refine ⟨x.minFac,hd,?_,Nat.minFac_dvd x,by omega⟩
    by_contra! hg
    have h3 := Nat.mul_le_mul hg.le hg.le
    unfold N at hb
    omega
  · rintro ⟨d,hd,_,hdiv,hb'⟩
    exact Nat.not_prime_of_dvd_of_lt hdiv hd (by omega)

theorem prime_bit (i : ℕ) :
    primeBits.testBit i = true ↔ 3 ≤ i ∧ i < N ∧ Nat.Prime i := by
  have hn : 3 ≤ N := by unfold N; omega
  have ha : (7 : ℕ).testBit i = decide (i < 3) := low_bit 3 i
  simp only [primeBits, Nat.testBit_xor, Nat.testBit_and, low_bit, ha]
  by_cases h : 3 ≤ i ∧ i < N
  · have hx : (sieve row 534).testBit i = true ↔ ¬ Nat.Prime i := by
      rw [sieve_bit, composite (by omega) h.2.le]
      exact exists_congr fun d => and_congr_right fun hd =>
        and_congr_right fun _ => row_bit hd h.2.le
    simp [h.1, h.2, Nat.not_lt.mpr h.1, Bool.eq_false_iff, hx]
  · by_cases he : i < 3
    · simp [he, show i < N by omega, Nat.not_le.mpr he]
    · simp [he, show ¬ i < N by omega]

theorem pair_bit (i : ℕ) :
    pairs.testBit i = true ↔ 3 ≤ i ∧ i < N ∧ Nat.Prime i ∧ Nat.Prime (N-i) := by
  simp only [pairs, Nat.testBit_and, Bool.and_eq_true, prime_bit, Nat.testBit_xor, low_bit]
  by_cases h : i < N-1
  · have hx : (sieve revRow 534).testBit i = true ↔ ¬ Nat.Prime (N-i) := by
      rw [sieve_bit, composite (by omega) (Nat.sub_le N i)]
      exact exists_congr fun d => and_congr_right fun hd =>
        and_congr_right fun _ => rev_bit hd (by omega)
    simp [h, Bool.eq_false_iff, hx, and_assoc]
  · have hp : ¬ Nat.Prime (N-i) := fun e => by have := e.two_le; omega
    simp [h,hp]

theorem every_true {f : ℕ → Bool} {k : ℕ} (h : every k f = true) :
    ∀ i, i < k → f i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [every, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
    · exact he.symm ▸ h.2
    · exact ih h.1 i hl

theorem rank_eq (j : ℕ) (hj : j < 7) : ranks.get j = nextMask j :=
  eq_of_beq (every_true (Eq.mp (Bool.and_eq_true rankCheck cardCheck) checked).1 j hj)

theorem count_eq (i j : ℕ) (hi : i < 7) (hj : j < 7) : count i j = entry i j :=
  eq_of_beq (every_true (every_true (Eq.mp (Bool.and_eq_true rankCheck cardCheck) checked).2 i hi) j hj)

def rk (i : ℕ) := ((Finset.Ico 3 i).filter Nat.Prime).card

theorem rk_succ (i : ℕ) :
    rk (i+1) = rk i + if 3 ≤ i ∧ Nat.Prime i then 1 else 0 := by
  unfold rk
  by_cases h : 3 ≤ i ∧ Nat.Prime i
  · rw [ite_eq_left h]
    have he : (Finset.Ico 3 (i+1)).filter Nat.Prime =
        insert i ((Finset.Ico 3 i).filter Nat.Prime) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
      by_cases hx : x = i
      · subst x; simp [h.1,h.2]
      · rw [or_iff_right hx, show x < i+1 ↔ x < i by omega]
    rw [he, Finset.card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h, Nat.add_zero ((Finset.Ico 3 i).filter Nat.Prime).card]
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    by_cases hx : x = i
    · subst x; simp [h]
    · rw [show x < i+1 ↔ x < i by omega]

theorem next_bit (j i : ℕ) (hi : i < N) :
    (nextMask j).testBit (i+1) = true ↔
    (if 3 ≤ i ∧ Nat.Prime i then ranks.get ((j+6) % 7) else ranks.get j).testBit i = true := by
  have h1 : (1 : ℕ).testBit (i+1) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
  have h2 : (if j == 0 then 1 else 0 : ℕ).testBit (i+1) = false := by
    split <;> simp [h1]
  simp only [nextMask, Nat.testBit_or, Nat.testBit_shiftLeft, h2, Nat.testBit_and,
    Nat.testBit_xor, low_bit, hi, decide_true, Nat.add_sub_cancel, Bool.or_false,
    show 1 ≤ i+1 by omega, Bool.true_and]
  by_cases h : 3 ≤ i ∧ Nat.Prime i
  · have hb := (prime_bit i).mpr ⟨h.1,hi,h.2⟩
    simp [hb,h]
  · have hb : primeBits.testBit i = false := by simp [Bool.eq_false_iff, prime_bit, hi,h]
    simp [hb,h]

theorem ranks_bit (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < 7) :
    (ranks.get j).testBit i = true ↔ rk i % 7 = j := by
  induction i generalizing j with
  | zero =>
    rw [rank_eq j hj]
    simp only [nextMask, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
    split <;> simp_all [rk]; omega
  | succ i ih =>
    have hi' : i < N := by omega
    rw [rank_eq j hj, next_bit j i hi', rk_succ]
    split
    · rw [ih hi' _ (by omega)]
      omega
    · rw [ih hi' _ hj,Nat.add_zero]

open Finset

theorem stripe_bit (k x : ℕ) :
    (stripe k).testBit x = true ↔ x % 98 < 14 ∧ x < 98 * 2^k := by
  induction k generalizing x with
  | zero =>
    simp only [stripe, low_bit, decide_eq_true_eq, pow_zero,mul_one]
    omega
  | succ k ih =>
    have ha : 98 * 2^(k+1) = 98 * 2^k + 98 * 2^k := by
      rw [pow_succ, mul_two, mul_add]
    simp only [stripe, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, ha]
    by_cases hx : 98 * 2^k ≤ x
    · have he : (x - 98 * 2^k) % 98 = x % 98 := by
        have h := Nat.sub_add_cancel hx
        calc
          _ = (x - 98 * 2^k + 98 * 2^k) % 98 := by rw [Nat.add_mul_mod_self_left]
          _ = _ := congrArg (· % 98) h
      rw [he]; omega
    · omega

theorem stripe_row {i x : ℕ} (hi : i < 7) (hx : x < N) :
    (stripe 12 <<< (14*i)).testBit x = true ↔ x/14 % 7 = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, stripe_bit]
  unfold N at hx
  norm_num
  omega

theorem pop_sum (k x : ℕ) :
    pop k x = ∑ i ∈ range (2^k), (x.testBit i).toNat := by
  induction k generalizing x with
  | zero =>
    simp [pop, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> rfl
  | succ k ih =>
    rw [pop]
    split
    · rename_i he
      have hx : x = 0 := eq_of_beq he
      simp [hx]
    · dsimp only
      rw [ih, ih, Finset.mul_sum, ← sum_add_distrib, pow_succ, mul_two,
        sum_range_add, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, low_bit,
        hin, decide_true, Bool.and_true]
      cases x.testBit i <;> cases x.testBit (2^k + i) <;> rfl

def selections (i j : ℕ) :=
  (((Ico 3 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (N-p))).filter
    (fun p => p/14 % 7 = i ∧ rk p % 7 = j))

theorem bits_iff (i j x : ℕ) (hi : i < 7) (hj : j < 7) :
    (bits i j).testBit x = true ↔ x ∈ selections i j := by
  simp only [bits, Nat.testBit_and, Bool.and_eq_true, pair_bit, selections, mem_filter, mem_Ico]
  by_cases hx : x < N
  · rw [stripe_row hi hx, ranks_bit x hx j hj]
    simp only [and_assoc]
  · simp [hx]

theorem selections_card (i j : ℕ) (hi : i < 7) (hj : j < 7) :
    (selections i j).card = entry i j := by
  rw [← count_eq i j hi hj, count, pop_sum]
  have he : selections i j = (range (2^19)).filter
      (fun x => (bits i j).testBit x = true) := by
    ext x
    rw [mem_filter, bits_iff i j x hi hj, mem_range]
    refine ⟨fun hx => ⟨?_, hx⟩, And.right⟩
    have hx' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
    unfold N at hx'
    norm_num
    omega
  rw [he,card_filter]
  apply sum_congr rfl
  intro x _
  cases (bits i j).testBit x <;> rfl

open Polynomial Matrix

theorem cubic_obstruction {K : Type} [Field K] (M : Matrix (Fin 7) (Fin 7) K)
    (a b c : K) (v : Fin 7 → K) (hv : v ≠ 0)
    (he : M *ᵥ (M *ᵥ (M *ᵥ v)) + a • (M *ᵥ (M *ᵥ v)) + b • (M *ᵥ v) + c • v = 0) :
    ¬ Irreducible M.charpoly := by
  intro hir
  let f : K[X] := X^3 + C a * X^2 + C b * X + C c
  have hd : f.natDegree = 3 := by
    have ha := natDegree_C_mul_le a (X^2)
    have hb := natDegree_C_mul_le b X
    rw [natDegree_X_pow] at ha
    rw [natDegree_X] at hb
    have h1 : (X^3 + C a * X^2).natDegree = 3 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_X_pow]; omega
    have h2 : (X^3 + C a * X^2 + C b * X).natDegree = 3 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, h1]
      rw [h1]; omega
    unfold f
    rw [natDegree_add_eq_left_of_natDegree_lt, h2]
    rw [h2, natDegree_C]; omega
  have hf : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  have hcop : IsCoprime M.charpoly f := by
    apply hir.coprime_iff_not_dvd.mpr
    intro hdvd
    have ht := natDegree_le_of_dvd hdvd hf
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin, hd] at ht
    omega
  have hz : (aeval M f) *ᵥ v = 0 := by
    simp only [f, map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, pow_succ, pow_zero, one_mul]
    exact he
  obtain ⟨u,w,hw⟩ := hcop
  have ht := congrArg (aeval M) hw
  rw [map_add,map_mul,map_mul,aeval_self_charpoly,mul_zero,zero_add,map_one] at ht
  apply hv
  calc
    v = (1 : Matrix (Fin 7) (Fin 7) K) *ᵥ v := (one_mulVec v).symm
    _ = _ := by rw [← ht, ← mulVec_mulVec, hz, mulVec_zero]

def mat (q : ℕ) : Matrix (Fin 7) (Fin 7) (ZMod q) :=
  Matrix.of fun i j => (entry i.val j.val : ZMod q)

def coord (q : ℕ) (v : ℕ → ℕ) : Fin 7 → ZMod q := fun i => (v i.val : ZMod q)

def times (v : ℕ → ℕ) (i : ℕ) :=
  entry i 0 * v 0 + (entry i 1 * v 1 + (entry i 2 * v 2 +
  (entry i 3 * v 3 + (entry i 4 * v 4 + (entry i 5 * v 5 + entry i 6 * v 6)))))

theorem times_correct (q : ℕ) (v : ℕ → ℕ) :
    mat q *ᵥ coord q v = coord q (times v) := by
  funext i
  simp only [mat, coord, times, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_add, Nat.cast_mul]
  rfl

structure Witness where
  a : ℕ
  b : ℕ
  c : ℕ
  pos : ℕ
  v : Seven

def valid (q : ℕ) (w : Witness) : Bool :=
  let v := w.v.get
  (2 ≤ w.a && w.a < q && q % w.a == 0) ||
  (w.pos < 7 && v w.pos % q != 0 && every 7 (fun i =>
    (times (times (times v)) i + w.a * times (times v) i +
     w.b * times v i + w.c * v i) % q == 0))

theorem valid_correct {q : ℕ} (hq : Nat.Prime q) (w : Witness) (hw : valid q w = true) :
    ¬ Irreducible (mat q).charpoly := by
  let : Fact q.Prime := ⟨hq⟩
  simp only [valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at hw
  rcases hw with ⟨⟨ha,hb⟩,hc⟩|⟨⟨hp,hv⟩,he⟩
  · exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr hc) ha hb hq).elim
  · apply cubic_obstruction (mat q) w.a w.b w.c (coord q w.v.get)
    · intro hz
      have hh := congrFun hz ⟨w.pos,hp⟩
      exact hv (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ q).mp hh))
    · rw [times_correct,times_correct,times_correct]
      funext i
      have ht := eq_of_beq (every_true he i.val i.isLt)
      have hu := (ZMod.natCast_eq_zero_iff _ q).mpr (Nat.dvd_iff_mod_eq_zero.mpr ht)
      simp only [Nat.cast_add,Nat.cast_mul] at hu
      exact hu

def smallDiv (d : ℕ) : Witness := ⟨d,0,0,0,⟨0,0,0,0,0,0,0⟩⟩

def block0 : List Witness := [
  ⟨0,0,0,2,⟨0,0,1,1,0,0,0⟩⟩,
  ⟨1,0,0,2,⟨0,0,2,0,1,0,2⟩⟩,
  smallDiv 2,
  ⟨3,3,0,0,⟨2,3,2,0,0,0,0⟩⟩,
  smallDiv 2,
  ⟨0,0,0,0,⟨2,6,1,5,2,2,5⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨5,0,0,0,⟨4,8,1,3,10,2,5⟩⟩,
  smallDiv 2,
  ⟨3,0,0,0,⟨9,9,6,7,5,1,3⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨1,0,0,0,⟨2,1,3,5,13,7,16⟩⟩,
  smallDiv 2,
  ⟨10,0,0,0,⟨12,1,16,1,9,2,12⟩⟩,
  smallDiv 2,
  smallDiv 3]

def block1 : List Witness := [
  smallDiv 2,
  ⟨7,22,22,0,⟨12,17,15,9,8,0,0⟩⟩,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨14,0,0,0,⟨3,3,0,0,23,8,13⟩⟩,
  smallDiv 2,
  ⟨21,0,0,0,⟨14,4,3,27,19,27,17⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  ⟨17,9,0,0,⟨10,15,35,36,25,4,0⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨7,0,0,0,⟨31,15,2,27,6,29,12⟩⟩]

def block2 : List Witness := [
  smallDiv 2,
  ⟨25,0,0,0,⟨6,26,23,42,36,34,29⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨46,0,0,0,⟨36,27,1,4,44,15,45⟩⟩,
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨47,0,0,0,⟨31,33,8,1,52,21,40⟩⟩,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨9,0,0,0,⟨27,12,16,44,47,2,13⟩⟩,
  smallDiv 2,
  ⟨6,0,0,0,⟨45,53,48,51,6,27,56⟩⟩]

def block3 : List Witness := [
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  ⟨17,0,0,0,⟨12,15,16,13,36,39,22⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨45,0,0,0,⟨16,5,48,17,14,60,52⟩⟩,
  smallDiv 2,
  ⟨54,0,0,0,⟨33,0,16,0,60,70,52⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  ⟨40,0,0,0,⟨41,4,11,67,57,22,22⟩⟩,
  smallDiv 2,
  smallDiv 3]

def block4 : List Witness := [
  smallDiv 2,
  ⟨78,31,0,0,⟨17,43,65,35,40,75,0⟩⟩,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨51,2,0,0,⟨11,69,4,17,79,67,0⟩⟩,
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  ⟨22,56,60,0,⟨21,17,81,66,81,0,0⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨98,0,0,0,⟨26,28,76,44,38,90,69⟩⟩]

def block5 : List Witness := [
  smallDiv 2,
  ⟨11,0,0,0,⟨59,59,57,102,4,16,8⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨52,87,0,0,⟨25,53,92,31,51,43,0⟩⟩,
  smallDiv 2,
  ⟨75,0,0,0,⟨36,19,39,108,84,106,21⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨7,100,0,0,⟨106,95,46,42,108,41,0⟩⟩,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  smallDiv 11]

def block6 : List Witness := [
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  ⟨124,0,0,0,⟨63,68,26,18,84,125,82⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨78,0,0,0,⟨41,63,39,130,13,19,90⟩⟩,
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨72,111,0,0,⟨118,55,90,82,128,121,0⟩⟩,
  smallDiv 2,
  ⟨30,14,0,0,⟨54,87,128,65,76,104,0⟩⟩,
  smallDiv 2,
  smallDiv 3]

def block7 : List Witness := [
  smallDiv 2,
  smallDiv 11,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨64,0,0,0,⟨74,13,84,27,80,41,34⟩⟩,
  smallDiv 2,
  ⟨123,0,0,0,⟨31,82,109,95,54,57,59⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  ⟨106,0,0,0,⟨56,127,134,97,146,49,18⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 7]

def block8 : List Witness := [
  smallDiv 2,
  ⟨15,0,0,0,⟨158,103,18,91,4,93,57⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨44,0,0,0,⟨7,99,3,53,161,158,12⟩⟩,
  smallDiv 2,
  smallDiv 13,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨81,0,0,0,⟨124,45,131,42,70,104,134⟩⟩,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨71,0,0,0,⟨177,73,100,138,2,110,58⟩⟩,
  smallDiv 2,
  ⟨22,63,0,0,⟨118,91,128,159,159,114,0⟩⟩]

def block9 : List Witness := [
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 11,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨72,0,0,0,⟨77,22,2,23,160,179,54⟩⟩,
  smallDiv 2,
  ⟨143,0,0,0,⟨66,12,159,173,55,177,50⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨11,17,102,0,⟨94,188,123,152,150,0,0⟩⟩,
  smallDiv 2,
  ⟨39,0,0,0,⟨151,135,132,5,79,167,142⟩⟩,
  smallDiv 2,
  smallDiv 3]

def block10 : List Witness := [
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 11,
  smallDiv 2,
  ⟨120,0,0,0,⟨201,189,6,15,144,108,44⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 13]

def block11 : List Witness := [
  smallDiv 2,
  ⟨14,0,0,0,⟨64,127,128,43,154,123,93⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨176,0,0,0,⟨103,19,21,45,149,77,4⟩⟩,
  smallDiv 2,
  ⟨36,0,0,0,⟨1,168,159,183,78,167,131⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨212,0,0,0,⟨83,159,9,109,28,96,47⟩⟩,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨100,0,0,0,⟨194,130,37,44,120,89,39⟩⟩,
  smallDiv 2,
  ⟨117,0,0,0,⟨98,36,93,137,109,197,178⟩⟩]

def block12 : List Witness := [
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 13,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨159,0,0,0,⟨116,109,108,187,11,205,32⟩⟩,
  smallDiv 2,
  smallDiv 11,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨3,0,0,0,⟨250,178,141,157,51,73,104⟩⟩,
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  smallDiv 3]

def block13 : List Witness := [
  smallDiv 2,
  ⟨242,0,0,0,⟨236,96,190,14,257,183,38⟩⟩,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨69,0,0,0,⟨254,213,136,179,93,102,171⟩⟩,
  smallDiv 2,
  ⟨231,0,0,0,⟨82,60,182,49,198,168,24⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  ⟨4,0,0,0,⟨177,197,204,70,137,5,11⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨64,79,0,0,⟨175,38,141,84,40,223,0⟩⟩]

def block14 : List Witness := [
  smallDiv 2,
  ⟨1,0,0,0,⟨24,51,249,155,70,185,260⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  smallDiv 17,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨226,0,0,0,⟨135,242,248,22,291,271,57⟩⟩,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 13,
  smallDiv 2,
  smallDiv 7]

def block15 : List Witness := [
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  ⟨107,0,0,0,⟨201,171,264,116,155,165,37⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨71,0,0,0,⟨64,9,56,275,130,110,133⟩⟩,
  smallDiv 2,
  ⟨45,0,0,0,⟨78,43,95,10,14,67,124⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨242,233,0,0,⟨28,3,188,227,256,315,0⟩⟩,
  smallDiv 2,
  smallDiv 11,
  smallDiv 2,
  smallDiv 3]

def block16 : List Witness := [
  smallDiv 2,
  smallDiv 17,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  ⟨63,0,0,0,⟨217,172,158,306,87,302,94⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  ⟨315,306,0,0,⟨171,126,218,112,261,201,0⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  smallDiv 11]

def block17 : List Witness := [
  smallDiv 2,
  smallDiv 7,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨52,0,0,0,⟨135,38,170,93,3,322,19⟩⟩,
  smallDiv 2,
  ⟨167,0,0,0,⟨172,98,36,175,132,250,170⟩⟩,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨62,0,0,0,⟨11,343,162,175,247,194,326⟩⟩,
  smallDiv 2,
  smallDiv 5,
  smallDiv 2,
  smallDiv 3,
  smallDiv 2,
  ⟨334,0,0,0,⟨196,71,21,49,240,195,244⟩⟩,
  smallDiv 2,
  smallDiv 19]

def lookup (q : ℕ) : Witness :=
  let block := if q < 22 then block0 else
    if q < 42 then block1 else
    if q < 62 then block2 else
    if q < 82 then block3 else
    if q < 102 then block4 else
    if q < 122 then block5 else
    if q < 142 then block6 else
    if q < 162 then block7 else
    if q < 182 then block8 else
    if q < 202 then block9 else
    if q < 222 then block10 else
    if q < 242 then block11 else
    if q < 262 then block12 else
    if q < 282 then block13 else
    if q < 302 then block14 else
    if q < 322 then block15 else
    if q < 342 then block16 else
    block17
  block[(q-2) % 20]?.getD (smallDiv 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem modularCheck : every 360 (fun k => valid (k+2) (lookup (k+2))) = true := by rfl

theorem modular (q : ℕ) (hp : q.Prime) (hle : q ≤ 361) :
    ¬ Irreducible (mat q).charpoly := by
  apply valid_correct hp (lookup q)
  have hv := every_true modularCheck (q-2) (by omega)
  rwa [Nat.sub_add_cancel hp.two_le] at hv

def base : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => ((selections i.val j.val).card : ℤ)

theorem base_mod (q : ℕ) : base.map (Int.castRingHom (ZMod q)) = mat q := by
  ext i j
  simp only [base, Matrix.map_apply, Matrix.of_apply, mat, selections_card i.val j.val i.isLt j.isLt]
  exact Int.cast_natCast _

theorem limit : (Nat.log 2 N + 1)^2 = 361 := by
  have h : Nat.log 2 N = 18 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [N]
  rw [h]
  rfl

end Septic

open Septic

theorem Conjectures.Cuts.Refute83062a31c3b065d72fc71556 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let S := (Finset.Ico 3 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
      let r := fun p : ℕ => ((Finset.Ico 3 p).filter Nat.Prime).card
      let k := Nat.log 2 n + 1
      let A : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of (fun i j =>
        ((S.filter (fun p => p/14 % 7 = i.val ∧ r p % 7 = j.val)).card : ℤ))
      let F := fun q : ℕ => A.charpoly.map (Int.castRingHom (ZMod q))
      (∃ q : ℕ, Nat.Prime q ∧ q ≤ k^2 ∧ Irreducible (F q)) ∧
      (∃ q : ℕ, Nat.Prime q ∧ q ≤ k^2 ∧ ∃ U V : Polynomial (ZMod q),
        Irreducible U ∧ Irreducible V ∧ U.natDegree = 2 ∧ V.natDegree = 5 ∧ F q = U*V)) := by
  intro h
  have hn : 262144 ≤ N := by unfold N; omega
  have he : Even N := ⟨143010, by rfl⟩
  obtain ⟨q,hq,hb,hf⟩ := (h N hn he).1
  change q ≤ (Nat.log 2 N + 1)^2 at hb
  rw [limit] at hb
  change Irreducible (base.charpoly.map (Int.castRingHom (ZMod q))) at hf
  rw [← Matrix.charpoly_map, base_mod] at hf
  exact modular q hq hb hf
