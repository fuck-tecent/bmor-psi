import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace FastBitmaskSieve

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

open Finset

def depth (d : ℕ) : ℕ :=
  if d < 8 then 15 else if d < 32 then 13 else
  if d < 128 then 11 else if d < 256 then 9 else 8

theorem covers (d : ℕ) (hd : 2 ≤ d) : 65536 ≤ d * 2 ^ depth d := by
  unfold depth
  split_ifs <;> omega

def groupMask (a : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => groupMask a b j ||| (repMask (b+j+2) (depth (b+j+2)) <<< a (b+j+2))

theorem group_spec (a : ℕ → ℕ) (b : ℕ) {x : ℕ} (hx : x < 65536) (j : ℕ) :
    (groupMask a b j).testBit x = true ↔
      ∃ d, b+2 ≤ d ∧ d ≤ b+j+1 ∧ a d ≤ x ∧ d ∣ x - a d := by
  induction j with
  | zero =>
    simp only [groupMask, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨d, h, h', _⟩
    omega
  | succ j ih =>
    rw [groupMask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, testBit_repMask _ (by omega), decide_eq_true_eq]
    have := covers (b+j+2) (by omega)
    constructor
    · rintro (⟨d, hd, hd', h⟩ | ⟨h, hd, _⟩)
      · exact ⟨d, hd, by omega, h⟩
      · exact ⟨b+j+2, by omega, by omega, h, hd⟩
    · rintro ⟨d, hd, hd', h, dv⟩
      by_cases he : d = b+j+2
      · subst d
        exact Or.inr ⟨h, dv, by omega⟩
      · exact Or.inl ⟨d, hd, by omega, h, dv⟩

def sieve (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => sieve a j ||| groupMask a (24*j) 24

theorem sieve_spec (a : ℕ → ℕ) {x : ℕ} (hx : x < 65536) (j : ℕ) :
    (sieve a j).testBit x = true ↔
      ∃ d, 2 ≤ d ∧ d ≤ 24*j+1 ∧ a d ≤ x ∧ d ∣ x - a d := by
  induction j with
  | zero =>
    simp only [sieve, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨d, h, h', _⟩
    omega
  | succ j ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih, group_spec _ _ hx]
    constructor
    · rintro (⟨d, hd, hu, h⟩ | ⟨d, hd, hu, h⟩) <;> exact ⟨d, by omega, by omega, h⟩
    · rintro ⟨d, hd, hu, h⟩
      by_cases he : d ≤ 24*j+1
      · exact .inl ⟨d, hd, he, h⟩
      · exact .inr ⟨d, by omega, by omega, h⟩

theorem smallFac {t : ℕ} (ht : 2 ≤ t) (hu : t ≤ 333094) (hn : ¬Nat.Prime t) :
    ∃ d, 2 ≤ d ∧ d ≤ 577 ∧ d < t ∧ d ∣ t := by
  refine ⟨t.minFac, (Nat.minFac_prime (by omega)).two_le, ?_,
    (Nat.not_prime_iff_minFac_lt ht).mp hn, Nat.minFac_dvd t⟩
  have h := Nat.minFac_sq_le_self (by omega) hn
  by_contra h'
  have hh : 578 ^ 2 ≤ t.minFac ^ 2 := Nat.pow_le_pow_left (by omega) _
  omega

def invBits (x : ℕ) : ℕ := x ^^^ ((1 <<< 65536) - 1)

theorem inv_spec (x t : ℕ) (ht : t < 65536) :
    (invBits x).testBit t = true ↔ ¬ x.testBit t = true := by
  unfold invBits
  generalize 65536 = m at ht ⊢
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [ht, decide_true]
  cases x.testBit t <;> simp

def front : ℕ := invBits (31 ||| sieve (fun d => 2*d) 24)

theorem front_spec {t : ℕ} (ht : t < 65536) :
    front.testBit t = true ↔ 5 ≤ t ∧ Nat.Prime t := by
  have hh : (31 : ℕ).testBit t = true ↔ t < 5 := by
    change (2^5-1 : ℕ).testBit t = true ↔ _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  rw [front, inv_spec _ _ ht, Nat.testBit_or, Bool.or_eq_true, hh, sieve_spec _ ht]
  constructor
  · intro h
    have h5 : 5 ≤ t := by omega
    refine ⟨h5, ?_⟩
    by_contra hn
    obtain ⟨d, hd, hd', hl, dv⟩ := smallFac (by omega) (by omega) hn
    have hdv : d ∣ 2*d := dvd_mul_left d 2
    have hle : 2*d ≤ t := by
      have := Nat.le_of_dvd (show 0 < t-d by omega) (Nat.dvd_sub dv (dvd_refl d))
      omega
    exact h (.inr ⟨d, hd, hd', hle, Nat.dvd_sub dv hdv⟩)
  · rintro ⟨h5, hp⟩ (h | ⟨d, hd, _, le, dv⟩)
    · omega
    · exact Nat.not_prime_of_dvd_of_lt ((Nat.dvd_sub_iff_left le (dvd_mul_left d 2)).mp dv)
        hd (by omega) hp

def back : ℕ := invBits (sieve (fun d => 333094 % d) 24)

theorem back_spec {x : ℕ} (hx : x < 65536) :
    back.testBit x = true ↔ Nat.Prime (333094-x) := by
  rw [back, inv_spec _ _ hx, sieve_spec _ hx]
  constructor
  · intro h
    by_contra hn
    obtain ⟨d, hd, hd', _, dv⟩ := smallFac (by omega) (by omega) hn
    have he : 333094 % d = x % d := by
      calc
        _ = (333094-x+x) % d := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, zero_add, Nat.mod_mod]
    apply h
    refine ⟨d, hd, hd', by rw [he]; exact Nat.mod_le _ _, ?_⟩
    rw [he]
    exact ⟨x / d, by have := Nat.div_add_mod x d; omega⟩
  · rintro hp ⟨d, hd, hd', hl, dv⟩
    have hdiv : d ∣ 333094 - 333094 % d := by
      exact ⟨333094 / d, by have := Nat.div_add_mod 333094 d; omega⟩
    have hh := Nat.dvd_sub hdiv dv
    rw [show 333094 - 333094 % d - (x - 333094 % d) = 333094 - x by omega] at hh
    exact Nat.not_prime_of_dvd_of_lt hh hd (by omega) hp

def bitVal (x i : ℕ) : ℕ := if x.testBit i then 1 else 0

theorem sparse (n x : ℕ) (hn : n ≤ 4096)
    (hx : ∀ k, x.testBit k = true → 16 ∣ k ∧ k < 16*n) :
    x % 65535 = ∑ j ∈ range n, bitVal x (16*j) := by
  induction n generalizing x with
  | zero =>
    have h : x = 0 := Nat.zero_of_testBit_eq_false fun k => by
      by_contra hs
      have := hx k (by simpa using hs)
      omega
    rw [h, range_zero, sum_empty, Nat.zero_mod]
  | succ n ih =>
    have hs : ∀ k, (x >>> 16).testBit k = true → 16 ∣ k ∧ k < 16*n := by
      intro k hk
      rw [Nat.testBit_shiftRight] at hk
      have := hx _ hk
      omega
    have hh := ih _ (by omega) hs
    have hb : (x >>> 16) % 65535 ≤ n := by
      rw [hh]
      calc
        _ ≤ ∑ _j ∈ range n, (1 : ℕ) := sum_le_sum fun j _ => by unfold bitVal; split <;> omega
        _ = n := by simp
    have he : x % 2^16 = x % 2^1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases h : x.testBit i = true
      · have := hx _ h
        have : i < 16 ↔ i < 1 := by omega
        simp only [this]
      · simp [h]
    have hbit : bitVal x 0 = x % 2 := by
      unfold bitVal
      simp only [Nat.testBit_zero, decide_eq_true_eq]
      split <;> omega
    rw [sum_range_succ']
    have hv : (∑ j ∈ range n, bitVal x (16*(j+1))) = (x >>> 16) % 65535 := by
      rw [hh]
      apply sum_congr rfl
      intro j _
      unfold bitVal
      rw [Nat.testBit_shiftRight, show 16*(j+1) = 16 + 16*j by omega]
    rw [hv, Nat.mul_zero, hbit, Nat.shiftRight_eq_div_pow]
    rw [Nat.shiftRight_eq_div_pow] at hb
    omega

def tally (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tally x i + ((x >>> i) &&& repMask 16 12) % 65535

theorem tally_spec (x i : ℕ) : tally x i =
    ∑ k ∈ range i, ∑ j ∈ range 4096, bitVal x (16*j+k) := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    rw [tally, sum_range_succ, ih]
    refine congrArg (fun z => (∑ k ∈ range i, ∑ j ∈ range 4096, bitVal x (16*j+k)) + z) ?_
    rw [sparse 4096 _ le_rfl]
    · apply sum_congr rfl
      intro j hj
      have hu : 16*j < 16*2^12 := by rw [mem_range] at hj; omega
      unfold bitVal
      rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_repMask _ (by omega),
        decide_eq_true (show 16 ∣ 16*j ∧ 16*j < 16*2^12 from ⟨dvd_mul_right _ _, hu⟩),
        Bool.and_true, Nat.add_comm i]
    · intro k hk
      rw [Nat.testBit_and, Bool.and_eq_true, testBit_repMask _ (by omega),
        decide_eq_true_eq] at hk
      exact hk.2

theorem chunks (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ range 16, f (16*j+i)) = ∑ k ∈ range (16*n), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

def upto (x b : ℕ) : ℕ := tally (x % (1 <<< b)) 16

theorem upto_spec (x b : ℕ) (hb : b ≤ 65536) :
    upto x b = ((range b).filter fun t => x.testBit t = true).card := by
  rw [upto, Nat.shiftLeft_eq, Nat.one_mul, tally_spec, sum_comm, chunks, card_filter]
  have he : 16*4096 = b + (65536-b) := by omega
  rw [he, sum_range_add]
  have hz : ∑ j ∈ range (65536-b), bitVal (x % 2^b) (b+j) = 0 := by
    apply sum_eq_zero
    intro j _
    simp [bitVal, Nat.testBit_mod_two_pow]
  rw [hz, add_zero]
  apply sum_congr rfl
  intro j hj
  simp [bitVal, Nat.testBit_mod_two_pow, mem_range.mp hj]

def pool : Finset ℕ := (range 333064).filter fun p => 5 ≤ p ∧ Nat.Prime p

def rank (p : ℕ) : ℕ := (pool.filter fun q => q < p).card

def pairs (i b : ℕ) : Finset ℕ := pool.filter fun p =>
  p < b ∧ Nat.Prime (333064+2*i-p) ∧ 5 ≤ 333064+2*i-p

def value (i j : ℕ) : ℕ := (pool.filter fun p =>
    rank p / 324 = j ∧ Nat.Prime (333064+2*i-p) ∧ 5 ≤ 333064+2*i-p).card

theorem rank_eq {b : ℕ} (hb : b ≤ 60000) : rank b = upto front b := by
  rw [rank, upto_spec _ _ (by omega)]
  apply congrArg Finset.card
  ext t
  simp only [pool, mem_filter, mem_range]
  by_cases h : t < b
  · rw [front_spec (by omega)]
    simp only [h, show t < 333064 by omega, true_and, and_true]
  · simp only [h, and_false, false_and]

theorem rank_lt {p : ℕ} (hp : p ∈ pool) (b : ℕ) : rank p < rank b ↔ p < b := by
  constructor
  · intro h
    by_contra h'
    have he : rank b ≤ rank p := by
      apply card_le_card
      intro q hq
      obtain ⟨hq, hl⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq, by omega⟩
    omega
  · intro h
    apply card_lt_card
    have hs : (pool.filter fun q => q < p) ⊆ pool.filter fun q => q < b := by
      intro q hq
      obtain ⟨hq, hl⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq, by omega⟩
    exact (ssubset_iff_of_subset hs).mpr ⟨p, mem_filter.mpr ⟨hp, h⟩, by simp⟩

def pairBits (i : ℕ) : ℕ := front &&& (back >>> (30-2*i))

theorem pairs_eq {i b : ℕ} (hi : i ≤ 15) (hb : b ≤ 60000) :
    (pairs i b).card = upto (pairBits i) b := by
  rw [upto_spec _ _ (by omega)]
  apply congrArg Finset.card
  ext t
  simp only [pairs, pool, mem_filter, mem_range, pairBits, Nat.testBit_and,
    Nat.testBit_shiftRight, Bool.and_eq_true]
  by_cases h : t < b
  · rw [front_spec (by omega), back_spec (by omega),
      show 333094 - (30-2*i+t) = 333064+2*i-t by omega]
    simp only [h, show t < 333064 by omega, show 5 ≤ 333064+2*i-t by omega,
      and_true, true_and]
  · simp only [h, false_and, and_false]

def boundary (j : ℕ) : ℕ :=
  [5,2179,4861,7687,10651,13721,16883,20089,23279,26627,29959,33317,36697,
    40127,43577,47137,50581,54133,57593].getD j 0

def score (i j : ℕ) : ℕ :=
  upto (pairBits i) (boundary (j+1)) - upto (pairBits i) (boundary j)

def valid (j : ℕ) : Bool :=
  Nat.ble (boundary j) (boundary (j+1)) &&
  Nat.ble (boundary (j+1)) 60000 &&
  Nat.beq (upto front (boundary j)) (324*j) &&
  Nat.beq (upto front (boundary (j+1))) (324*(j+1)) &&
  (Nat.beq j 5 || (Nat.ble (score 0 j) 42 && Nat.ble (score 15 j) 38))

def verify : ℕ → Bool
  | 0 => true
  | j+1 => verify j && valid j

theorem checked : verify 18 = true := by rfl

theorem best0 : score 0 5 = 54 := by rfl
theorem best15 : score 15 5 = 50 := by rfl

theorem each_valid {n : ℕ} (h : verify n = true) (j : ℕ) (hj : j < n) :
    valid j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [verify, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · exact h.2
    · exact ih h.1 hlt

theorem details {j : ℕ} (hj : j < 18) :
    boundary j ≤ boundary (j+1) ∧ boundary (j+1) ≤ 60000 ∧
    rank (boundary j) = 324*j ∧ rank (boundary (j+1)) = 324*(j+1) ∧
    (j = 5 ∨ score 0 j ≤ 42 ∧ score 15 j ≤ 38) := by
  have h := each_valid checked j hj
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hle, hu⟩, ha⟩, hb⟩, hm⟩ := h
  rw [rank_eq (hle.trans hu), rank_eq hu]
  exact ⟨hle, hu, ha, hb, hm⟩

theorem score_eq {i j : ℕ} (hi : i ≤ 15) (hj : j < 18) : value i j = score i j := by
  obtain ⟨hle, hu, ha, hb, _⟩ := details hj
  have hs : pairs i (boundary j) ⊆ pairs i (boundary (j+1)) := by
    intro t ht
    obtain ⟨hp, hlt, hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hp, hlt.trans_le hle, hd⟩
  rw [score, ← pairs_eq hi hu, ← pairs_eq hi (hle.trans hu), ← card_sdiff_of_subset hs]
  apply congrArg Finset.card
  ext p
  simp only [pairs, mem_sdiff, mem_filter]
  by_cases hp : p ∈ pool
  · have h1 := rank_lt hp (boundary j)
    have h2 := rank_lt hp (boundary (j+1))
    have he : rank p / 324 = j ↔ p < boundary (j+1) ∧ ¬ p < boundary j := by omega
    rw [he]
    simp only [hp, true_and]
    exact ⟨fun ⟨⟨h, hn⟩, hd⟩ => ⟨⟨h, hd⟩, fun h' => hn h'.1⟩,
      fun ⟨⟨h, hd⟩, hn⟩ => ⟨⟨h, fun h' => hn ⟨h', hd⟩⟩, hd⟩⟩
  · simp only [hp, false_and]

theorem impossible (f : Equiv.Perm (Fin 18))
    (hf : ∀ i : Fin 18, 18 ≤ value i.val (f i).val ∧
      ∀ j : Fin 18, 4*value i.val j.val ≤ 5*value i.val (f i).val) : False := by
  let a : Fin 18 := ⟨0, by omega⟩
  let b : Fin 18 := ⟨15, by omega⟩
  let c : Fin 18 := ⟨5, by omega⟩
  have fa : (f a).val = 5 := by
    have h : 4 * value 0 5 ≤ 5 * value 0 (f a).val := (hf a).2 c
    rw [score_eq (by omega) (by omega), best0, score_eq (by omega) (f a).isLt] at h
    obtain ⟨_, _, _, _, hh⟩ := details (f a).isLt
    omega
  have fb : (f b).val = 5 := by
    have h : 4 * value 15 5 ≤ 5 * value 15 (f b).val := (hf b).2 c
    rw [score_eq (by omega) (by omega), best15, score_eq (by omega) (f b).isLt] at h
    obtain ⟨_, _, _, _, hh⟩ := details (f b).isLt
    omega
  have he : a = b := f.injective (Fin.ext (fa.trans fb.symm))
  have : 0 = (15 : ℕ) := congrArg Fin.val he
  omega

end FastBitmaskSieve

open FastBitmaskSieve

theorem Conjectures.Cuts.Refuteec8b49613a46f1a8e541856d : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let r := fun p : ℕ => (P.filter (fun q => q<p)).card
      let V := fun i j : ℕ => (P.filter (fun p => r p / (k^2) = j ∧
        Nat.Prime (n+2*i-p) ∧ 5 ≤ n+2*i-p)).card
      ∃ f : Equiv.Perm (Fin k), ∀ i : Fin k, k ≤ V i.val (f i).val ∧
        ∀ j : Fin k, 4*V i.val j.val ≤ 5*V i.val (f i).val) := by
  intro h
  have H := h 333064 (by omega) ⟨166532, by omega⟩
  have hk : Nat.log 2 333064 = 18 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  rw [hk] at H
  obtain ⟨f, hf⟩ := H
  exact impossible f hf
