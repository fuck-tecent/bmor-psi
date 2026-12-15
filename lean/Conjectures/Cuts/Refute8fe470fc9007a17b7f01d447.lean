import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace RelayCert

open Finset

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

def height (d : ℕ) := Nat.log 2 (416490 / d) + 1

def row (d : ℕ) : ℕ :=
  let r := repMask d (height d)
  (r <<< (2*d)) ||| (r >>> (d * 2 ^ height d + d - 416490))

def sieve (s : ℕ) : ℕ → ℕ
  | 0 => row s
  | k+1 => sieve s k ||| sieve (s + 2 ^ k) k

def pairs : ℕ :=
  (((1 <<< 416485) - 1) <<< 3) &&& (((1 <<< 416488) - 1) ^^^ (sieve 2 9 ||| sieve 514 7 ||| sieve 642 2))

def foldBits (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 =>
    let b := foldBits a k
    b ^^^ (b >>> (4096 * 2 ^ k))

def line (a : ℕ) : ℕ :=
  ((a >>> 11) ^^^ (a >>> 15) ^^^ (a >>> 27) ^^^ (a >>> 31)) &&& repMask 32 7

def result : ℕ := 0x100000000000000010000000000000001000000000000000000000001000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000010000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000001000000000000000100000001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000
theorem certificate : line (foldBits pairs 7) = result := by
  rfl

def hits (d x : ℕ) : Prop :=
  (d ∣ x ∧ 2*d ≤ x) ∨ (d ∣ 416490-x ∧ 2*d ≤ 416490-x)

theorem bit_row (d x : ℕ) (hd : 2 ≤ d) (hx : x ≤ 416490) :
    (row d).testBit x = true ↔ hits d x := by
  have hb : 416490 < d * 2 ^ height d := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul (by omega : 0 < d)]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  simp only [row, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, testBit_repMask d (by omega), Bool.and_eq_true,
    decide_eq_true_eq, hits]
  apply or_congr
  · have hdiv : d ∣ 2*d := dvd_mul_left _ _
    constructor
    · rintro ⟨hle, hdv, _⟩
      exact ⟨(Nat.dvd_sub_iff_left hle hdiv).mp hdv, hle⟩
    · rintro ⟨hdv,hle⟩
      exact ⟨hle, (Nat.dvd_sub_iff_left hle hdiv).mpr hdv, by omega⟩
  · have hdiv : d ∣ d * 2 ^ height d + d := dvd_add (dvd_mul_right _ _) (dvd_refl _)
    rw [show d * 2 ^ height d + d - 416490 + x =
      d * 2 ^ height d + d - (416490-x) by omega,
      Nat.dvd_sub_iff_right (by omega) hdiv]
    constructor
    · rintro ⟨hv,hl⟩
      have ht := Nat.le_of_dvd (by omega : 0 < 416490-x-d)
        ((Nat.dvd_sub_iff_left (by omega : d ≤ 416490-x) (dvd_refl d)).mpr hv)
      exact ⟨hv, by omega⟩
    · rintro ⟨hv,hl⟩
      exact ⟨hv, by omega⟩

theorem bit_sieve (k s x : ℕ) (hs : 2 ≤ s) (hx : x ≤ 416490) :
    (sieve s k).testBit x = true ↔ ∃ d, s ≤ d ∧ d < s + 2 ^ k ∧ hits d x := by
  induction k generalizing s with
  | zero =>
    rw [sieve, bit_row s x hs hx, pow_zero]
    constructor
    · exact fun h => ⟨s, le_rfl, by omega, h⟩
    · rintro ⟨d,hd,hd',h⟩
      rwa [show s = d by omega]
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih s hs, ih _ (hs.trans (Nat.le_add_right _ _)), pow_succ]
    constructor
    · rintro (⟨d,hl,hu,h⟩ | ⟨d,hl,hu,h⟩) <;> exact ⟨d, by omega, by omega, h⟩
    · rintro ⟨d,hl,hu,h⟩
      by_cases ht : d < s + 2 ^ k
      · exact Or.inl ⟨d,hl,ht,h⟩
      · exact Or.inr ⟨d,by omega,by omega,h⟩

theorem small_div (x : ℕ) (hl : 3 ≤ x) (hu : x ≤ 416490) (hp : ¬ Nat.Prime x) :
    ∃ d, 2 ≤ d ∧ d < 646 ∧ d ∣ x ∧ 2*d ≤ x := by
  have hd := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hp
  refine ⟨x.minFac, hd, ?_, Nat.minFac_dvd x, ?_⟩
  · by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  · rw [sq] at hsq
    exact (Nat.mul_le_mul_right _ hd).trans hsq

theorem no_hits (x : ℕ) (hl : 3 ≤ x) (hu : x < 416488) :
    (sieve 2 9 ||| sieve 514 7 ||| sieve 642 2).testBit x ≠ true ↔
    Nat.Prime x ∧ Nat.Prime (416490-x) := by
  have hx : x ≤ 416490 := by omega
  rw [Ne, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
    bit_sieve _ _ _ (by omega) hx, bit_sieve _ _ _ (by omega) hx, bit_sieve _ _ _ (by omega) hx]
  have pack : ∀ d, 2 ≤ d → d < 646 → hits d x →
      ((∃ e, 2 ≤ e ∧ e < 2 + 2 ^ 9 ∧ hits e x) ∨
       (∃ e, 514 ≤ e ∧ e < 514 + 2 ^ 7 ∧ hits e x)) ∨
       (∃ e, 642 ≤ e ∧ e < 642 + 2 ^ 2 ∧ hits e x) := by
    intro d hd hd' h
    by_cases h₁ : d < 514
    · exact Or.inl (Or.inl ⟨d,hd,h₁,h⟩)
    by_cases h₂ : d < 642
    · exact Or.inl (Or.inr ⟨d,by omega,h₂,h⟩)
    exact Or.inr ⟨d,by omega,hd',h⟩
  constructor
  · intro h
    constructor
    · by_contra hp
      obtain ⟨d,hd,hd',hh⟩ := small_div x hl hx hp
      exact h (pack d hd hd' (Or.inl hh))
    · by_contra hp
      obtain ⟨d,hd,hd',hh⟩ := small_div (416490-x) (by omega) (by omega) hp
      exact h (pack d hd hd' (Or.inr hh))
  · rintro ⟨hp,hq⟩
    have aux : ∀ d, 2 ≤ d → hits d x → False := by
      rintro d hd (⟨hv,hl'⟩ | ⟨hv,hl'⟩)
      · exact Nat.not_prime_of_dvd_of_lt hv hd (by omega) hp
      · exact Nat.not_prime_of_dvd_of_lt hv hd (by omega) hq
    rintro ((⟨d,hd,_,h⟩ | ⟨d,hd,_,h⟩) | ⟨d,hd,_,h⟩) <;> exact aux d (by omega) h

def primes := (Ico 3 416490).filter Nat.Prime

theorem bit_pairs (x : ℕ) : pairs.testBit x = true ↔
    x ∈ primes ∧ 416490-x ∈ primes := by
  rw [pairs, Nat.testBit_and, Nat.testBit_shiftLeft]
  simp only [Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_xor,
    primes, mem_filter, mem_Ico]
  by_cases h : 3 ≤ x ∧ x < 416488
  · have hh := no_hits x h.1 h.2
    simp only [h.1, h.2, decide_true, show x-3 < 416485 by omega,
      show x < 416490 by omega, show 3 ≤ 416490-x by omega, show 416490-x < 416490 by omega,
      true_and, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, hh]
  · constructor
    · rintro ⟨⟨h₁,h₂⟩,_⟩
      omega
    · rintro ⟨⟨⟨h₁,_⟩,_⟩,⟨⟨h₂,_⟩,_⟩⟩
      omega

def val (b : Bool) : ZMod 2 := if b then 1 else 0

theorem val_xor (a b : Bool) : val (a ^^ b) = val a + val b := by
  cases a <;> cases b <;> rfl

theorem fold_sum (a k x : ℕ) :
    val ((foldBits a k).testBit x) =
      ∑ t ∈ range (2 ^ k), val (a.testBit (x + 4096*t)) := by
  induction k generalizing x with
  | zero => simp [foldBits]
  | succ k ih =>
    rw [foldBits, Nat.testBit_xor, val_xor, Nat.testBit_shiftRight, ih, ih,
      pow_succ, mul_two, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_add, show 4096 * 2 ^ k + x + 4096 * i = x + (4096 * 2 ^ k + 4096 * i)
      by omega]

def offsets : Finset ℕ := {11,15,27,31}
def word (i : ℕ) : ZMod 2 := if 2*i+1 ∈ offsets then 1 else 0

theorem offset_bounds {r : ℕ} (hr : r ∈ offsets) : r < 32 ∧ 2*(r/2)+1 = r := by
  simp only [offsets, mem_insert, mem_singleton] at hr
  omega

def addr (j : ℕ) (p : ℕ × ℕ) : ℕ := p.1 + 32*j + 4096*p.2

theorem line_sum (j : ℕ) (hj : j < 128) :
    val (result.testBit (32*j)) =
      ∑ p ∈ offsets ×ˢ range 128, val (pairs.testBit (addr j p)) := by
  have he : (repMask 32 7).testBit (32*j) = true := by
    rw [testBit_repMask _ (by decide), decide_eq_true_eq]
    exact ⟨dvd_mul_right _ _, by omega⟩
  rw [← certificate, line, Nat.testBit_and, he, Bool.and_true, sum_product]
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight, val_xor, fold_sum, addr]
  have h11 : 11 ∉ ({15,27,31} : Finset ℕ) := by decide
  have h15 : 15 ∉ ({27,31} : Finset ℕ) := by decide
  have h27 : 27 ∉ ({31} : Finset ℕ) := by decide
  rw [offsets, sum_insert h11, sum_insert h15, sum_insert h27, sum_singleton]
  simp only [add_assoc]
  rfl

def output (j : ℕ) : ZMod 2 :=
  ∑ q ∈ primes.filter (fun q => (416490-q)/2/16 % 128 = j),
    if 416490-q ∈ primes then word (((416490-q)/2) % 16) else 0

theorem output_eq (j : ℕ) (hj : j < 128) :
    output j = val (result.testBit (32*j)) := by
  rw [line_sum j hj]
  unfold output word val
  rw [← sum_filter, ← sum_filter, ← sum_filter]
  refine sum_bij' (fun q _ => ((416490-q) % 32, (416490-q)/4096))
    (fun p _ => 416490 - addr j p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    simp only [mem_filter] at hq
    obtain ⟨⟨⟨hp,hm⟩,hx⟩,hr⟩ := hq
    have hq' := (mem_Ico.mp (mem_filter.mp hp).1)
    have hx' := (mem_Ico.mp (mem_filter.mp hx).1)
    have ho := (mem_filter.mp hx).2.eq_two_or_odd
    have ha : addr j ((416490-q) % 32, (416490-q)/4096) = 416490-q := by
      unfold addr
      dsimp
      omega
    rw [mem_filter, mem_product, mem_range, ha, bit_pairs, Nat.sub_sub_self (by omega : q ≤ 416490)]
    refine ⟨⟨?_, by omega⟩, hx, hp⟩
    rwa [show (416490-q) % 32 = 2 * ((416490-q)/2 % 16)+1 by omega]
  · rintro ⟨r,t⟩ h
    rw [mem_filter, mem_product, mem_range, bit_pairs] at h
    obtain ⟨⟨hr,ht⟩,hx,hq⟩ := h
    have hl := (mem_Ico.mp (mem_filter.mp hx).1).2
    have ho := offset_bounds hr
    rw [mem_filter, mem_filter, mem_filter, Nat.sub_sub_self (Nat.le_of_lt hl)]
    refine ⟨⟨⟨hq,?_⟩,hx⟩,?_⟩
    · simp only [addr]
      omega
    · rw [show 2 * (addr j (r,t) / 2 % 16) + 1 = r by simp only [addr]; omega]
      exact hr
  · intro q hq
    simp only [mem_filter] at hq
    have hl := (mem_Ico.mp (mem_filter.mp hq.1.1.1).1).2
    simp only [addr]
    omega
  · rintro ⟨r,t⟩ h
    rw [mem_filter, mem_product, mem_range, bit_pairs] at h
    have hl := (mem_Ico.mp (mem_filter.mp h.2.1).1).2
    have hr := offset_bounds h.1.1
    rw [Nat.sub_sub_self (Nat.le_of_lt hl)]
    simp only [addr, Prod.mk.injEq]
    omega

def count (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => count a k + if a.testBit (32*k) then 1 else 0

theorem count_eq (a k : ℕ) :
    count a k = ∑ i ∈ range k, if a.testBit (32*i) then 1 else 0 := by
  induction k with
  | zero => simp [count]
  | succ k ih => rw [count, ih, sum_range_succ]

theorem weight : ((range 128).filter (fun j => output j ≠ 0)).card = 22 := by
  have h1 : count result 32 = 6 := by rfl
  have h2 : count result 64 = count result 32 + 1 := by rfl
  have h3 : count result 96 = count result 64 + 10 := by rfl
  have h4 : count result 128 = count result 96 + 5 := by rfl
  have hc : count result 128 = 22 := by omega
  rw [card_filter, ← hc, count_eq]
  apply sum_congr rfl
  intro i hi
  rw [output_eq i (mem_range.mp hi)]
  cases result.testBit (32*i) <;> simp [val]

end RelayCert

open RelayCert

theorem Conjectures.Cuts.Refute8fe470fc9007a17b7f01d447 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let m := 2^(Nat.log 2 k)
      let P := (Finset.Ico 3 n).filter Nat.Prime
      ∀ u : ℕ → ZMod 2, (∃ i < m, u i ≠ 0) →
        let read := fun x : ℕ => if x ∈ P then u ((x/2) % m) else 0
        let out := fun j : ℕ =>
          ∑ q ∈ P.filter (fun q => (n-q)/2/m % (8*m) = j), read (n-q)
        let w := ((Finset.range (8*m)).filter (fun j => out j ≠ 0)).card
        3*m ≤ 2*w ∧ 2*w ≤ 13*m) := by
  intro h
  have hlog : Nat.log 2 416490 = 18 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  have hk : Nat.log 2 18 = 4 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  specialize h 416490 (by omega) ⟨208245, rfl⟩
  simp only [hlog, hk, show (2 : ℕ) ^ 4 = 16 by rfl, show (8 : ℕ) * 16 = 128 by rfl] at h
  have hw : ∃ i < 2 ^ 4, word i ≠ 0 := ⟨5, by decide, by decide⟩
  have hh := (h word hw).1
  have he := weight
  unfold output primes at he
  rw [he] at hh
  omega
