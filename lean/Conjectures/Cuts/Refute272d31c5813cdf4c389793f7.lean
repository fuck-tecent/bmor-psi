import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Finset

namespace ShellCert

def base : ℕ := 2 ^ 38

def merge (a b : ℕ × ℕ) : ℕ × ℕ :=
  let m := min a.1 b.1
  (m, (a.2 <<< (38 * (a.1 - m))) + (b.2 <<< (38 * (b.1 - m))))

def weight (i : ℕ) : ℕ := if i = 0 then 1 else 2

def tree (e : ℕ → ℕ) (i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (e i, weight i)
  | k+1 => merge (tree e i k) (tree e (i + 2^k) k)

def full (e : ℕ → ℕ) : ℕ :=
  let t := merge (tree e 0 10) (merge (tree e 1024 8) (tree e 1280 4))
  t.2 <<< (38 * t.1)

def fw (i : ℕ) := i^2
def bw (i : ℕ) := 1295^2 - i^2
def cube (x : ℕ) := x * (x * x)
def slice (x d : ℕ) := (x >>> d) &&& ((1 <<< (76 * 314635 + 38)) - 1)
def lhs (j : ℕ) := slice ((cube (full fw)) <<< j) (38 * (2 * 209715))
def rhs (j : ℕ) := slice ((cube (full bw)) <<< j) (38 * (3 * 1295^2 - 2 * 838985))

def spread (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => let y := spread x k; y ||| (y >>> (2^k))

def diff (a b : ℕ) := spread (a ^^^ b) 5
def mismatch (a b : ℕ → ℕ) := diff (a 0) (b 0) &&& diff (a 0) (b 1) &&& diff (a 0) (b 2) &&&
  diff (b 0) (a 1) &&& diff (b 0) (a 2)

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

def row (d k : ℕ) :=
  let r := repMask (76*d) k
  (r <<< (76*((d - 209715 % d) % d))) ||| (r <<< (76*(838985 % d)))

def sieve : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d,k)::l => (if 2 ≤ d ∧ d ≤ 1000 then row d k else 0) ||| sieve l

def params : List (ℕ × ℕ) :=
  [(2, 18), (3, 17), (5, 16), (7, 16), (11, 15), (13, 15), (17, 15), (19, 15), (23, 14), (29, 14), (31, 14), (37, 14), (41, 13), (43, 13), (47, 13), (53, 13), (59, 13), (61, 13), (71, 13), (73, 13), (89, 12), (101, 12), (109, 12), (137, 12), (149, 12), (173, 11), (181, 11), (461, 10), (509, 10)]

def need := repMask 76 19 &&& ((1 <<< (76*314635)) - 1)

theorem checked :
    (((mismatch lhs rhs ||| sieve params) &&& need) ^^^ need) = 0 := by rfl

def value (a : ℕ × ℕ) := a.2 * base^a.1

lemma valShift (x n : ℕ) : x <<< (38*n) = x * base^n := by
  rw [Nat.shiftLeft_eq, pow_mul, base]

lemma valMerge (a b : ℕ × ℕ) : value (merge a b) = value a + value b := by
  simp only [merge, value, valShift, add_mul, mul_assoc, ← pow_add,
    Nat.sub_add_cancel (min_le_left _ _), Nat.sub_add_cancel (min_le_right _ _)]

lemma valTree (e : ℕ → ℕ) (k i : ℕ) :
    value (tree e i k) = ∑ j ∈ range (2^k), weight (i+j) * base^(e (i+j)) := by
  induction k generalizing i with
  | zero => simp [tree, value]
  | succ k ih =>
    rw [tree, valMerge, ih, ih, pow_succ, mul_two, sum_range_add]
    simp only [add_assoc]

def box := Icc (-1295 : ℤ) 1295

lemma valFull (e : ℕ → ℕ) :
    full e = ∑ i ∈ range 1296, weight i * base^(e i) := by
  unfold full
  rw [valShift]
  change value _ = _
  rw [valMerge, valMerge, valTree, valTree, valTree]
  change _ = ∑ i ∈ range (1024 + (256 + 16)), weight i * base^(e i)
  rw [sum_range_add, sum_range_add _ 256 16]
  simp only [zero_add, ← add_assoc]
  rfl

lemma signedSum (f : ℕ → ℕ) :
    (∑ i ∈ range 1296, weight i * f i) = ∑ z ∈ box, f z.natAbs := by
  have hp : (∑ z ∈ box with 0 ≤ z, f z.natAbs) = ∑ i ∈ range 1296, f i := by
    apply sum_bij (fun z _ => z.natAbs)
    · simp [box]; intros; omega
    · simp [box]; intros; omega
    · intro i hi
      refine ⟨i, ?_, by simp⟩
      simp [box, mem_range] at *
      omega
    · intros; rfl
  have hn : (∑ z ∈ box with ¬0 ≤ z, f z.natAbs) = ∑ i ∈ range 1295, f (i+1) := by
    apply sum_bij (fun z _ => z.natAbs - 1)
    · simp [box]; intros; omega
    · simp [box]; intros; omega
    · intro i hi
      refine ⟨-((i : ℤ)+1), ?_, ?_⟩ <;> simp [box, mem_range] at * <;> omega
    · intro z hz
      apply congrArg f
      simp [box] at hz
      omega
  rw [← sum_filter_add_sum_filter_not box (fun z => 0 ≤ z), hp, hn]
  change (∑ i ∈ range (1295 + 1), weight i * f i) =
    (∑ i ∈ range (1295 + 1), f i) + _
  rw [sum_range_succ', sum_range_succ' f]
  simp only [weight, Nat.succ_ne_zero, ↓reduceIte, one_mul, two_mul, sum_add_distrib]
  omega

def triples := box ×ˢ (box ×ˢ box)
def degree (e : ℕ → ℕ) (u : ℤ × ℤ × ℤ) :=
  e u.1.natAbs + (e u.2.1.natAbs + e u.2.2.natAbs)

lemma valCube (e : ℕ → ℕ) :
    cube (full e) = ∑ u ∈ triples, base ^ degree e u := by
  rw [valFull, signedSum (fun i => base ^ e i)]
  simp only [cube, triples, sum_product, degree, pow_add, sum_mul_sum]
  simp only [mul_sum]

lemma digit {α : Type} (S : Finset α) (d : α → ℕ) (b m n : ℕ)
    (h : S.card * m < b) :
    ((∑ u ∈ S, b ^ d u) * m / b^n) % b = (S.filter fun u => d u = n).card * m := by
  have hb : 0 < b := by omega
  let L := S.filter fun u => d u < n
  let G := S.filter fun u => ¬ d u < n
  let E := G.filter fun u => d u = n
  let H := G.filter fun u => ¬d u = n
  have hE : E = S.filter fun u => d u = n := by
    ext u
    simp only [E, G, mem_filter]
    grind
  have hc : E.card * m < b := by
    rw [hE]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right m (card_filter_le _ _)) h
  have hlo : (∑ u ∈ L, b ^ d u) * m < b^n := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      _ = ((∑ u ∈ L, b ^ d u) * b) * m := by ring
      _ ≤ (L.card * b^n) * m := by
        apply Nat.mul_le_mul_right
        rw [sum_mul]
        have hbnd := sum_le_card_nsmul L (fun u => b ^ d u * b) (b^n) (by
          intro u hu
          rw [← pow_succ]
          exact Nat.pow_le_pow_right hb (mem_filter.mp hu).2)
        simpa only [nsmul_eq_mul, Nat.cast_id] using hbnd
      _ = (L.card*m)*b^n := by ring
      _ ≤ (S.card*m)*b^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m (card_filter_le _ _))
      _ < b*b^n := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hb)
      _ = _ := mul_comm _ _
  have hhi : b^(n+1) ∣ ∑ u ∈ H, b^d u := by
    apply dvd_sum
    intro u hu
    simp only [H, G, mem_filter] at hu
    exact Nat.pow_dvd_pow _ (by omega)
  obtain ⟨t, ht⟩ := hhi
  have heq : (∑ u ∈ E, b ^ d u) = E.card * b^n := by
    calc
      _ = ∑ _u ∈ E, b^n := sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
  have hsplit : (∑ u ∈ S, b ^ d u) * m =
      (∑ u ∈ L, b ^ d u) * m + b^n * (E.card * m + b*(t*m)) := by
    have h₁ : (∑ u ∈ L, b ^ d u) + (∑ u ∈ G, b ^ d u) = ∑ u ∈ S, b ^ d u :=
      sum_filter_add_sum_filter_not S (fun u => d u < n) _
    have h₂ : (∑ u ∈ E, b ^ d u) + (∑ u ∈ H, b ^ d u) = ∑ u ∈ G, b ^ d u :=
      sum_filter_add_sum_filter_not G (fun u => d u = n) _
    rw [← h₁, ← h₂, ht, heq, pow_succ]
    ring
  rw [hsplit, Nat.add_mul_div_left _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, hE]

lemma cubeDigit (e : ℕ → ℕ) (j n : ℕ) (hj : j ≤ 2) :
    (((cube (full e) <<< j) >>> (38*n)) % 2^38) =
    (triples.filter fun u => degree e u = n).card * 2^j := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_mul, valCube]
  apply digit
  have hj' : 2^j ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by omega) hj
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hj')
  rw [triples, card_product, card_product, box, Int.card_Icc, base]
  norm_num

def shell (r : ℕ) :=
  let z : ℤ := Nat.sqrt (2*r)
  let I := Finset.Icc (-z) z
  ((I ×ˢ (I ×ˢ I)).filter (fun u => u.1^2+u.2.1^2+u.2.2^2 = (2:ℤ)*r)).card

lemma normEq (u : ℤ × ℤ × ℤ) (r : ℕ) :
    degree fw u = 2*r ↔ u.1^2+u.2.1^2+u.2.2^2 = (2:ℤ)*r := by
  rw [← Nat.cast_inj (R := ℤ)]
  simp only [degree, fw, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq,
    Nat.cast_ofNat, add_assoc]

lemma shellEq (r : ℕ) (hr : r ≤ 838985) :
    (triples.filter fun u => degree fw u = 2*r).card = shell r := by
  have bound : Nat.sqrt (2*r) ≤ 1295 := by
    by_contra! h
    have hm := Nat.le_sqrt.mp (show 1296 ≤ Nat.sqrt (2*r) by omega)
    omega
  unfold shell
  apply congrArg Finset.card
  ext u
  simp only [triples, box, mem_filter, mem_product, mem_Icc, ← normEq]
  constructor
  · rintro ⟨_, he⟩
    refine ⟨?_, he⟩
    simp only [degree, fw, pow_two] at he
    have h₁ := Nat.le_sqrt.mpr (show u.1.natAbs * u.1.natAbs ≤ 2*r by omega)
    have h₂ := Nat.le_sqrt.mpr (show u.2.1.natAbs * u.2.1.natAbs ≤ 2*r by omega)
    have h₃ := Nat.le_sqrt.mpr (show u.2.2.natAbs * u.2.2.natAbs ≤ 2*r by omega)
    omega
  · rintro ⟨hb, he⟩
    exact ⟨by omega, he⟩

lemma revEq (r : ℕ) (hr : r ≤ 838985) :
    (triples.filter fun u => degree bw u = 3*1295^2 - 2*r).card = shell r := by
  rw [← shellEq r hr]
  apply congrArg Finset.card
  ext u
  simp only [mem_filter, triples, box, mem_product, mem_Icc]
  constructor <;> rintro ⟨hu, he⟩ <;> refine ⟨hu, ?_⟩
  all_goals
    have h₁ := Nat.pow_le_pow_left (show u.1.natAbs ≤ 1295 by omega) 2
    have h₂ := Nat.pow_le_pow_left (show u.2.1.natAbs ≤ 1295 by omega) 2
    have h₃ := Nat.pow_le_pow_left (show u.2.2.natAbs ≤ 1295 by omega) 2
    simp only [degree, fw, bw] at *
    omega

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

lemma mark (d k i t : ℕ) (hd : 2 ≤ d)
    (h : (repMask (76*d) k <<< (76*i)).testBit (76*t) = true) :
    ∃ a, t = i + d*a := by
  rw [Nat.testBit_shiftLeft, testBit_repMask (76*d) (by omega)] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, ⟨a, ha⟩, _⟩ := h
  rw [mul_assoc] at ha
  exact ⟨a, by omega⟩

lemma rowSound (d k t : ℕ) (hd : 2 ≤ d) (hu : d ≤ 1000)
    (ht : t < 314635) (hp : Nat.Prime (209715+t)) (hq : Nat.Prime (838985-t))
    (h : (row d k).testBit (76*t) = true) : False := by
  simp only [row, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨a, ha⟩ := mark d k _ t hd h
    apply Nat.not_prime_of_dvd_of_lt (m := d) _ hd (by omega) hp
    have h₁ := Nat.div_add_mod 209715 d
    have h₂ := Nat.div_add_mod (d - 209715 % d) d
    have h₃ := Nat.mod_lt 209715 (show 0 < d by omega)
    refine ⟨209715 / d + 1 + a - (d - 209715 % d) / d, ?_⟩
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  · obtain ⟨a, ha⟩ := mark d k _ t hd h
    apply Nat.not_prime_of_dvd_of_lt (m := d) _ hd (by omega) hq
    have h₁ := Nat.div_add_mod 838985 d
    refine ⟨838985 / d - a, ?_⟩
    rw [Nat.mul_sub]
    omega

lemma sieveSound (l : List (ℕ × ℕ)) (t : ℕ) (ht : t < 314635)
    (hp : Nat.Prime (209715+t)) (hq : Nat.Prime (838985-t)) :
    (sieve l).testBit (76*t) = false := by
  induction l with
  | nil => exact Nat.zero_testBit _
  | cons a l ih =>
    obtain ⟨d,k⟩ := a
    rw [sieve, Nat.testBit_or, ih, Bool.or_false]
    split
    · next h => exact Bool.eq_false_iff.mpr (rowSound d k t h.1 h.2 ht hp hq)
    · exact Nat.zero_testBit _

lemma maskBits (n i : ℕ) : ((1 <<< n) - 1 : ℕ).testBit i = decide (i < n) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

lemma needed (t : ℕ) (ht : t < 314635) : need.testBit (76*t) = true := by
  rw [need, Nat.testBit_and, maskBits,
    testBit_repMask 76 (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨dvd_mul_right _ _, by omega⟩, by omega⟩

lemma spreadZero (x k t : ℕ) (h : ∀ i < 2^k, x.testBit (t+i) = false) :
    (spread x k).testBit t = false := by
  induction k generalizing t with
  | zero => exact h 0 (by simp)
  | succ k ih =>
    rw [pow_succ] at h
    rw [spread, Nat.testBit_or, Nat.testBit_shiftRight, ih t (by
      intro i hi
      exact h i (by omega)), Bool.false_or]
    apply ih
    intro i hi
    rw [show 2^k + t + i = t + (2^k + i) by omega]
    exact h _ (by omega)

lemma sliceBit (x d n t i : ℕ) (ht : t < 314635) (hi : i < 2^5)
    (hn : d + 76*t = 38*n) :
    (slice x d).testBit (76*t+i) = ((x >>> (38*n)) % 2^38).testBit i := by
  rw [slice, Nat.testBit_and, maskBits, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, ← add_assoc, hn,
    decide_eq_true (show 76*t+i < 76*314635+38 by omega),
    decide_eq_true (show i < 38 by omega), Bool.and_true, Bool.true_and]

lemma leftBit (t i j : ℕ) (ht : t < 314635) (hi : i < 2^5) (hj : j ≤ 2) :
    (lhs j).testBit (76*t+i) = (shell (209715+t) * 2^j).testBit i := by
  rw [lhs, sliceBit _ _ (2*(209715+t)) t i ht hi (by omega),
    cubeDigit _ _ _ hj, shellEq (209715+t) (by omega)]

lemma rightBit (t i j : ℕ) (ht : t < 314635) (hi : i < 2^5) (hj : j ≤ 2) :
    (rhs j).testBit (76*t+i) = (shell (838985-t) * 2^j).testBit i := by
  rw [rhs, sliceBit _ _ (3*1295^2 - 2*(838985-t)) t i ht hi (by omega),
    cubeDigit _ _ _ hj, revEq (838985-t) (by omega)]

lemma allDiff (t : ℕ) (ht : t < 314635)
    (hp : Nat.Prime (209715+t)) (hq : Nat.Prime (838985-t)) :
    (mismatch lhs rhs).testBit (76*t) = true := by
  have h := congrArg (fun z : ℕ => z.testBit (76*t)) checked
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, needed t ht,
    sieveSound params t ht hp hq, Nat.zero_testBit, Bool.or_false, Bool.and_true] at h
  exact Bool.eq_true_of_not_eq_false (fun he => by rw [he] at h; contradiction)

lemma diffSound (a b q : ℕ) (h : (diff a b).testBit q = true)
    (e : ∀ i < 2^5, a.testBit (q+i) = b.testBit (q+i)) : False := by
  have hz : (diff a b).testBit q = false := by
    apply spreadZero
    intro i hi
    rw [Nat.testBit_xor, e i hi, Bool.xor_self]
  rw [hz] at h
  contradiction

lemma noPair (t j : ℕ) (ht : t < 314635) (hj : j ≤ 2)
    (hp : Nat.Prime (209715+t)) (hq : Nat.Prime (838985-t))
    (he : shell (209715+t) = 2^j * shell (838985-t) ∨
      shell (838985-t) = 2^j * shell (209715+t)) : False := by
  have h := allDiff t ht hp hq
  simp only [mismatch, Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := h
  rcases he with he | he
  · have hd : (diff (lhs 0) (rhs j)).testBit (76*t) = true := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · exact h₀
      · exact h₁
      · exact h₂
    apply diffSound _ _ _ hd
    intro i hi
    rw [leftBit _ _ _ ht hi (by omega), rightBit _ _ _ ht hi hj, pow_zero, mul_one, he, mul_comm]
  · have hd : (diff (rhs 0) (lhs j)).testBit (76*t) = true := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rw [diff, Nat.xor_comm]; exact h₀
      · exact h₃
      · exact h₄
    apply diffSound _ _ _ hd
    intro i hi
    rw [rightBit _ _ _ ht hi (by omega), leftBit _ _ _ ht hi hj, pow_zero, mul_one, he, mul_comm]

end ShellCert

open ShellCert

theorem Conjectures.Cuts.Refute272d31c5813cdf4c389793f7 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let R := fun r : ℕ =>
          let z : ℤ := Nat.sqrt (2*r)
          let I := Finset.Icc (-z) z
          ((I ×ˢ (I ×ˢ I)).filter (fun u => u.1^2+u.2.1^2+u.2.2^2 = (2:ℤ)*r)).card
        ∃ p q : ℕ, N/5≤p ∧ p<q ∧ p+q=n ∧ Nat.Prime p ∧ Nat.Prime q ∧
          0<R p ∧ ∃ j : ℕ, j≤2 ∧ (R p=2^j*R q ∨ R q=2^j*R p)) := by
  intro h
  have ht := h 20 (by omega) 1048700 (by norm_num) (by norm_num)
    (show Even (1048700 : ℕ) from ⟨524350, by omega⟩)
  obtain ⟨p,q,hp,hpq,hs,pp,pq,_,j,hj,he⟩ := ht
  change 209715 ≤ p at hp
  change shell p = 2^j * shell q ∨ shell q = 2^j * shell p at he
  let t := p - 209715
  have ep : p = 209715+t := by unfold t; omega
  have eq : q = 838985-t := by unfold t; omega
  have tb : t < 314635 := by unfold t; omega
  rw [ep] at pp he
  rw [eq] at pq he
  exact noPair t j tb hj pp pq he
