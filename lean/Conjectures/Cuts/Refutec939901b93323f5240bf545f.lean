import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace ShortWalk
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

def row (rev : Bool) (d : ℕ) : ℕ :=
  let u := if d % 6 = 5 then d + (d-5)/6 else (5*d-5)/6
  let r := if rev then (675947 + d - u % d) % d else u
  let b := if rev then 675947 - d/6 else 675948
  let v := if rev then 4055687 - 6*r else 6*r+5
  if 2 ≤ d ∧ d ∣ v ∧ (rev = true ∨ d < v) then
    ((repMask d (Nat.log 2 (675948 / d) + 1)) <<< r) &&& ((1 <<< b) - 1)
  else 0

def sieve (rev : Bool) : List ℕ → ℕ
  | [] => 0
  | d :: ds => row rev d ||| sieve rev ds

def pattern {α : Type} [AndOp α] [OrOp α] (a l x r e b m y s f : α) : α :=
  (y &&& (m ||| s ||| (l &&& r) ||| ((b ||| f) &&& (l ||| r)) |||
    (a &&& e &&& (l ||| r)) ||| (b &&& f))) |||
  (x &&& ((m &&& s &&& (b ||| f ||| (a &&& e))) |||
    (b &&& f &&& ((l &&& s) ||| (m &&& r)))))

def cover (p q : ℕ) : ℕ :=
  let u := p ||| q
  let v := p &&& q
  pattern (u <<< 2) (u <<< 1) u (u >>> 1) (u >>> 2)
    (v <<< 2) (v <<< 1) v (v >>> 1) (v >>> 2)

def column (n x b : ℕ) : ℕ :=
  ((x &&& (repMask 20 16 <<< b)) &&& ((1 <<< n) - 1)) <<< (20-b)

def columns (n x : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => columns n x b + column n x b

def rows (rev : Bool) : List (List ℕ) → ℕ
  | [] => 0
  | ds :: rest => sieve rev ds ||| rows rev rest

def divisors : List (List ℕ) :=
  [[5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157] ,
  [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359] ,
  [367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587] ,
  [593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821] ,
  [823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051] ,
  [1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301] ,
  [1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567] ,
  [1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831] ,
  [1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011]]

def marks (rev : Bool) := rows rev divisors ^^^ ((1 <<< 675948) - 1)
def witness := cover (marks false) (marks true)
theorem computation : columns 675948 witness 20 % 1048575 = 4096 := Eq.refl 4096

theorem binary (x n : ℕ) :
    x % 2 ^ n = ∑ i ∈ range n, if x.testBit i then 2 ^ i else 0 := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ← ih, pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h]

theorem modeq_sum (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i ≡ g i [MOD 1048575]) :
    (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [MOD 1048575] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h _ (by omega))

theorem column_eq (n x b : ℕ) (hn : n ≤ 675948) (hb : b < 20) :
    column n x b ≡ (∑ i ∈ range n, if x.testBit i = true ∧ i % 20 = b then 1 else 0)
      [MOD 1048575] := by
  unfold column
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq 1, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    binary, sum_mul]
  apply modeq_sum
  intro i hi
  have hz : 20 ∣ i-b ∧ i ≥ b ↔ i % 20 = b := by omega
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_repMask _ (by omega)]
  by_cases he : x.testBit i = true ∧ i % 20 = b
  · have hp : 20 ∣ i-b ∧ i ≥ b := hz.mpr he.2
    have hl : i-b < 20 * 2^16 := by norm_num; omega
    simp only [he.1, ge_iff_le, hp.2, hp.1, hl, and_self, decide_true, Bool.true_and,
      he.2, ite_true]
    obtain ⟨k,hk⟩ := hp.1
    rw [← pow_add, show i+(20-b) = 20*(k+1) by omega, pow_mul]
    have h : 2^20 ≡ 1 [MOD 1048575] := by rfl
    simpa using h.pow (k+1)
  · rw [ite_eq_right he, ite_eq_right (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro h
      exact he ⟨h.1, hz.mp ⟨h.2.2.1,h.2.1⟩⟩), zero_mul]

theorem columns_eq (n x b : ℕ) (hn : n ≤ 675948) (hb : b ≤ 20) :
    columns n x b ≡ (∑ i ∈ range n, if x.testBit i = true ∧ i % 20 < b then 1 else 0)
      [MOD 1048575] := by
  induction b with
  | zero => simp [columns, Nat.ModEq]
  | succ b ih =>
    rw [columns]
    have h := (ih (by omega)).add (column_eq n x b hn hb)
    rw [← sum_add_distrib] at h
    apply h.trans
    apply congrArg (fun z => z % 1048575)
    apply sum_congr rfl
    intro i _
    cases hbit : x.testBit i <;> simp only [Bool.false_eq_true, false_and, ite_false, true_and] <;> split_ifs <;> omega

theorem count_bound (n x : ℕ) (hn : n ≤ 675948) (hc : columns n x 20 % 1048575 = 4096) :
    ((range n).filter (fun i => x.testBit i = true)).card = 4096 := by
  have h := columns_eq n x 20 hn le_rfl
  simp only [show ∀ i : ℕ, i % 20 < 20 from fun _ => Nat.mod_lt _ (by omega),
    and_true, sum_boole, Nat.cast_id] at h
  have hs := card_filter_le (range n) (fun i => x.testBit i = true)
  rw [card_range] at hs
  unfold Nat.ModEq at h
  rw [hc, Nat.mod_eq_of_lt (by omega)] at h
  exact h.symm

def signs (a l x r e b m y s f : Prop) : Prop :=
  (y ∧ (m ∨ s ∨ (l ∧ r) ∨ ((b ∨ f) ∧ (l ∨ r)) ∨
    (a ∧ e ∧ (l ∨ r)) ∨ (b ∧ f))) ∨
  (x ∧ ((m ∧ s ∧ (b ∨ f ∨ (a ∧ e))) ∨
    (b ∧ f ∧ ((l ∧ s) ∨ (m ∧ r)))))

def event (a l x r e : ℕ) : Prop :=
  signs (1 ≤ a) (1 ≤ l) (1 ≤ x) (1 ≤ r) (1 ≤ e)
    (2 ≤ a) (2 ≤ l) (2 ≤ x) (2 ≤ r) (2 ≤ e)

instance (a l x r e : ℕ) : Decidable (event a l x r e) := by
  unfold event signs
  infer_instance

def score : ℕ → ℕ
  | 0 => 18
  | 1 => 17
  | 2 => 15
  | 3 => 11
  | 4 => 7
  | 5 => 4
  | _ => 0

theorem table : ∀ a l x r e : Fin 3,
    score (x.val+r.val+e.val) + score (x.val+r.val+x.val) +
    (score (x.val+l.val+x.val) + score (x.val+l.val+a.val)) < 32 →
    event a.val l.val x.val r.val e.val := by decide +kernel

noncomputable def z : ℂ := ((12:ℂ)+5*Complex.I)/13

theorem lower (j : ℕ) (hj : j ≤ 6) :
    (score j : ℝ) ≤ 8 + 10 * (z ^ j).re := by
  interval_cases j <;> norm_num [score, z, pow_succ, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im]

theorem phase {a l x r e : ℕ}
    (ha : a ≤ 2) (hl : l ≤ 2) (hx : x ≤ 2) (hr : r ≤ 2) (he : e ≤ 2)
    (h : (z^(x+r+e) + z^(x+r+x) + (z^(x+l+x) + z^(x+l+a))).re < 0) :
    event a l x r e := by
  apply table ⟨a,by omega⟩ ⟨l,by omega⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ ⟨e,by omega⟩
  change score (x+r+e) + score (x+r+x) + (score (x+l+x) + score (x+l+a)) < 32
  suffices h' : ((score (x+r+e) + score (x+r+x) +
      (score (x+l+x) + score (x+l+a)) : ℕ) : ℝ) < 32 by exact_mod_cast h'
  simp only [Complex.add_re] at h
  push_cast
  linarith only [h, lower (x+r+e) (by omega), lower (x+r+x) (by omega),
    lower (x+l+x) (by omega), lower (x+l+a) (by omega)]

def value (rev : Bool) (i : ℕ) := if rev then 4055687 - 6*i else 6*i+5

theorem row_aux (rev : Bool) (d r k i : ℕ) (hd : 2 ≤ d) (hv : d ∣ value rev r)
    (hh : rev = true ∨ d < value rev r)
    (h : (((repMask d k) <<< r) &&&
      ((1 <<< (if rev then 675947 - d/6 else 675948)) - 1)).testBit i = true) :
    ¬ Nat.Prime (value rev i) := by
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.shiftLeft_eq 1, one_mul,
    Nat.testBit_two_pow_sub_one, testBit_repMask _ (by omega)] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hle,hm,_⟩,hi⟩ := h
  have mult := dvd_mul_of_dvd_right hm 6
  apply Nat.not_prime_of_dvd_of_lt _ hd
  · cases rev <;> simp [value] at * <;> omega
  · cases rev
    · simp [value] at hv ⊢
      rw [show 6*i+5 = 6*r+5 + 6*(i-r) by omega]
      exact dvd_add hv mult
    · simp [value] at hv hi ⊢
      rw [show 4055687-6*i = (4055687-6*r) - 6*(i-r) by omega]
      exact Nat.dvd_sub hv mult

theorem row_sound (rev : Bool) (d i : ℕ) (hp : Nat.Prime (value rev i)) :
    (row rev d).testBit i = false := by
  let u := if d % 6 = 5 then d + (d-5)/6 else (5*d-5)/6
  let r := if rev then (675947 + d - u % d) % d else u
  suffices ∀ t : ℕ, (if 2 ≤ d ∧ d ∣ value rev t ∧ (rev = true ∨ d < value rev t) then
      (((repMask d (Nat.log 2 (675948 / d) + 1)) <<< t) &&&
      ((1 <<< (if rev then 675947 - d/6 else 675948)) - 1)) else 0).testBit i = false from this r
  intro t
  by_cases h : 2 ≤ d ∧ d ∣ value rev t ∧ (rev = true ∨ d < value rev t)
  · rw [ite_eq_left h]
    apply Bool.eq_false_iff.mpr
    intro he
    exact row_aux rev d t _ i h.1 h.2.1 h.2.2 he hp
  · rw [ite_eq_right h]
    simp

theorem sieve_sound (rev : Bool) (i : ℕ) (hp : Nat.Prime (value rev i)) (ds : List ℕ) :
    (sieve rev ds).testBit i = false := by
  induction ds with
  | nil => simp [sieve]
  | cons d ds ih => simp [sieve, Nat.testBit_or, row_sound rev d i hp, ih]

theorem rows_sound (rev : Bool) (i : ℕ) (hp : Nat.Prime (value rev i)) (ds : List (List ℕ)) :
    (rows rev ds).testBit i = false := by
  induction ds with
  | nil => simp [rows]
  | cons d ds ih => simp [rows, Nat.testBit_or, sieve_sound rev i hp, ih]

theorem mark_prime (rev : Bool) (i : ℕ) (hi : i < 675948) (hp : Nat.Prime (value rev i)) :
    (marks rev).testBit i = true := by
  rw [marks, Nat.testBit_xor, rows_sound rev i hp, Nat.shiftLeft_eq 1, one_mul,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  rfl

def tracked (p q t j : ℕ) : Prop :=
  (1 ≤ j → (p ||| q).testBit t = true) ∧ (2 ≤ j → (p &&& q).testBit t = true)

theorem covered {p q t a l x r e : ℕ} (ht : 2 ≤ t)
    (ha : tracked p q (t-2) a) (hl : tracked p q (t-1) l)
    (hx : tracked p q t x) (hr : tracked p q (t+1) r)
    (he : tracked p q (t+2) e) (h : event a l x r e) :
    (cover p q).testBit t = true := by
  unfold tracked at ha hl hx hr he
  unfold cover
  generalize hu : p ||| q = u at *
  generalize hv : p &&& q = v at *
  simp only [pattern, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, ge_iff_le, ht, show 1 ≤ t by omega, decide_true, Bool.true_and,
    Bool.and_eq_true, Bool.or_eq_true, show 1+t = t+1 by omega, show 2+t = t+2 by omega]
  unfold event signs at h
  grind only

def load (P : Finset ℕ) (i : ℕ) :=
  (if i ∈ P then 1 else 0 : ℕ) + (if 4055692-i ∈ P then 1 else 0 : ℕ)

theorem tracked_at (P : Finset ℕ) (hp : ∀ i ∈ P, Nat.Prime i) (t j : ℕ)
    (ht : t < 675948) (hj : j = 6*t+5) : tracked (marks false) (marks true) t (load P j) := by
  have hf (h : j ∈ P) : (marks false).testBit t = true := by
    apply mark_prime _ _ ht
    rw [show value false t = j from hj.symm]
    exact hp _ h
  have hg (h : 4055692-j ∈ P) : (marks true).testBit t = true := by
    apply mark_prime _ _ ht
    rw [show value true t = 4055692-j by simp [value]; omega]
    exact hp _ h
  simp only [tracked, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true]
  unfold load
  split_ifs <;> simp_all only [le_refl, true_or, or_true, and_self, implies_true] <;> grind

theorem double_mod (P : Finset ℕ) (hp : ∀ i ∈ P, Nat.Prime i) (j : ℕ)
    (hlo : 4 ≤ j) (hhi : j ≤ 4055688) (hd : 2 ≤ load P j) : j % 6 = 5 := by
  have h1 : j ∈ P := by unfold load at hd; split_ifs at hd <;> first | assumption | omega
  have h2 : 4055692-j ∈ P := by unfold load at hd; split_ifs at hd <;> first | assumption | omega
  have h3 (i : ℕ) (hi : 4 ≤ i) (h : i ∈ P) : ¬ 3 ∣ i :=
    fun hdiv => Nat.not_prime_of_dvd_of_lt hdiv (by omega) (by omega) (hp _ h)
  have h4 := h3 j hlo h1
  have h5 := h3 (4055692-j) (by omega) h2
  have h6 := (hp _ h1).eq_two_or_odd
  have ho : j % 6 = 1 ∨ j % 6 = 3 ∨ j % 6 = 5 := by
    have hh : j % 6 % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
      omega
    omega
  rcases ho with ho|ho|ho
  · exact (h5 ⟨1351897-2*(j/6), by omega⟩).elim
  · exact (h4 ⟨2*(j/6)+1, by omega⟩).elim
  · exact ho

theorem double_near {a l x r e : ℕ} (h : event a l x r e) :
    2 ≤ l ∨ 2 ≤ x ∨ 2 ≤ r := by
  unfold event signs at h
  grind only

theorem load_le (P : Finset ℕ) (i : ℕ) : load P i ≤ 2 := by
  unfold load
  split_ifs <;> omega

noncomputable def walk (P : Finset ℕ) (i : ℕ) : ℂ :=
  ∑ a ∈ ({6,4055692-6} : Finset ℕ), ∑ b ∈ ({6,4055692-6} : Finset ℕ),
    z^(load P i + load P ((i+a) % 4055692) + load P ((i+a+b) % 4055692))

theorem walk_event (P : Finset ℕ) (i : ℕ) (hl : 20 ≤ i) (hr : i < 4055672)
    (h : (walk P i).re < 0) :
    event (load P (i-12)) (load P (i-6)) (load P i) (load P (i+6)) (load P (i+12)) := by
  unfold walk at h
  generalize hd : 4055692-6 = d at h
  have hn : 6 ≠ d := by omega
  simp only [ sum_pair hn,
    show (i+6) % 4055692 = i+6 by omega,
    show (i+6+6) % 4055692 = i+12 by omega,
    show (i+6+(d)) % 4055692 = i by omega,
    show (i+(d)) % 4055692 = i-6 by omega,
    show (i+(d)+6) % 4055692 = i by omega,
    show (i+(d)+(d)) % 4055692 = i-12 by omega] at h
  exact phase (load_le _ _) (load_le _ _) (load_le _ _) (load_le _ _) (load_le _ _) h

theorem walk_hit (P : Finset ℕ) (hp : ∀ i ∈ P, Nat.Prime i)
    (i : ℕ) (hl : 20 ≤ i) (hr : i < 4055672) (h : (walk P i).re < 0) :
    i = 6*(i/6)+5 ∧ witness.testBit (i/6) = true := by
  have he := walk_event P i hl hr h
  have hm : i % 6 = 5 := by
    rcases double_near he with hy|hy|hy
    · have hh := double_mod P hp (i-6) (by omega) (by omega) hy
      omega
    · exact double_mod P hp i (by omega) (by omega) hy
    · have hh := double_mod P hp (i+6) (by omega) (by omega) hy
      omega
  refine ⟨by omega, ?_⟩
  apply covered (p := marks false) (q := marks true) (t := i/6) (by omega) _ _ _ _ _ he
  all_goals apply tracked_at P hp <;> omega

theorem walk_count (P : Finset ℕ) (hp : ∀ i ∈ P, Nat.Prime i) :
    ((range 4055692).filter (fun i => (walk P i).re < 0)).card ≤ 4136 := by
  let s := (range 675948).filter (fun i => witness.testBit i = true)
  have hs : s.card = 4096 := count_bound 675948 witness le_rfl computation
  let f := fun t : ℕ => 6*t+5
  have hi : (s.image f).card ≤ 4096 := card_image_le.trans hs.le
  have hu : ((range 20 ∪ Ico 4055672 4055692) ∪ s.image f).card ≤ 4136 := by
    apply (card_union_le _ _).trans
    have hc := card_union_le (range 20) (Ico 4055672 4055692)
    rw [card_range, Nat.card_Ico] at hc
    omega
  apply le_trans (card_le_card _) hu
  intro i h
  obtain ⟨hin,hw⟩ := mem_filter.mp h
  have hb := mem_range.mp hin
  by_cases hl : i < 20
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_range.mpr hl))))
  by_cases hr : 4055672 ≤ i
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_Ico.mpr ⟨hr,hb⟩))))
  obtain ⟨hi',hit⟩ := walk_hit P hp i (by omega) (by omega) hw
  exact mem_union.mpr (.inr (mem_image.mpr ⟨i/6,
    mem_filter.mpr ⟨mem_range.mpr (by omega),hit⟩, hi'.symm⟩))

end ShortWalk
open ShortWalk

theorem Conjectures.Cuts.Refutec939901b93323f5240bf545f : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let h := fun i : ℕ => (if i ∈ P then 1 else 0 : ℕ) +
        (if n-i ∈ P then 1 else 0 : ℕ)
      let z := ((12:ℂ)+5*Complex.I)/13
      let D : Finset ℕ := {6,n-6}
      let A := fun i : ℕ => ∑ a ∈ D, ∑ b ∈ D,
        z^(h i + h ((i+a) % n) + h ((i+a+b) % n))
      n ≤ 2*k^2 * ((Finset.range n).filter (fun i => (A i).re < 0)).card) := by
  intro hall
  let P := (Finset.Ico 3 4055692).filter Nat.Prime
  have hp : ∀ i ∈ P, Nat.Prime i := fun _ hi => (Finset.mem_filter.mp hi).2
  have hc := walk_count P hp
  have hh := hall 4055692 (by omega) ⟨2027846, by omega⟩
  change 4055692 ≤ 2*(Nat.log 2 4055692+1)^2 *
    ((Finset.range 4055692).filter (fun i => (walk P i).re < 0)).card at hh
  have hk : Nat.log 2 4055692 = 21 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  rw [hk] at hh
  omega
