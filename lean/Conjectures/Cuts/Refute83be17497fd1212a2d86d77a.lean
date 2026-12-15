import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
namespace ReserveCert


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


def compRow (B d : ℕ) : ℕ :=
  (repMask d ((B / d).log2 + 1)) <<< (2 * d)

theorem not_prime_of_testBit_compRow {B d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow B d).testBit t = true) : ¬ Nat.Prime t := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  have hdvd : d ∣ t := by
    obtain ⟨m, hm⟩ := hbit.1
    refine ⟨m + 2, ?_⟩
    rw [Nat.mul_add]
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)


def compMask (B : ℕ) : ℕ → ℕ
  | 0 => 3
  | j + 1 => compMask B j ||| compRow B (j + 2)

theorem not_prime_of_testBit_compMask {B t : ℕ} :
    ∀ j : ℕ, (compMask B j).testBit t = true → ¬ Nat.Prime t
  | 0, h => by
    have : t < 2 := by
      by_contra hge
      have hdiv : 3 / 2 ^ t = 0 := Nat.div_eq_of_lt (by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [compMask, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
    intro hp
    have := hp.two_le
    omega
  | j + 1, h => by
    simp only [compMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact not_prime_of_testBit_compMask j h1
    · exact not_prime_of_testBit_compRow (by omega) h2


def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d ((B / d).log2 + 1)) <<< (M % d)

theorem dvd_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ M)
    (h : (shiftCompRow B M d).testBit x = true) : d ∣ (M - x) := by
  simp only [shiftCompRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  obtain ⟨q, hq⟩ := hbit.1
  refine ⟨M / d - q, ?_⟩
  have hdiv : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hle_q : q ≤ M / d := by
    have : d * q ≤ d * (M / d) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub]
  omega


theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)


def ps : List ℕ := [29, 53, 83, 149, 317, 383, 947, 1367, 1433, 1499, 1523, 1583, 1619, 1847, 1889, 1913, 2099, 2129, 2267, 2273, 2339, 2357, 2393, 2399, 2423, 2609, 2879, 2909, 2927, 2969, 3023, 3257, 3329, 3407, 3413, 3449, 3539, 3659, 3863, 3917, 4073, 4127, 4139, 4229, 4397, 4919, 4937, 5153, 5189, 5303, 5333, 5387, 5573, 5693, 5843, 5879, 6089, 6143, 6389, 6449, 6473, 6689, 6719, 6803, 6827, 6899, 6977, 7043, 7079, 7109, 7349, 7433, 7499, 7529, 7547, 7607, 7643, 7727, 7793, 7853, 7907, 7949, 8147, 8363, 8387, 8513, 8537, 8663, 8693, 8699, 8867, 8933, 9059, 9209, 9413, 9479, 9923, 10007, 10079, 10163, 10169, 10193, 10259, 10427, 10589, 10607, 10613, 11057, 11369, 11393, 11489, 11579, 11597, 11657, 11717, 11783, 11909, 11933, 12143, 12149, 12329, 12437, 12473, 12503, 12539, 12713, 12893, 13049, 13109, 13313, 13367, 13487, 13613, 13829, 13883, 13967, 13997, 14033, 14057, 14177, 14369, 14489, 14537, 14543, 14627, 14657, 14747, 14783, 14897, 14939, 15329, 15383, 15497, 15629]
def ds : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 181, 191, 193, 197, 211, 223, 227, 229, 233, 241, 251, 257, 263, 271, 277, 281, 283, 293, 307, 311, 313, 317, 337, 347, 349, 353, 359, 367, 373, 383, 389, 397, 419, 439, 443, 457, 463, 467, 487, 499, 503, 509, 523, 541, 557, 563, 571, 593, 601, 607, 613, 631, 647, 653, 659, 677, 709, 733, 743, 751, 757, 761, 787, 797, 811, 821, 829, 863, 877, 881, 919, 977, 983, 991, 997, 1019, 1033, 1049, 1069]
def rows : List (ℕ × ℕ) := [(1433, 349), (1499, 101), (1523, 891), (1583, 225), (1619, 101), (1847, 389), (1889, 100), (1913, 203), (2099, 40), (2129, 39), (2267, 91), (2273, 69), (2339, 10), (2357, 97), (2393, 167), (2399, 99), (2423, 2), (2609, 9), (2879, 66), (2909, 7), (2927, 39), (2969, 6), (3023, 2), (3257, 11), (3329, 2), (3407, 52), (3413, 16), (3449, 7), (3539, 5), (3659, 5), (3863, 12), (3917, 3), (4073, 5), (4127, 9), (4139, 6), (4229, 2), (4397, 9), (4919, 4), (4937, 5), (5153, 3), (5189, 4), (5303, 4), (5333, 2), (5387, 4), (5573, 4), (5693, 3), (5843, 3), (5879, 1), (6089, 2), (6143, 3), (6389, 2), (6449, 1), (6473, 3), (6689, 2), (6719, 3), (6803, 3), (6827, 3), (6899, 3), (6977, 3), (7043, 3), (7079, 3), (7109, 3), (7349, 2), (7433, 2), (7499, 3), (7529, 3), (7547, 2), (7607, 2), (7643, 2), (7727, 2), (7793, 2), (7853, 2), (7907, 2), (7949, 2), (8147, 2), (8363, 2), (8387, 1), (8513, 2), (8537, 2), (8663, 2), (8693, 2), (8699, 2), (8867, 1), (8933, 2), (9059, 1), (9209, 1), (9413, 2), (9479, 2), (9923, 1), (10007, 1), (10079, 1), (10163, 1), (10169, 1), (10193, 1), (10259, 1), (10427, 1), (10589, 1), (10607, 1), (10613, 1), (11057, 1), (11369, 1), (11393, 1), (11489, 1), (11579, 1), (11597, 1), (11657, 1), (11717, 1), (11783, 1), (11909, 1), (11933, 1), (12143, 1), (12149, 1), (12329, 1), (12437, 1), (12473, 1), (12503, 1), (12539, 1), (12713, 1), (12893, 1), (13049, 1), (13109, 1), (13313, 1), (13367, 1), (13487, 1), (13613, 1), (13829, 1), (13883, 1), (13967, 1), (13997, 1), (14033, 1), (14057, 1), (14177, 1), (14369, 1), (14489, 1), (14537, 1), (14543, 1), (14627, 1), (14657, 1), (14747, 1), (14783, 1), (14897, 1), (14939, 1), (15329, 1), (15383, 1), (15497, 1), (15629, 1)]
def bits : List ℕ → ℕ
  | [] => 0
  | a :: l => (1 <<< a) ||| bits l

theorem bit_mem (x : ℕ) (l : List ℕ) : (bits l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [bits, Nat.shiftLeft_eq, one_mul, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := a) (b := x)]

def sieve : List ℕ → ℕ
  | [] => compMask 16000 125
  | d :: l => shiftCompRow 16000 1275256 d ||| sieve l

theorem clean (x : ℕ) (hx : x < 16000) (hp : Nat.Prime x) (hq : Nat.Prime (1275256-x))
    (l : List ℕ) (hl : l.all (fun d => 2 ≤ d && d ≤ 1200) = true) :
    (sieve l).testBit x = false := by
  induction l with
  | nil =>
    exact Bool.eq_false_iff.mpr (fun h => not_prime_of_testBit_compMask 125 h hp)
  | cons d l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [sieve, Nat.testBit_or, ih hl.2, Bool.or_false]
    exact Bool.eq_false_iff.mpr (fun h =>
      not_prime_sub_of_testBit_shiftCompRow hl.1.1 (by omega) h hq)

set_option maxRecDepth 4096 in
theorem coverage : (sieve ds ||| bits ps ||| 31) % (1 <<< 16000) = (1 <<< 16000) - 1 := by
  exact Eq.refl ((1 <<< 16000) - 1)

def pool := (Finset.Ico 5 16000).filter (fun p => Nat.Prime p ∧ Nat.Prime (1275256-p))

theorem listed {x : ℕ} (h : x ∈ pool) : x ∈ ps := by
  obtain ⟨ha,hp,hq⟩ := Finset.mem_filter.mp h
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ha
  have ht := congrArg (fun z : ℕ => z.testBit x) coverage
  simp only [Nat.shiftLeft_eq, one_mul] at ht
  have hz : (31 : ℕ).testBit x = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 31 < 2^5 by omega) (Nat.pow_le_pow_right (by omega) lo))
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    clean x hi hp hq ds (by rfl), hz, hi, decide_true, Bool.true_and, Bool.false_or,
    Bool.or_false] at ht
  exact (bit_mem x ps).mp ht

def stripe (m r : ℕ) := (repMask m 6) <<< r

theorem marked {x y m r : ℕ} (hx : x ∈ pool) (hy : y ∈ pool) (hm : 947 ≤ m)
    (he : (x+y) % m = r) : (stripe m r).testBit (x+y) = true := by
  have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
  have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).2
  have ha := Nat.div_add_mod (x+y) m
  rw [he] at ha
  rw [stripe, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    testBit_repMask m (by omega), decide_eq_true_eq]
  exact ⟨by omega, ⟨(x+y)/m, by omega⟩, by omega⟩

def sums : List ℕ → ℕ
  | [] => 0
  | x :: l => (bits ps <<< x) ||| sums l

theorem summed {x y : ℕ} (hy : y ∈ ps) (l : List ℕ) (hx : x ∈ l) :
    (sums l).testBit (x+y) = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [sums, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with h | h
    · subst a
      left
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel_left]
      exact ⟨by omega, (bit_mem y ps).mpr hy⟩
    · exact Or.inr (ih h)

def valid (e : ℕ × ℕ) : Bool :=
  947 ≤ e.1 && e.2 < e.1 && (sums ps &&& stripe e.1 e.2) == 0

set_option maxRecDepth 4096 in
theorem okRows : rows.all valid = true := by rfl

set_option maxRecDepth 4096 in
theorem options : ps.all (fun x => x < 400 || x == 947 || x == 1367 ||
    (bits (rows.map Prod.fst)).testBit x) = true := by rfl

variable (groupP : Finset ℕ)
variable (sub : groupP ⊆ pool)
include sub in
theorem inside {x : ℕ} (h : x ∈ groupP) : x ∈ ps := listed (sub h)

def matchesAt (m r : ℕ) := (groupP.product groupP).filter (fun e =>
  e.1 ≠ m ∧ e.2 ≠ m ∧ e.1 < e.2 ∧ (e.1+e.2) % m = r)

def allowed (l : List (ℕ × ℕ)) (x : ℕ) :=
  bits ((l.filter (fun e => e.1 == x)).map Prod.snd) ||| ((1 <<< (x+1)) - 1)

def check (m r : ℕ) (l : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  let a := allowed l x
  (((stripe m r >>> x) &&& bits ps) ||| a) == a

set_option maxRecDepth 4096 in
theorem unpack {m r x y : ℕ} (h : (x,y) ∈ matchesAt groupP m r) :
    x ∈ groupP ∧ y ∈ groupP ∧ x < y ∧ (x+y) % m = r := by
  unfold matchesAt at h
  rw [Finset.mem_filter] at h
  have hh := Finset.mem_product.mp (show (x,y) ∈ groupP ×ˢ groupP from h.1)
  exact ⟨hh.1,hh.2,h.2.2.2.1,h.2.2.2.2⟩

set_option maxRecDepth 4096 in
include sub in
theorem sparse {m r : ℕ} (hm : 947 ≤ m) (l : List (ℕ × ℕ))
    (hc : ps.all (check m r l) = true) :
    (matchesAt groupP m r).card ≤ l.length := by
  refine le_trans (Finset.card_le_card (t := l.toFinset) ?_) l.toFinset_card_le
  rintro ⟨x,y⟩ h
  have hu := unpack groupP (m := m) (r := r) (x := x) (y := y) h
  have hx := hu.1
  have hy := hu.2.1
  have hlt := hu.2.2.1
  have he := hu.2.2.2
  have hv := List.all_eq_true.mp hc x (inside groupP sub hx)
  simp only [check, beq_iff_eq] at hv
  have hb : (allowed l x).testBit y = true := by
    rw [← hv, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      marked (sub hx) (sub hy) hm he, (bit_mem y ps).mpr (inside groupP sub hy)]
    rfl
  change x < y at hlt
  simp only [allowed, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, Bool.or_eq_true, bit_mem, decide_eq_true_eq] at hb
  rcases hb with hb | hb
  · obtain ⟨⟨a,b⟩,ha,hb⟩ := List.mem_map.mp hb
    simp only [List.mem_filter, beq_iff_eq] at ha
    change b = y at hb
    exact List.mem_toFinset.mpr (by rw [← ha.2, ← hb]; exact ha.1)
  · omega

set_option maxRecDepth 4096 in
theorem smallA : ps.all (check 947 263 [(2927,15329),(6473,11783),(7643,10613)]) = true := by rfl
set_option maxRecDepth 4096 in
theorem smallB : ps.all (check 1367 573 [(1433,14177)]) = true := by rfl

include sub in
theorem impossible (m : ℕ) (hm : m ∈ groupP) (hlo : 400 ≤ m)
    (h : ∀ r < m, 5 ≤ (matchesAt groupP m r).card) : False := by
  have ho := List.all_eq_true.mp options m (inside groupP sub hm)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bit_mem] at ho
  rcases ho with ((ha | ha) | ha) | ha
  · omega
  · subst m
    exact (show ¬ (5 ≤ 3) by omega) ((h 263 (by omega)).trans (sparse groupP sub (by omega) _ smallA))
  · subst m
    exact (show ¬ (5 ≤ 1) by omega) ((h 573 (by omega)).trans (sparse groupP sub (by omega) _ smallB))
  · obtain ⟨⟨a,r⟩,hr,he⟩ := List.mem_map.mp ha
    change a = m at he
    subst a
    have hv := List.all_eq_true.mp okRows (m,r) hr
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨x,y⟩,hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 5) (h r hv.1.2))
    have hu := unpack groupP (m := m) (r := r) (x := x) (y := y) hp
    have ht := congrArg (fun z : ℕ => z.testBit (x+y)) hv.2
    simp only [Nat.testBit_and, summed (inside groupP sub hu.2.1) ps (inside groupP sub hu.1),
      marked (sub hu.1) (sub hu.2.1) hv.1.1 hu.2.2.2, Nat.zero_testBit] at ht
    contradiction

end ReserveCert
open ReserveCert
theorem Conjectures.Cuts.Refute83be17497fd1212a2d86d77a : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Ico 5 (2*k^3)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
        ∃ m ∈ P, k^2 ≤ m ∧ ∀ r < m,
          k/4 ≤ ((P.product P).filter (fun e =>
            e.1 ≠ m ∧ e.2 ≠ m ∧ e.1 < e.2 ∧ (e.1+e.2) % m = r)).card) := by
  intro h
  have hh : ∃ m ∈ pool, 400 ≤ m ∧ ∀ r < m, 5 ≤ (matchesAt pool m r).card :=
    h 20 (by omega) 1275256 (by omega) (by omega) ⟨637628, rfl⟩
  exact hh.elim fun m hm => impossible pool (fun _ h => h) m hm.1 hm.2.1 hm.2.2

