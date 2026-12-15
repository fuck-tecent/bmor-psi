import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Dist


namespace Fuzzy55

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
  (repMask d (Nat.log2 (B / d) + 1)) <<< (2 * d)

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

def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d (Nat.log2 (B / d) + 1)) <<< (M % d)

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

open Finset

def low (n : ℕ) : ℕ := (1 <<< n) - 1

theorem bit_low (n i : ℕ) : (low n).testBit i = decide (i < n) := by
  simp only [low, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

def full := low 265414
def tree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, d => f d
  | j+1, d => tree f j d ||| tree f j (d+2^j)

def rows (f : ℕ → ℕ) := tree f 9 2 ||| tree f 1 514

def primes := full ^^^ (full &&& (31 ||| rows (compRow 265414)))

def revRow (d : ℕ) := shiftCompRow 265416 265416 d &&& low (265416-d)
def back := (full >>> 2) ^^^ ((full >>> 2) &&& rows revRow)

def strict := primes &&& (back >>> 2)
def loose := primes &&& (back ||| (back >>> 2) ||| (back >>> 4))

def scan (v : ℕ) : ℕ → ℕ
  | 0 => v
  | j+1 =>
    let w := scan v j
    w ^^^ (w <<< (2^j))

def prefixBits (v : ℕ) := (scan v 19 <<< 1) &&& full

def carry : ℕ → ℕ
  | 0 => primes
  | j+1 => carry j &&& prefixBits (carry j)

def plane (j : ℕ) := prefixBits (carry j)

def errors : ℕ → ℕ
  | 0 => 0
  | j+1 => errors j ||| (plane j ^^^ (((plane j ^^^ carry j) <<< 1) &&& full))

def matching (a : ℕ) : ℕ → ℕ
  | 0 => full
  | j+1 => matching a j &&& (if a.testBit j then plane j else full ^^^ plane j)

def dest (b : ℕ) := repMask 256 11 <<< (2*b+1)

def unionMask (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | b::l => f b ||| unionMask f l

def small : List ℕ := [0, 6, 21, 24, 44, 62, 81, 94, 98, 120, 124]
def large : List ℕ := [0, 1, 2, 4, 6, 7, 9, 13, 21, 22, 23, 24, 26, 27, 32, 34, 40, 41, 43, 44, 49, 55, 58, 62, 74, 76, 77, 78, 79, 81, 82, 84, 86, 90, 93, 94, 98, 99, 100, 102, 104, 105, 107, 109, 111, 114, 115, 116, 118, 119, 120, 121, 123, 124]

def exLeft (s : ℕ) (l : List ℕ) :=
  (s &&& matching 77 7) ^^^ (s &&& matching 77 7 &&& unionMask dest l)

def exRight (s : ℕ) (l : List ℕ) :=
  s &&& dest 64 &&& unionMask (fun a => matching a 7) l

theorem recurrence : errors 7 = 0 := by rfl
theorem lzero : exLeft strict small = 0 := by rfl
theorem ltwo : exLeft loose large = 0 := by rfl
theorem rzero : exRight strict large = 0 := by rfl
theorem rtwo : exRight loose small = 0 := by rfl


theorem tree_ok (f : ℕ → ℕ) (p j d : ℕ) :
    (tree f j d).testBit p = true ↔ ∃ i, d ≤ i ∧ i < d+2^j ∧ (f i).testBit p = true := by
  induction j generalizing d with
  | zero =>
    rw [tree, Nat.pow_zero]
    constructor
    · exact fun h => ⟨d,le_rfl,by omega,h⟩
    · rintro ⟨i,hi,hi',h⟩
      rwa [show d = i by omega]
  | succ j ih =>
    rw [tree,Nat.testBit_or,Bool.or_eq_true,ih,ih,Nat.pow_succ]
    constructor
    · rintro (⟨i,h,k,l⟩|⟨i,h,k,l⟩) <;> exact ⟨i,by omega,by omega,l⟩
    · rintro ⟨i,h,k,l⟩
      by_cases e : i < d + 2^j
      · exact Or.inl ⟨i,h,e,l⟩
      · exact Or.inr ⟨i,by omega,by omega,l⟩

theorem rows_ok (f : ℕ → ℕ) (p : ℕ) :
    (rows f).testBit p = true ↔ ∃ i, 2 ≤ i ∧ i ≤ 515 ∧ (f i).testBit p = true := by
  rw [rows,Nat.testBit_or,Bool.or_eq_true,tree_ok,tree_ok]
  constructor
  · rintro (⟨i,h,k,l⟩|⟨i,h,k,l⟩) <;> exact ⟨i,by omega,by omega,l⟩
  · rintro ⟨i,h,k,l⟩
    by_cases e : i < 514
    · exact Or.inl ⟨i,h,e,l⟩
    · exact Or.inr ⟨i,by omega,by omega,l⟩

theorem marked {p : ℕ} (hp : p < 265414) (h5 : 5 ≤ p) (hn : ¬Nat.Prime p) :
    (rows (compRow 265414)).testBit p = true := by
  let d := p.minFac
  have hd : 2 ≤ d := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hs : d*d ≤ p := by
    rw [← Nat.pow_two]
    exact Nat.minFac_sq_le_self (by omega) hn
  have hb : d ≤ 515 := by
    by_contra! hc
    have := Nat.mul_le_mul hc hc
    omega
  have h2 : 2*d ≤ p := le_trans (Nat.mul_le_mul_right d hd) hs
  apply (rows_ok _ _).mpr
  refine ⟨d,hd,hb,?_⟩
  rw [compRow,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    testBit_repMask d (by omega),decide_eq_true_eq,Nat.log2_eq_log_two]
  refine ⟨h2, Nat.dvd_sub (Nat.minFac_dvd p) (dvd_mul_left d 2),?_⟩
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (265414 / d))
  rw [Nat.mul_comm] at h
  exact lt_trans (lt_of_le_of_lt (Nat.sub_le _ _) hp) h

def P := (range 265414).filter (fun p => 5 ≤ p ∧ Nat.Prime p)

theorem full_bit {p : ℕ} (hp : p < 265414) : full.testBit p = true := by
  rw [full,bit_low,decide_eq_true_eq]
  exact hp

theorem prime_bit {p : ℕ} (hp : p < 265414) :
    primes.testBit p = true ↔ p ∈ P := by
  have h31 : (31 : ℕ).testBit p = decide (p < 5) := bit_low 5 p
  rw [primes,Nat.testBit_xor,Nat.testBit_and,full_bit hp,Nat.testBit_or,h31]
  simp only [Bool.true_and,Bool.true_xor,Bool.not_eq_true',Bool.or_eq_false_iff,
    decide_eq_false_iff_not,Nat.not_lt,P,mem_filter,mem_range,hp,true_and]
  constructor
  · rintro ⟨h5,h⟩
    refine ⟨h5,?_⟩
    by_contra hn
    rw [marked hp h5 hn] at h
    contradiction
  · rintro ⟨h5,hn⟩
    refine ⟨h5,?_⟩
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨d,hd,_,hh⟩ := (rows_ok _ _).mp h
    exact not_prime_of_testBit_compRow hd hh hn

theorem back_ok {q x : ℕ} (hq : q ∈ P) (he : x+q=265416) : back.testBit x = true := by
  obtain ⟨_,h5,hpr⟩ := mem_filter.mp hq
  have no : (rows revRow).testBit x = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨d,hd,_,hm⟩ := (rows_ok _ _).mp h
    rw [revRow,Nat.testBit_and,Bool.and_eq_true,bit_low,decide_eq_true_eq] at hm
    have dv := dvd_sub_of_testBit_shiftCompRow hd (by omega) hm.1
    rw [show 265416-x = q by omega] at dv
    exact Nat.not_prime_of_dvd_of_lt dv hd (by omega) hpr
  rw [back,Nat.testBit_xor,Nat.testBit_and,no,Nat.testBit_shiftRight,full_bit (by omega)]
  rfl

theorem prime_info {p : ℕ} (hp : p ∈ P) :
    p < 265414 ∧ primes.testBit p = true ∧ p % 2 = 1 := by
  obtain ⟨h,h5,hpr⟩ := mem_filter.mp hp
  have hlt := mem_range.mp h
  exact ⟨hlt, (prime_bit hlt).mpr hp, hpr.eq_two_or_odd.resolve_left (by omega)⟩

theorem strict_ok {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (h : Nat.dist (p+q) 265414 ≤ 0) :
    strict.testBit p = true := by
  unfold Nat.dist at h
  rw [strict,Nat.testBit_and,Nat.testBit_shiftRight,(prime_info hp).2.1,back_ok hq (by omega)]
  rfl

theorem loose_ok {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (h : Nat.dist (p+q) 265414 ≤ 2) :
    loose.testBit p = true := by
  unfold Nat.dist at h
  obtain ⟨_,hb,hp'⟩ := prime_info hp
  have hq' := (prime_info hq).2.2
  simp only [loose,Nat.testBit_and,hb,Bool.true_and,Nat.testBit_or,Nat.testBit_shiftRight,
    Bool.or_eq_true]
  rcases (show p+q=265416 ∨ 2+p+q=265416 ∨ 4+p+q=265416 by omega) with e|e|e
  · exact Or.inl (Or.inl (back_ok hq e))
  · exact Or.inl (Or.inr (back_ok hq e))
  · exact Or.inr (back_ok hq e)


def rank (p : ℕ) := (P.filter (fun x => x < p)).card

theorem rank_zero : rank 0 = 0 := by simp [rank]

theorem rank_succ (p : ℕ) (hp : p < 265414) :
    rank (p+1) = rank p + (primes.testBit p).toNat := by
  unfold rank
  by_cases hm : p ∈ P
  · have h : P.filter (fun x => x < p+1) = insert p (P.filter (fun x => x < p)) := by
      ext x
      simp only [mem_filter,mem_insert]
      by_cases hx : x = p
      · subst x; simp [hm]
      · simp [hx, show x < p+1 ↔ x < p by omega]
    rw [h,card_insert_of_notMem (by simp), (prime_bit hp).mpr hm]
    rfl
  · have h : P.filter (fun x => x < p+1) = P.filter (fun x => x < p) := by
      ext x
      by_cases hx : x = p
      · subst x; simp [hm]
      · simp [show x < p+1 ↔ x < p by omega]
    have e := Bool.eq_false_iff.mpr (mt (prime_bit hp).mp hm)
    rw [h,e]
    exact (Nat.add_zero _).symm

theorem eq_plane {j t : ℕ} (ht : errors t = 0) (hj : j < t) :
    plane j = (((plane j ^^^ carry j) <<< 1) &&& full) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [errors,Nat.or_eq_zero_iff,Nat.xor_eq_zero_iff] at ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · exact ht.2
    · exact ih ht.1 hl

def Incr (j : ℕ) := ∀ p : ℕ, p < 265414 →
  rank (p+1) / 2^j = rank p / 2^j + ((carry j).testBit p).toNat

theorem parity_add (x : ℕ) (b : Bool) :
    decide ((x + b.toNat) % 2 = 1) = (decide (x % 2 = 1) ^^ b) := by
  cases b <;> simp
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem half_add (x : ℕ) (b : Bool) :
    (x + b.toNat) / 2 = x / 2 + (b && decide (x % 2 = 1)).toNat := by
  cases b
  · simp
  · by_cases h : x % 2 = 1 <;> simp [h] <;> omega

theorem plane_ok_aux {j : ℕ} (hj : j < 7) (inc : Incr j)
    {p : ℕ} (hp : p < 265414) :
    (plane j).testBit p = (rank p).testBit j := by
  have e := eq_plane recurrence hj
  induction p with
  | zero =>
    rw [e,Nat.testBit_and,Nat.testBit_shiftLeft,rank_zero]
    simp
  | succ p ih =>
    have h : p < 265414 := by omega
    rw [e,Nat.testBit_and,full_bit hp,Bool.and_true,Nat.testBit_shiftLeft,
      decide_eq_true (by omega : p.succ ≥ 1),Bool.true_and,Nat.succ_sub_one]
    rw [Nat.testBit_xor,ih h,Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq (x := rank (p+1)),inc p h,parity_add]

theorem inc_ok {j : ℕ} (hj : j ≤ 7) : Incr j := by
  induction j with
  | zero =>
    intro p hp
    simpa only [Nat.pow_zero,Nat.div_one,carry] using rank_succ p hp
  | succ j ih =>
    intro p hp
    have inc := ih (by omega)
    have hbit := plane_ok_aux (by omega) inc hp
    rw [Nat.testBit_eq_decide_div_mod_eq (x := rank p)] at hbit
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      inc p hp,half_add]
    change _ = _ + ((carry j &&& plane j).testBit p).toNat
    rw [Nat.testBit_and,hbit]

theorem matching_ok {p a : ℕ} (hp : p < 265414) (ha : rank p % 128 = a)
    {j : ℕ} (hj : j ≤ 7) : (matching a j).testBit p = true := by
  induction j with
  | zero => exact full_bit hp
  | succ j ih =>
    have h : j < 7 := by omega
    have e : a.testBit j = (rank p).testBit j := by
      rw [← ha,show 128 = 2^7 by rfl,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
    rw [matching,Nat.testBit_and,ih (by omega),Bool.true_and,e]
    have v := plane_ok_aux h (inc_ok (by omega)) hp
    cases he : (rank p).testBit j <;> simp [Nat.testBit_xor,full_bit hp,v,he]


theorem dest_bit {p b : ℕ} (hp : p ∈ P) (hb : b < 128) :
    (dest b).testBit p = true ↔ p / 2 % 128 = b := by
  obtain ⟨hlt,_,ho⟩ := prime_info hp
  rw [dest,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    testBit_repMask 256 (by omega),decide_eq_true_eq]
  constructor
  · rintro ⟨h,⟨k,hk⟩,_⟩
    omega
  · intro h
    exact ⟨by omega,⟨p / 256,by omega⟩,by omega⟩

theorem union_ok (f : ℕ → ℕ) (l : List ℕ) (p : ℕ) :
    (unionMask f l).testBit p = true ↔ ∃ b ∈ l, (f b).testBit p = true := by
  induction l with
  | nil => simp [unionMask]
  | cons b l ih =>
    simp only [unionMask,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨b,Or.inl rfl,h⟩
      · exact ⟨i,Or.inr hi,h⟩
    · rintro ⟨i,rfl|hi,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,h⟩

def R (a b c : ℕ) := ∃ p ∈ P, ∃ q ∈ P, rank p % 128 = a ∧
    p / 2 % 128 = b ∧ Nat.dist (p+q) 265414 ≤ c

def Good (s c : ℕ) := ∀ {p q : ℕ}, p ∈ P → q ∈ P →
    Nat.dist (p+q) 265414 ≤ c → s.testBit p = true

theorem block {s t c d i : ℕ} {l : List ℕ} (hs : Good s c) (ht : Good t d)
    (hl : ∀ b ∈ l, b < 128) (hL : exLeft s l = 0) (hR : exRight t l = 0)
    (h : R 77 i c ∧ R i 64 d) : False := by
  obtain ⟨⟨p,hp,q,hq,ha,hb,hc⟩,⟨u,hu,v,hv,hx,hy,hd⟩⟩ := h
  have found : (s &&& matching 77 7).testBit p = true := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hs hp hq hc, matching_ok (prime_info hp).1 ha le_rfl⟩
  unfold exLeft at hL
  have he := congrArg (fun x : ℕ => x.testBit p) (Nat.xor_eq_zero_iff.mp hL)
  rw [Nat.testBit_and (s &&& matching 77 7),found,Bool.true_and] at he
  obtain ⟨b,hm,hit⟩ := (union_ok _ _ _).mp he.symm
  have hi : i = b := hb.symm.trans ((dest_bit hp (hl b hm)).mp hit)
  have hi' : i ∈ l := hi.symm ▸ hm
  have hitR : (exRight t l).testBit u = true := by
    rw [exRight,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,union_ok]
    exact ⟨⟨ht hu hv hd,(dest_bit hu (by omega)).mpr hy⟩,i,hi',
      matching_ok (prime_info hu).1 hx le_rfl⟩
  rw [hR] at hitR
  simp at hitR

theorem no_route (i : ℕ) : ¬ ((R 77 i 0 ∧ R i 64 2) ∨ (R 77 i 2 ∧ R i 64 0)) := by
  have hs : Good strict 0 := fun hp hq h => strict_ok hp hq h
  have ht : Good loose 2 := fun hp hq h => loose_ok hp hq h
  rintro (h|h)
  · exact block hs ht (by decide) lzero rtwo h
  · exact block ht hs (by decide) ltwo rzero h

theorem empty_bound (f : ℕ → Prop) [DecidablePred f]
    (h : 2 ≤ ((range 128).filter f).card) (hn : ∀ i, ¬f i) : False := by
  have h0 : (range 128).filter f = ∅ := by
    ext i
    simp [hn i]
  rw [h0,card_empty] at h
  omega

end Fuzzy55
open Fuzzy55

theorem Conjectures.Cuts.Refute199d112a689262921c811c32 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let m := 2^(Nat.log 2 k + 3)
      let R := fun a b c : ℕ => ∃ p ∈ P, ∃ q ∈ P,
        (P.filter (fun x => x<p)).card % m=a ∧ p/2 % m=b ∧ Nat.dist (p+q) n ≤ c
      ∀ a < m, ∀ b < m,
        2 ≤ ((Finset.range m).filter (fun i =>
          (R a i 0 ∧ R i b 2) ∨ (R a i 2 ∧ R i b 0))).card) := by
  intro h
  have hm : 2^(Nat.log 2 (Nat.log 2 265414) + 3) = 128 := by rfl
  have H := h 265414 (by omega) ⟨132707,by omega⟩
  dsimp only at H
  rw [hm] at H
  exact empty_bound _ (H 77 (by omega) 64 (by omega)) no_route
