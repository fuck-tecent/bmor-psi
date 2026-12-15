import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






import Mathlib.Data.Finset.Card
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


def compRow (B d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (2 * d)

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
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (M % d)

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


def ban (j i : ℕ) : ℕ :=
  let code : ℕ := match j with
    | 0 => 1
    | 1 => 36
    | 2 => 170240
    | 3 => 2344229658535186
    | 4 => 3678427430106587960652084985551735921350919099424
    | 5 => 56023711346398862772585693150792303228536263047732370644007466444868320591640971795912368797149561259308285243851685229879958940539645512917658
    | _ => 0
  (code >>> (2*i)) % 4
def exceptions : List ℕ := [19949, 20753, 23561, 23831, 23879, 24953, 25121, 26189, 28289, 28751, 34883, 35099, 36563, 37691, 37781, 40559, 43403, 43913, 89399, 89909, 92753, 101429, 101771, 101921, 103043, 103391, 104561, 105023, 107123, 108191, 108359, 109433, 109481, 109751, 112559, 113363]
def factors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]
def tree : ℕ → ℕ → ℕ
  | 0, i =>
    let l := (i * 133312 + 728) / 729
    let u := ((i+1) * 133312 + 728) / 729
    (2 ^ (u-l) - 1) <<< l
  | r+1, i =>
    let child := fun t => if t = ban (5-r) i % 3 then 0 else tree r (3*i+t)
    child 0 ||| child 1 ||| child 2

def sieve : List ℕ → ℕ
  | [] => 0
  | d :: ds => if 2 ≤ d ∧ d ≤ 365 then
      compRow 133312 d ||| shiftCompRow 133312 133312 d ||| sieve ds
    else sieve ds

def bits : List ℕ → ℕ
  | [] => 0
  | d :: ds => (1 <<< d) ||| bits ds

theorem cert : tree 6 0 &&& (sieve factors ||| bits exceptions) = tree 6 0 := by
  rfl


theorem sieve_sound {p : ℕ} (hp : p.Prime) (hq : (133312-p).Prime)
    (h : p + 730 ≤ 133312) (ds : List ℕ) : (sieve ds).testBit p = false := by
  induction ds with
  | nil => simp [sieve]
  | cons d ds ih =>
    rw [sieve]
    split
    · rename_i hd
      have ha : (compRow 133312 d).testBit p ≠ true :=
        fun e => not_prime_of_testBit_compRow hd.1 e hp
      have hb : (shiftCompRow 133312 133312 d).testBit p ≠ true :=
        fun e => not_prime_sub_of_testBit_shiftCompRow hd.1 (by omega) e hq
      simp [Nat.testBit_or, ih, Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hb]
    · exact ih

theorem in_bits (p : ℕ) (ds : List ℕ) : (bits ds).testBit p = true → p ∈ ds := by
  induction ds with
  | nil => simp [bits]
  | cons d ds ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, List.mem_cons]
    exact fun h => h.imp Eq.symm ih

def idx (p j : ℕ) := p * 3^j / 133312

theorem covered (p : ℕ)
    (h : ∀ j ∈ Finset.range 6, idx p (j+1) % 3 ≠ ban j (idx p j) % 3)
    (r j : ℕ) (hj : j+r = 6) : (tree r (idx p j)).testBit p = true := by
  induction r generalizing j with
  | zero =>
    have : j = 6 := by omega
    subst j
    simp only [tree, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq]
    have he : idx p 6 = p * 729 / 133312 := rfl
    omega
  | succ r ih =>
    have hw := ih (j+1) (by omega)
    have hn := h j (Finset.mem_range.mpr (by omega))
    have he : idx p (j+1) = 3 * idx p j + idx p (j+1) % 3 := by
      unfold idx
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    have hj' : 5-r = j := by omega
    rw [tree, hj']
    simp only [Nat.testBit_or, Bool.or_eq_true]
    have aux (t : ℕ) (ht : idx p (j+1) % 3 = t) :
        (if t = ban j (idx p j) % 3 then 0 else tree r (3 * idx p j + t)).testBit p = true := by
      rw [← ht, ite_eq_right hn, ← he]
      exact hw
    rcases (show idx p (j+1) % 3 = 0 ∨ idx p (j+1) % 3 = 1 ∨ idx p (j+1) % 3 = 2 by omega) with e|e|e
    · exact Or.inl (Or.inl (aux 0 e))
    · exact Or.inl (Or.inr (aux 1 e))
    · exact Or.inr (aux 2 e)

theorem bound (p : ℕ) (hlt : p < 133312) (hp : p.Prime) (hq : (133312-p).Prime)
    (h : ∀ j ∈ Finset.range 6, idx p (j+1) % 3 ≠ ban j (idx p j) % 3) :
    p ∈ exceptions := by
  have low : p + 730 ≤ 133312 := by
    by_contra hn
    apply h 1 (Finset.mem_range.mpr (by omega))
    have e : idx p 1 = 2 := by change p * 3 / 133312 = 2; omega
    rw [e]
    change p * 9 / 133312 % 3 = 2
    rw [show p * 9 / 133312 = 8 by omega]
  have ht := covered p h 6 0 rfl
  have hz : idx p 0 = 0 := by simp [idx, Nat.div_eq_of_lt hlt]
  rw [hz] at ht
  have hh := congrArg (fun m : ℕ => m.testBit p) cert
  rw [Nat.testBit_and, Nat.testBit_or, ht, sieve_sound hp hq low] at hh
  exact in_bits p exceptions hh

end FastBitmaskSieve
open FastBitmaskSieve


theorem Conjectures.Cuts.Refute47afebad73686bbb7aa1ce04 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let d := k/3
      let b := fun p j : ℕ => p*3^j/n
      ∀ f : ℕ → ℕ → ℕ,
        n*2^d ≤ k^2*3^d*((C.filter (fun p =>
          ∀ j ∈ Finset.range d, b p (j+1) % 3 ≠ f j (b p j) % 3)).card)) := by
  intro H
  have hn := H 133312 (by omega) ⟨66656, rfl⟩ ban
  have hl : Nat.log 2 133312 = 17 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by change 131072 ≤ 133312; omega)
      (by change 133312 < 262144; omega)
  let P := (Finset.Ico 3 133312).filter Nat.Prime
  let C := P.filter (fun p => 133312-p ∈ P)
  let S := C.filter (fun p => ∀ j ∈ Finset.range 6,
    idx p (j+1) % 3 ≠ ban j (idx p j) % 3)
  rw [hl] at hn
  change 8531968 ≤ 236196 * S.card at hn
  have hs : S ⊆ exceptions.toFinset := by
    intro p hp
    obtain ⟨hc, hf⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hc
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp ha
    exact List.mem_toFinset.mpr (bound p (Finset.mem_Ico.mp hi).2 hpr
      (Finset.mem_filter.mp hb).2 hf)
  have hcard := (Finset.card_le_card hs).trans exceptions.toFinset_card_le
  change S.card ≤ 36 at hcard
  omega

