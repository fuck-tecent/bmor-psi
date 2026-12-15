import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat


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

end FastBitmaskSieve
open Finset
namespace Mb
def base : ℕ := 1 <<< 400
def geom : ℕ → ℕ
| 0 => 0
| i+1 => 1 + base * geom i
def pack : ℕ → ℕ
| 0 => 1
| i+1 => pack i * geom (i+1)
def row : ℕ → ℕ → ℕ
| 0, j => if j = 0 then 1 else 0
| i+1, j => ∑ d ∈ range (min i j+1), row i (j-d)
def block (i t j : ℕ) := ∑ d ∈ range (min t (j+1)), row i (j-d)
theorem bound (i j : ℕ) : row i j ≤ i.factorial := by
  induction i generalizing j with
  | zero => simp [row]; split <;> omega
  | succ i ih =>
    rw [row, Nat.factorial_succ]
    calc
      _ ≤ ∑ _d ∈ range (min i j+1), i.factorial := sum_le_sum fun d _ => ih _
      _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]; exact Nat.mul_le_mul_right _ (by omega)
def Valid (x : ℕ) (f : ℕ → ℕ) := ∀ j, x / base^j % base = f j
theorem bp : 1 < base := by exact of_decide_eq_true rfl
theorem vp {x y : ℕ} {f g : ℕ → ℕ} (a : Valid x f) (b : Valid y g)
    (h : ∀ j, f j + g j < base) : Valid (x+y) (fun j => f j + g j) := by
  intro j
  have aux : (x+y) / base^j = x / base^j + y / base^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      generalize hx : x / base^j = u
      generalize hy : y / base^j = v
      have c : u % base + v % base < base := by rw [← hx, ← hy, a j, b j]; exact h j
      have e : u+v = u % base + v % base + base*(u/base + v/base) := by
        rw [mul_add]
        have := Nat.mod_add_div u base
        have := Nat.mod_add_div v base
        omega
      rw [e, Nat.add_mul_div_left _ _ (by have := bp; omega), Nat.div_eq_of_lt c, zero_add]
  rw [aux, Nat.add_mod, a j, b j, Nat.mod_eq_of_lt (h j)]
def sh (f : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| j+1 => f j
theorem vs {x : ℕ} {f : ℕ → ℕ} (a : Valid x f) : Valid (base*x) (sh f) := by
  rintro (_|j)
  · simp [sh]
  · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by have := bp; omega)]
    exact a j
theorem step (i t : ℕ) : block i (t+1) = fun j => row i j + sh (block i t) j := by
  funext j
  cases j with
  | zero => simp [block, sh]
  | succ j =>
    unfold block
    rw [show min (t+1) (j+1+1) = min t (j+1)+1 by omega, sum_range_succ']
    simp [sh, add_comm]
theorem mainV (i : ℕ) (hi : i ≤ 80) : Valid (pack i) (row i) := by
  induction i with
  | zero =>
    rintro (_|j)
    · simpa [pack,row] using Nat.mod_eq_of_lt bp
    · have p : 1 < base^(j+1) := Nat.one_lt_pow (by omega) bp
      simp [pack,row,Nat.div_eq_of_lt p]
  | succ i ih =>
    have w := ih (by omega)
    have aux (t : ℕ) (ht : t ≤ i+1) : Valid (pack i * geom t) (block i t) := by
      induction t with
      | zero => simp [geom,Valid,block]
      | succ t it =>
        rw [geom, mul_add, mul_one, mul_left_comm, step]
        apply vp w (vs (it (by omega)))
        intro j
        change (fun j => row i j + sh (block i t) j) j < base
        rw [← step]
        have e : block i (t+1) j ≤ row (i+1) j := by
          rw [row]
          exact sum_le_sum_of_subset (range_mono (by omega : min (t+1) (j+1) ≤ min i j+1))
        exact lt_of_le_of_lt (e.trans ((bound _ _).trans (Nat.factorial_le hi))) (by exact of_decide_eq_true rfl)
    rw [pack]
    have e : row (i+1) = block i (i+1) := by
      funext j
      rw [row,block,show min (i+1) (j+1) = min i j+1 by omega]
    rw [e]
    exact aux _ le_rfl

open FastBitmaskSieve
def hits : List ℕ := [6, 9, 18, 39, 66, 93, 123, 144, 171, 213, 291, 321, 324, 348, 369, 429, 453, 468, 528, 543, 594, 606, 639, 684, 711, 783, 789, 801, 816, 858, 954, 996, 1038, 1101, 1104, 1116, 1131, 1146, 1188, 1194, 1326, 1368, 1908, 1959, 1971, 1998, 2004, 2118, 2358, 2406, 2484, 2508, 2523, 2634, 2649, 2664, 2718, 2733, 2928, 2946, 2988, 3021, 3048, 3069, 3084, 3099, 3126]
def divs : List ℕ := [1, 3, 5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45, 51, 57, 59, 65, 71, 81, 87, 95, 99, 101, 111, 125, 129, 135, 137, 149, 161, 165, 191, 197, 209, 225, 227, 231, 237, 239, 249, 275, 279, 281, 291, 311, 357, 365, 371, 377, 387, 395, 417, 437, 455, 459, 465, 519, 555, 561, 567, 575, 585, 597, 599, 611, 675, 717, 737, 749, 809, 821, 881, 969, 1101, 1149, 1151, 1179, 1215, 1227]
def small : List ℕ := [1, 3, 5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45, 51, 57, 59, 65, 69, 71, 77]
def dots : List ℕ → ℕ
| [] => 0
| j::l => (1 <<< (5+2*j)) ||| dots l
def lefts : List ℕ → ℕ
| [] => 0
| d::l => compRow 6325 (d+2) ||| lefts l
def rights : List ℕ → ℕ
| [] => 0
| d::l => shiftCompRow 6325 1524724 (d % 1300 + 2) ||| rights l
def need := repMask 2 12 <<< 5
def cover := dots hits ||| lefts small ||| rights divs
def region : ℕ := (1 <<< 6326)-1
theorem screen : (need &&& region) &&& cover = need &&& region := by rfl
def mass (x : ℕ) : List ℕ → ℕ
| [] => 0
| j::l => (x >>> (400*j)) % base + mass x l
theorem low : 400 * mass (pack 80) hits < Nat.factorial 80 := by exact of_decide_eq_true rfl
theorem listed (j : ℕ) (l : List ℕ) (h : (dots l).testBit (5+2*j) = true) : j ∈ l := by
  induction l with
  | nil => simp [dots] at h
  | cons a l ih =>
    simp only [dots,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with h|h
    · exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons.mpr (.inr (ih h))
theorem noL (x : ℕ) (l : List ℕ) (h : (lefts l).testBit x = true) : ¬ Nat.Prime x := by
  induction l with
  | nil => simp [lefts] at h
  | cons a l ih =>
    rw [lefts,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (not_prime_of_testBit_compRow (by omega)) ih
theorem noR (x : ℕ) (hx : x ≤ 6325) (l : List ℕ) (h : (rights l).testBit x = true) :
    ¬ Nat.Prime (1524724-x) := by
  induction l with
  | nil => simp [rights] at h
  | cons a l ih =>
    rw [rights,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) h
    · exact ih h
theorem inclusion (j : ℕ) (hj : j < 3161) (p : Nat.Prime (5+2*j)) (q : Nat.Prime (1524724-(5+2*j))) :
    j ∈ hits := by
  have a : need.testBit (5+2*j) = true := by
    rw [need,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,testBit_repMask 2 (by omega),decide_eq_true_eq]
    exact ⟨by omega, ⟨j,by omega⟩,by change _ < 8192; omega⟩
  have b : region.testBit (5+2*j) = true := by
    rw [region,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  have e := congrArg (fun n : ℕ => n.testBit (5+2*j)) screen
  simp only [Nat.testBit_and,a,b,Bool.true_and,cover,Nat.testBit_or,Bool.or_eq_true] at e
  rcases e with (e|e)|e
  · exact listed _ _ e
  · exact (noL _ _ e p).elim
  · exact (noR _ (by omega) _ e q).elim
theorem massBound (l : List ℕ) : ∑ j ∈ l.toFinset, row 80 j ≤ mass (pack 80) l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have eq : (pack 80 >>> (400*a)) % base = row 80 a := by
      rw [Nat.shiftRight_eq_div_pow,pow_mul]
      exact mainV 80 le_rfl a
    rw [List.toFinset_cons,mass,eq]
    by_cases h : a ∈ l.toFinset
    · rw [insert_eq_of_mem h]; omega
    · rw [sum_insert h]; omega
end Mb
open Mb
theorem sumAuxMb (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (l : List ℕ)
    (h : ∀ j ∈ s, P j → j ∈ l) :
    (∑ j ∈ s, if P j then row 80 j else 0) ≤ mass (pack 80) l := by
  rw [← sum_filter]
  refine (sum_le_sum_of_subset ?_).trans (massBound l)
  intro j hj
  obtain ⟨r,p⟩ := mem_filter.mp hj
  exact List.mem_toFinset.mpr (h j r p)

theorem Conjectures.Cuts.Refute998703c70a4809582b44f9a9 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let m := 4*k
        let L := m*(m-1)/2
        ∀ f : ℕ → ℕ → ℕ,
          (∀ j : ℕ, f 0 j = if j = 0 then 1 else 0) →
          (∀ i < m, ∀ j : ℕ, f (i+1) j =
            ∑ d ∈ Finset.range (min i j+1), f i (j-d)) →
          Nat.factorial m ≤ k^2*(∑ j ∈ Finset.range (L+1),
            if Nat.Prime (5+2*j) ∧ Nat.Prime (n-(5+2*j)) then f m j else 0)) := by
  intro h
  have hh := h 20 le_rfl 1524724 (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)
    ⟨762362,rfl⟩ row (fun j => by rw [row]) (fun i _ j => by rw [row])
  rw [show 4*20 = (80:ℕ) by rfl, show 80*(80-1)/2+1 = (3161:ℕ) by rfl, show 20^2 = (400:ℕ) by rfl] at hh
  apply Nat.not_le_of_lt low
  have u := sumAuxMb (range 3161) (fun j => Nat.Prime (5+2*j) ∧ Nat.Prime (1524724-(5+2*j))) hits
    (fun j hj p => inclusion j (mem_range.mp hj) p.1 p.2)
  exact hh.trans (Nat.mul_le_mul_left 400 u)
