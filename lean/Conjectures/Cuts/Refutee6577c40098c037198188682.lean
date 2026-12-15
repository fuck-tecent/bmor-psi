import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Card
namespace Iso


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


def small := compMask 2049 45
def row (rev : Bool) (d : ℕ) :=
  if small &&& (1 <<< d) = 0 then
    repMask d (22 - Nat.log 2 d) <<< (if rev then 4118732 % d else 2*d)
  else 0

def tree (rev : Bool) (a : ℕ) : ℕ → ℕ
  | 0 => row rev a
  | k+1 => tree rev a k ||| tree rev (a+2^k) k

def low (k : ℕ) := (1 <<< k) - 1
def primes (rev : Bool) :=
  let m := low 2060000 ^^^ low 5
  m ^^^ (tree rev 2 11 &&& m)

def near (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => near m j ||| ((m <<< (2*(j+1))) ||| (m >>> (2*(j+1))))

def good (u v : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => (1 <<< 3889) ||| (1 <<< 7069)
  | (d,e)::l => good u v l ||| ((near u d &&& near v e) &&&
      (low 2060000 ^^^ low (42*(2*d)*(2*e)+1)))

def bounds : List (ℕ × ℕ) := [(15, 16), (6, 7), (28, 28), (1, 20), (3, 3), (8, 13), (1, 7), (12, 1), (7, 9), (1, 3), (3, 13), (22, 21), (10, 3), (3, 2), (1, 1)]
theorem cert :
    let both := primes false &&& primes true &&& low 2059367
    both &&& good (primes false) (primes true) bounds = both := by rfl

theorem bitLow (k i : ℕ) : (low k).testBit i = true ↔ i < k := by
  simp [low, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

theorem bitTree (r : Bool) (a k i : ℕ) :
    (tree r a k).testBit i = true ↔ ∃ d, a ≤ d ∧ d < a+2^k ∧ (row r d).testBit i = true := by
  induction k generalizing a with
  | zero =>
    simp only [tree, pow_zero]
    exact ⟨fun h => ⟨a, le_rfl, by omega, h⟩, fun ⟨d,ha,hb,h⟩ => by
      obtain rfl : a = d := by omega
      exact h⟩
  | succ k ih =>
    rw [tree, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨d,h1,h2,h⟩|⟨d,h1,h2,h⟩) <;> exact ⟨d,by omega,by omega,h⟩
    · rintro ⟨d,h1,h2,h⟩
      by_cases h3 : d < a+2^k
      · exact Or.inl ⟨d,h1,h3,h⟩
      · exact Or.inr ⟨d,by omega,by omega,h⟩

def val (r : Bool) (i : ℕ) := if r then 4118732-i else i

theorem big (d : ℕ) (hd : 2 ≤ d) : 2060000 < d * 2^(22-Nat.log 2 d) := by
  have h := Nat.pow_log_le_self 2 (show d ≠ 0 by omega)
  calc
    _ < 2^22 := by decide
    _ ≤ 2^(Nat.log 2 d + (22-Nat.log 2 d)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ h

theorem bitRow (r : Bool) (d i : ℕ) (hd : 2 ≤ d) (hd' : d < 2050)
    (hi : i < 2060000) (hs : small &&& (1 <<< d) = 0) :
    (row r d).testBit i = true ↔ d ∣ val r i ∧ d < val r i := by
  simp only [row, ite_eq_left hs, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, testBit_repMask d (by omega)]
  have hb := big d hd
  cases r
  · simp only [val, Bool.false_eq_true, ite_false]
    have hm : d ∣ 2*d := dvd_mul_left _ _
    constructor
    · rintro ⟨h,h1,_⟩
      exact ⟨(Nat.dvd_sub_iff_left h hm).mp h1,by omega⟩
    · rintro ⟨h,h1⟩
      have h2 : 2*d ≤ i := by
        have := Nat.le_of_dvd (show 0 < i-d by omega) ((Nat.dvd_sub_iff_left (by omega) (dvd_refl d)).mpr h)
        omega
      exact ⟨h2,(Nat.dvd_sub_iff_left h2 hm).mpr h,by omega⟩
  · simp only [val, ite_true]
    rw [← Nat.modEq_iff_dvd' (show i ≤ 4118732 by omega)]
    constructor
    · rintro ⟨h,h1,_⟩
      have h2 := (Nat.modEq_iff_dvd' h).mpr h1
      unfold Nat.ModEq at *
      rw [Nat.mod_mod] at h2
      exact ⟨h2.symm,by omega⟩
    · rintro ⟨h,_⟩
      change i % d = 4118732 % d at h
      rw [← h]
      exact ⟨Nat.mod_le _ _,Nat.dvd_sub_mod _,by omega⟩

theorem bitPrime (r : Bool) (i : ℕ) :
    (primes r).testBit i = true ↔ 5 ≤ i ∧ i < 2060000 ∧ Nat.Prime (val r i) := by
  have hm : (low 2060000 ^^^ low 5).testBit i = true ↔ 5 ≤ i ∧ i < 2060000 := by
    simp only [Nat.testBit_xor, low, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    by_cases h1 : i < 2060000 <;> by_cases h2 : i < 5 <;> simp [h1,h2] <;> omega
  unfold primes
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and]
  by_cases h : 5 ≤ i ∧ i < 2060000
  · rw [hm.mpr h]
    simp only [Bool.and_true, Bool.true_xor, Bool.not_eq_true', h.1, h.2, true_and]
    have hv : 5 ≤ val r i ∧ val r i ≤ 4118732 := by cases r <;> simp [val] <;> omega
    constructor
    · intro hz
      by_contra hn
      let d := (val r i).minFac
      have hp : Nat.Prime d := Nat.minFac_prime (by omega)
      have hd := hp.two_le
      have hsq : d*d ≤ val r i := by simpa [pow_two,d] using Nat.minFac_sq_le_self (by omega) hn
      have hlt : d < 2050 := by
        by_contra! hh
        have := Nat.mul_le_mul hh hh
        omega
      have hs : small &&& (1 <<< d) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hj : d = j
        · subst j
          have hh : small.testBit d = false := by
            apply Bool.eq_false_iff.mpr
            exact fun he => not_prime_of_testBit_compMask 45 he hp
          simp [hh]
        · simp [hj]
      have hlt' : d < val r i := by
        have := Nat.mul_le_mul_right d hd
        omega
      have ht := (bitTree r 2 11 i).mpr ⟨d,hd,by omega,
        (bitRow r d i hd hlt h.2 hs).mpr ⟨Nat.minFac_dvd _,hlt'⟩⟩
      simp [ht] at hz
    · intro hp
      apply Bool.eq_false_iff.mpr
      unfold Ne
      rw [bitTree]
      rintro ⟨d,hd,hu,hb⟩
      by_cases hs : small &&& (1 <<< d) = 0
      · obtain ⟨h1,h2⟩ := (bitRow r d i hd (by omega) h.2 hs).mp hb
        exact Nat.not_prime_of_dvd_of_lt h1 hd h2 hp
      · simp [row,hs] at hb
  · have hn := mt hm.mp h
    rw [Bool.eq_false_iff.mpr hn]
    simp
    omega

def P := (Finset.range 4118732).filter (fun p => 5 ≤ p ∧ Nat.Prime p)

theorem close (r : Bool) (i j : ℕ) (hi : i ≤ 2059366)
    (h : (near (primes r) j).testBit i = true) :
    ∃ a ∈ P, a ≠ val r i ∧ Nat.dist a (val r i) ≤ 2*j := by
  have aux : ∀ t, (primes r).testBit t = true → t ≠ i → Nat.dist t i ≤ 2*j →
      ∃ a ∈ P, a ≠ val r i ∧ Nat.dist a (val r i) ≤ 2*j := by
    intro t ht hne hd
    obtain ⟨hl,hu,hp⟩ := (bitPrime r t).mp ht
    refine ⟨val r t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_,hp⟩,?_,?_⟩ <;>
      cases r <;> simp [val,Nat.dist] at * <;> omega
  suffices ∃ t, (primes r).testBit t = true ∧ t ≠ i ∧ Nat.dist t i ≤ 2*j by
    obtain ⟨t,ht,hne,hd⟩ := this
    exact aux t ht hne hd
  clear aux
  induction j with
  | zero => simp [near] at h
  | succ j ih =>
    simp only [near,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|(⟨hl,h⟩|h)
    · obtain ⟨t,ht,hne,hd⟩ := ih h
      exact ⟨t,ht,hne,by omega⟩
    · exact ⟨_,h,by omega,by unfold Nat.dist; omega⟩
    · exact ⟨_,h,by omega,by unfold Nat.dist; omega⟩

theorem exclude (i : ℕ) (hi : i ≤ 2059366)
    (hc : ∀ a ∈ P, ∀ b ∈ P, a ≠ i → b ≠ 4118732-i →
      i ≤ 42*Nat.dist a i*Nat.dist b (4118732-i))
    (l : List (ℕ × ℕ)) (h : (good (primes false) (primes true) l).testBit i = true) :
    i = 3889 ∨ i = 7069 := by
  induction l with
  | nil =>
    simp only [good,Nat.shiftLeft_eq,one_mul,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at h
    omega
  | cons de l ih =>
    obtain ⟨d,e⟩ := de
    simp only [good,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
    rcases h with h|⟨⟨hu,hv⟩,ht⟩
    · exact ih h
    rw [Nat.testBit_xor,(bitLow _ _).mpr (show i < 2060000 by omega)] at ht
    have hgt : 42*(2*d)*(2*e) < i := by
      by_contra! hle
      rw [(bitLow _ _).mpr (by omega)] at ht
      contradiction
    obtain ⟨a,ha,ha',hda⟩ := close false i d hi hu
    obtain ⟨b,hb,hb',hdb⟩ := close true i e hi hv
    exact False.elim (Nat.not_le.mpr hgt ((hc a ha b hb ha' hb').trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 42 hda) hdb)))
theorem half (i : ℕ) (hi : i ≤ 2059366) (hp : i ∈ P) (hq : 4118732-i ∈ P)
    (hc : ∀ a ∈ P, ∀ b ∈ P, a ≠ i → b ≠ 4118732-i →
      i ≤ 42*Nat.dist a i*Nat.dist b (4118732-i)) :
    i = 3889 ∨ i = 7069 := by
  obtain ⟨_,hl,hpr⟩ := Finset.mem_filter.mp hp
  have hu : i < 2060000 := by omega
  have hf := (bitPrime false i).mpr ⟨hl,hu,hpr⟩
  have ht := (bitPrime true i).mpr ⟨hl,hu,(Finset.mem_filter.mp hq).2.2⟩
  have hh := congrArg (fun m : ℕ => m.testBit i) cert
  change (_ &&& good _ _ _).testBit i = _ at hh
  simp only [Nat.testBit_and,hf,ht,(bitLow 2059367 i).mpr (by omega),Bool.true_and] at hh
  exact exclude i hi hc bounds hh

end Iso
open Iso


theorem Conjectures.Cuts.Refutee6577c40098c037198188682 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let D := P.filter (fun p => n-p ∈ P)
      ∀ x ≤ n, k ≤ 4*(D.filter (fun p =>
        ∀ a ∈ P, ∀ b ∈ P, a ≠ p → b ≠ n-p →
          Nat.dist x p ≤ 2*k*Nat.dist a p*Nat.dist b (n-p))).card) := by
  intro H
  have hk : Nat.log 2 4118732 = 21 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  have h := H 4118732 (by omega) ⟨2059366, by omega⟩ 0 (by omega)
  rw [hk] at h
  let S : Finset ℕ := {3889,7069,4118732-3889,4118732-7069}
  have hs : S.card ≤ 4 := by
    unfold S
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (by simp)))))
  apply absurd (h.trans (Nat.mul_le_mul_left 4 (Finset.card_le_card (t := S) ?_))) (by omega)
  intro p hp
  obtain ⟨hd,hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,hq⟩ := Finset.mem_filter.mp hd
  have hu := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  simp only [Nat.dist_zero_left] at hc
  simp only [S,Finset.mem_insert,Finset.mem_singleton]
  by_cases hl : p ≤ 2059366
  · have := Iso.half p hl hp hq hc
    omega
  · have he : 4118732-(4118732-p) = p := by omega
    have hh := Iso.half (4118732-p) (by omega) hq (by rw [he]; exact hp) (by
      rw [he]
      intro a ha b hb ha' hb'
      have ht := hc b hb a ha hb' ha'
      rw [Nat.mul_right_comm] at ht
      exact le_trans (by omega : 4118732-p ≤ p) ht)
    omega
