import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






import Mathlib.Tactic.Ring
namespace Shear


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



def mask : List ℕ → ℕ
  | [] => 1
  | j::js => mask js ||| ((compRow 138653 (j % 373 + 2) >>> 133321) |||
    shiftCompRow 5332 133321 (j % 373 + 2))

theorem sound {d : ℕ} (hd : 0 < d) (hb : d ≤ 5332) (hx : Nat.Prime (133321+d))
    (hy : Nat.Prime (133321-d)) : ∀ js, (mask js).testBit d = false
  | [] => by
    simp [mask, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow hd.ne')]
  | j::js => by
    rw [mask, Nat.testBit_or, sound hd hb hx hy js, Bool.false_or, Nat.testBit_or,
      Nat.testBit_shiftRight]
    apply Bool.eq_false_iff.mpr
    intro hh
    rw [Bool.or_eq_true] at hh
    rcases hh with h|h
    · exact not_prime_of_testBit_compRow (by omega) h hx
    · exact not_prime_sub_of_testBit_shiftCompRow (d := j % 373+2) (by omega) (by omega) h hy

def divs : List ℕ := [0, 1, 3, 5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45, 51, 57, 59, 65, 69, 71, 77, 81, 87, 95, 99, 101, 105, 107, 111, 125, 129, 135, 137, 147, 149, 155, 161, 165, 171, 177, 179, 189, 191, 195, 197, 209, 221, 225, 227, 231, 237, 239, 249, 255, 261, 267, 269, 275, 279, 281, 291, 305, 309, 311, 315, 329, 335, 345, 347, 351, 357, 365, 371]

def bits : List ℕ → ℕ
  | [] => 0
  | x::xs => (1 <<< x) ||| bits xs

theorem bitsSound (d : ℕ) : ∀ l : List ℕ, (bits l).testBit d = true → d ∈ l
  | [], h => by simp [bits] at h
  | x::xs, h => by
    simp only [bits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases he : d = x
      · exact List.mem_cons.mpr (.inl he)
      have hh := h.2
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (show d-x ≠ 0 by omega))] at hh
    · exact List.mem_cons.mpr (.inr (bitsSound d xs h))

def ds : List ℕ := [642, 660, 732, 1038, 1080, 1122, 1272, 1362, 1872, 1890, 1950, 2028, 2070, 2250, 2280, 2340, 2478, 2538, 2592, 2790, 2952, 3150, 3252, 3300, 3528, 3558, 3678, 3768, 3822, 3918, 4032, 4092, 4272, 4338, 4662, 4758, 4860, 5082, 5148]

theorem cover : ((mask divs ||| bits ds) &&& ((1 <<< 5333 : ℕ)-1)) =
    ((1 <<< 5333 : ℕ)-1 : ℕ) := by rfl

theorem inner (d : ℕ) (hd : 0 < d) (hb : d ≤ 5332)
    (hx : Nat.Prime (133321+d)) (hy : Nat.Prime (133321-d)) : d ∈ ds := by
  have h := congrArg (fun w : ℕ => w.testBit d) cover
  apply bitsSound
  rw [show (1 <<< 5333 : ℕ) = 2^5333 by rw [Nat.shiftLeft_eq, one_mul]] at h
  simp [Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    show d < 5333 by omega, sound hd hb hx hy divs] at h
  exact h

def bad (n f : ℕ) : Bool := (2 ≤ f) && (f < n) && (n % f == 0)

theorem clean {n f : ℕ} (hp : Nat.Prime n) (h : bad n f = true) : False := by
  simp [bad] at h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h.2) h.1.1 h.1.2 hp

def check (a : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | d::ds', f::fs => ((133316 < a*d) || bad (133321+a*d) f || bad (133321-a*d) f) &&
      check a ds' fs
  | _, _ => false

theorem reject {a d : ℕ} (hb : a*d ≤ 133316)
    (hr : Nat.Prime (133321+a*d)) (hs : Nat.Prime (133321-a*d)) :
    ∀ l fs, d ∈ l → check a l fs = true → False
  | [], _, h, _ => by simp at h
  | _::_, [], _, h => by simp [check] at h
  | e::l, f::fs, h, hc => by
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases List.mem_cons.mp h with he | hm
    · subst e
      rcases hc.1 with (hh|hh)|hh
      · omega
      · exact clean hr hh
      · exact clean hs hh
    · exact reject hb hr hs l fs hm hc.2

theorem row4 : check (6*4+1) ds [7, 7, 31, 7, 7, 7, 11, 19, 281, 53, 163, 59, 7, 293, 7, 7, 149, 107, 7, 11, 7, 31, 11, 19, 19, 7, 47, 7, 17, 7, 17, 67, 7, 7, 31, 29, 7, 83, 17] = true := by rfl
theorem row6 : check (6*6+1) ds [5, 233, 5, 83, 17, 5, 5, 5, 5, 23, 7, 23, 13, 7, 11, 11, 223, 7, 5, 7, 5, 31, 5, 163, 11, 257, 67, 0, 5, 31, 5, 5, 5, 0, 5, 0, 487, 5, 0] = true := by rfl
theorem row7 : check (6*7+1) ds [13, 101, 223, 5, 67, 31, 5, 311, 29, 13, 79, 5, 223, 19, 13, 53, 5, 5, 13, 241, 317, 0, 0, 157, 5, 5, 5, 5, 197, 5, 17, 0, 61, 5, 0, 5, 47, 0, 5] = true := by rfl
theorem row8 : check (6*8+1) ds [41, 19, 89, 67, 11, 157, 97, 37, 11, 11, 17, 19, 11, 29, 317, 43, 269, 127, 59, 0, 233, 0, 13, 23, 0, 359, 0, 109, 523, 11, 13, 17, 277, 29, 43, 0, 29, 433, 0] = true := by rfl
theorem row10 : check (6*10+1) ds [137, 23, 17, 17, 29, 89, 23, 11, 7, 11, 29, 41, 43, 7, 211, 59, 13, 467, 23, 13, 79, 271, 0, 7, 167, 23, 7, 47, 0, 67, 0, 0, 13, 0, 11, 0, 11, 29, 7] = true := by rfl
theorem row11 : check (6*11+1) ds [5, 7, 5, 7, 7, 5, 5, 5, 5, 191, 23, 241, 0, 71, 523, 7, 467, 0, 5, 41, 5, 0, 5, 0, 41, 7, 401, 7, 5, 19, 5, 5, 5, 307, 5, 41, 7, 5, 31] = true := by rfl
theorem row12 : check (6*12+1) ds [7, 7, 5, 5, 7, 137, 7, 17, 17, 71, 11, 5, 7, 337, 7, 31, 5, 5, 0, 17, 7, 0, 389, 17, 5, 5, 5, 5, 43, 5, 53, 0, 337, 5, 0, 5, 479, 0, 5] = true := by rfl
theorem row13 : check (6*13+1) ds [17, 191, 7, 163, 23, 173, 229, 7, 179, 137, 7, 73, 37, 277, 31, 0, 0, 7, 151, 7, 19, 0, 7, 349, 0, 11, 0, 31, 11, 0, 29, 7, 67, 0, 17, 0, 0, 0, 307] = true := by rfl
theorem row14 : check (6*14+1) ds [11, 31, 97, 11, 13, 71, 11, 223, 0, 73, 37, 11, 0, 13, 373, 0, 0, 0, 0, 0, 11, 11, 29, 227, 0, 0, 11, 0, 0, 113, 0, 0, 11, 11, 227, 181, 19, 449, 0] = true := by rfl
theorem row15 : check (6*15+1) ds [17, 61, 19, 379, 31, 47, 11, 83, 59, 19, 0, 29, 17, 47, 0, 0, 17, 67, 11, 11, 0, 461, 11, 199, 53, 0, 0, 29, 0, 449, 0, 0, 0, 337, 71, 157, 0, 19, 109] = true := by rfl
theorem row16 : check (6*16+1) ds [5, 37, 5, 5, 13, 5, 5, 5, 5, 29, 67, 0, 229, 11, 113, 571, 73, 131, 5, 0, 5, 619, 5, 0, 43, 37, 13, 11, 5, 0, 5, 5, 5, 227, 5, 11, 17, 5, 0] = true := by rfl
theorem row17 : check (6*17+1) ds [5, 47, 37, 5, 71, 5, 31, 419, 7, 431, 0, 5, 47, 7, 23, 11, 5, 5, 0, 0, 37, 229, 0, 7, 5, 5, 5, 5, 73, 5, 71, 0, 179, 5, 0, 5, 41, 277, 5] = true := by rfl
theorem row18 : check (6*18+1) ds [263, 7, 13, 7, 7, 7, 0, 43, 0, 0, 157, 0, 0, 0, 0, 7, 97, 19, 7, 61, 83, 13, 0, 0, 0, 7, 19, 7, 79, 331, 191, 67, 7, 229, 0, 0, 7, 17, 37] = true := by rfl

theorem classify (i d : ℕ) (hi : 1 ≤ i) (hu : i ≤ 18) (hd : 0 < d)
    (hx : Nat.Prime (133321+d)) (hy : Nat.Prime (133321-d))
    (hb : (6*i+1)*d ≤ 133316)
    (hr : Nat.Prime (133321+(6*i+1)*d)) (hs : Nat.Prime (133321-(6*i+1)*d)) :
    i ∈ ({1,2,3,5,9} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra hn
  have ha : 25 ≤ 6*i+1 := by omega
  have hm := Nat.mul_le_mul_right d ha
  have hmem := inner d hd (by omega) hx hy
  have hh : i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject hb hr hs ds _ hmem row4
  · exact reject hb hr hs ds _ hmem row6
  · exact reject hb hr hs ds _ hmem row7
  · exact reject hb hr hs ds _ hmem row8
  · exact reject hb hr hs ds _ hmem row10
  · exact reject hb hr hs ds _ hmem row11
  · exact reject hb hr hs ds _ hmem row12
  · exact reject hb hr hs ds _ hmem row13
  · exact reject hb hr hs ds _ hmem row14
  · exact reject hb hr hs ds _ hmem row15
  · exact reject hb hr hs ds _ hmem row16
  · exact reject hb hr hs ds _ hmem row17
  · exact reject hb hr hs ds _ hmem row18

end Shear

theorem Conjectures.Cuts.Refute8042c80d3f4cf67220f97a47 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let good := fun i : ℕ => ∃ x y : ℕ, y < x ∧
        let r := x*(3*i+1) - y*(3*i)
        x ∈ P ∧ y ∈ P ∧ r ∈ P ∧ n-r ∈ P ∧
          r + (n-r) = n ∧ (3*i+1)*y = (n-r)+3*i*x
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 k ∧ k ≤ 3*S.card ∧ ∀ i ∈ S, good i) := by

  intro H
  obtain ⟨S, sub, size, good⟩ := H 266642 (by omega) ⟨133321, by omega⟩
  have lg : Nat.log 2 266642 = 18 := by rfl
  rw [lg] at size sub
  have incl : S ⊆ ({1,2,3,5,9} : Finset ℕ) := by
    intro i hi
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (sub hi)
    obtain ⟨x,y,hxy,hx,hy,hr,hs,he,hf⟩ := good i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy hr hs
    let r := x*(3*i+1)-y*(3*i)
    change r + (266642-r) = 266642 at he
    change (3*i+1)*y = (266642-r)+3*i*x at hf
    have er : r + 3*i*y = 3*i*x + x := by
      have h := hr.2.1
      dsimp [r]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm x, Nat.mul_comm y] at h ⊢
      omega
    rw [Nat.add_mul, Nat.one_mul] at hf
    have sum : x+y = 266642 := by omega
    let d := x-133321
    have ex : x = 133321+d := by dsimp [d]; omega
    have ey : y = 133321-d := by omega
    have ed : x = y+2*d := by omega
    have eq : r = 133321+(6*i+1)*d := by
      rw [ed, Nat.mul_add] at er
      have e : (6*i+1)*d = 3*i*(2*d)+d := by ring
      rw [e]
      omega
    have es : 266642-r = 133321-(6*i+1)*d := by omega
    have small : 5 ≤ 266642-r := hs.2.1
    exact Shear.classify i d hl hu (by omega) (ex ▸ hx.2.2) (ey ▸ hy.2.2)
      (by omega) (eq ▸ (show Nat.Prime r from hr.2.2))
      (es ▸ (show Nat.Prime (266642-r) from hs.2.2))
  have bound := Finset.card_le_card incl
  have count : ({1,2,3,5,9} : Finset ℕ).card = 5 := by decide
  omega
