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

def low (n : ℕ) := (1 <<< n : ℕ) - 1

theorem bitLow (n i : ℕ) : (low n).testBit i = decide (i < n) := by
  simp [low, Nat.shiftLeft_eq]

def row (s m d : ℕ) :=
  let a := repMask (s*d) (Nat.log 2 (1100000 / (s*d)) + 1)
  (a <<< (s*(2*d))) ||| ((a <<< (s*(m % d))) &&& low (min 1100000 (s*(m-d))))

theorem safeRow {s m t d : ℕ} (hs : 0 < s) (hd : 2 ≤ d)
    (p : Nat.Prime t) (q : Nat.Prime (m-t)) :
    (row s m d).testBit (s*t) = false := by
  have hh : 0 < s*d := Nat.mul_pos hs (by omega)
  by_contra h
  simp only [Bool.not_eq_false, row, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftLeft, bitLow, testBit_repMask _ hh, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hl,⟨k,hk⟩,_⟩ | ⟨⟨hl,⟨k,hk⟩,_⟩,hu⟩
  · have e : t = 2*d + d*k := by
      apply Nat.eq_of_mul_eq_mul_left hs
      rw [Nat.mul_add, ← Nat.mul_assoc s d k]
      omega
    exact Nat.not_prime_of_dvd_of_lt (show d ∣ t from ⟨2+k, by rw [Nat.mul_add]; omega⟩) hd (by omega) p
  · have e : t = m % d + d*k := by
      apply Nat.eq_of_mul_eq_mul_left hs
      rw [Nat.mul_add, ← Nat.mul_assoc s d k]
      omega
    have ht := Nat.lt_of_mul_lt_mul_left (show s*t < s*(m-d) by omega)
    have hm := Nat.div_add_mod m d
    exact Nat.not_prime_of_dvd_of_lt (show d ∣ m-t from ⟨m/d-k, by rw [Nat.mul_sub]; omega⟩) hd (by omega) q

def rows (s m : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => row s m (max 2 d) ||| rows s m ds

def divs (s m : ℕ) := rows s m [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] ||| rows s m [31, 37, 41, 43, 47, 53, 59, 61, 67, 71] ||| rows s m [73, 79, 83, 89, 97, 101, 103, 107, 109, 113] ||| rows s m [127, 131, 137, 139, 149, 151, 157, 163, 167, 173] ||| rows s m [179, 181, 191, 193, 197, 199, 211, 223, 227, 229] ||| rows s m [233, 239, 241, 251, 257, 263, 269, 271, 277, 281] ||| rows s m [283, 293, 307, 311, 313, 317, 331, 337, 347, 349] ||| rows s m [353, 359, 367, 373, 379, 383, 389, 397, 401, 409] ||| rows s m [419, 421, 431, 433, 439, 443, 449, 457, 461, 463] ||| rows s m [467, 479, 487, 491, 499, 503, 509, 521, 523, 541] ||| rows s m [547, 557, 563, 569, 571, 577, 587, 593, 599, 601] ||| rows s m [607, 613, 617, 619, 631, 641, 643, 647, 653, 659] ||| rows s m [661, 673, 677, 683, 691, 701, 709, 719, 727]

def mask (s m : ℕ) :=
  (repMask s (if s = 1 then 20 else 15) &&& low (s*(min (m-4) (1100000 / s)))) ^^^
  ((repMask s (if s = 1 then 20 else 15) &&& low (s*(min (m-4) (1100000 / s)))) &&&
   (divs s m ||| low (s*5)))

def scan (a b c d : ℕ) : ℕ → ℕ → ℕ
  | 0, i => (a >>> (685*i)) &&& (b >>> (684*i)) &&& c &&& (d >>> (1369*i))
  | k+1, i => scan a b c d k i ||| scan a b c d k (i + 2^k)

def A := mask 1 527846
def B := mask 1 527864
def C := mask 37 527852
def D := mask 37 527858

theorem first : scan A B C D 10 1 = 0 := by rfl
theorem second : scan B A D C 10 1 = 0 := by rfl
theorem good {s m t : ℕ} (hs : s = 1 ∨ s = 37) (ht : t < 527846)
    (hu : s*t < 1099900) (lt : 5 ≤ t) (lm : 5 ≤ m-t)
    (p : Nat.Prime t) (q : Nat.Prime (m-t)) :
    (mask s m).testBit (s*t) = true := by
  have pos : 0 < s := by omega
  have hr (ds : List ℕ) : (rows s m ds).testBit (s*t) = false := by
    induction ds with
    | nil => simp [rows]
    | cons d ds ih =>
      rw [rows,Nat.testBit_or,ih,safeRow pos (le_max_left 2 d) p q]; rfl
  have hd : (divs s m).testBit (s*t) = false := by
    simp only [divs,Nat.testBit_or,hr,Bool.or_false]
  have l : s*t < s * min (m-4) (1100000 / s) := by
    rcases hs with rfl | rfl <;> omega
  have u : s*t < s * 2^(if s = 1 then 20 else 15) := by
    rcases hs with rfl | rfl <;> simp <;> omega
  have v : ¬ s*t < s*5 := Nat.not_lt.mpr (Nat.mul_le_mul_left _ lt)
  simp [mask,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,hd,bitLow,l,v,
    testBit_repMask s pos]
  simpa using u

theorem found {a b c d j t : ℕ}
    (ha : a.testBit (685*j+t) = true) (hb : b.testBit (684*j+t) = true)
    (hc : c.testBit t = true) (hd : d.testBit (1369*j+t) = true)
    (k i : ℕ) (lo : i ≤ j) (hi : j < i + 2^k) :
    (scan a b c d k i).testBit t = true := by
  induction k generalizing i with
  | zero =>
    have : i = j := by omega
    subst i
    simp [scan,Nat.testBit_and,ha,hb,hc,hd]
  | succ k ih =>
    rw [scan,Nat.testBit_or,Bool.or_eq_true]
    rw [pow_succ] at hi
    by_cases h : j < i + 2^k
    · exact Or.inl (ih i lo h)
    · exact Or.inr (ih _ (by omega) (by omega))

end FastBitmaskSieve
open FastBitmaskSieve


theorem Conjectures.Cuts.Refute11b7e772a4bf0d6ac6ca41ec : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      ∀ a b : ℕ, 0 < b → b < a → a ≤ k → Odd a → 6 ∣ b → Nat.Coprime a b →
        let r := a^2-b^2
        let h := 2*a*b
        let M := a^2+b^2
        ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, ∃ w ∈ P,
          x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
          n-x ∈ P ∧ n+6-y ∈ P ∧ n+12-z ∈ P ∧ n+18-w ∈ P ∧
          r*x = M*z + h*y ∧ h*x+r*y=M*w) := by
  intro H
  have hlog : 19 ≤ Nat.log 2 527846 := (Nat.le_log_iff_pow_le (show 1 < 2 by omega) (show 527846 ≠ 0 by omega)).2 (by change 524288 ≤ 527846; omega)
  obtain ⟨x,hx,y,hy,z,hz,w,hw,_,_,hne,_,_,_,ha,hb,hc,hd,e,f⟩ :=
    H 527846 (by omega) ⟨263923,rfl⟩ 19 18 (by omega) (by omega) hlog ⟨9,rfl⟩ (by decide) (by decide)
  change 37*x = 685*z + 684*y at e
  change 684*x+37*y = 685*w at f
  simp only [Finset.mem_filter, Finset.mem_range] at hx hy hz hw ha hb hc hd
  have ax : A.testBit x = true := by
    simpa only [A,B,one_mul] using good (s:=1) (m:=527846) (.inl rfl) hx.1 (by omega) hx.2.1 ha.2.1 hx.2.2 ha.2.2
  have bw : B.testBit w = true := by
    simpa only [A,B,one_mul] using good (s:=1) (m:=527864) (.inl rfl) hw.1 (by omega) hw.2.1 hd.2.1 hw.2.2 hd.2.2
  have cy : C.testBit (37*y) = true :=
    good (m:=527852) (.inr rfl) hy.1 (by omega) hy.2.1 hb.2.1 hy.2.2 hb.2.2
  have dz : D.testBit (37*z) = true :=
    good (m:=527858) (.inr rfl) hz.1 (by omega) hz.2.1 hc.2.1 hz.2.2 hc.2.2
  rcases lt_or_gt_of_ne hne with h | h
  · have res := found (a:=B) (b:=A) (d:=C) (j:=w-x)
      (by rwa [show 685*(w-x)+37*z = w by omega])
      (by rwa [show 684*(w-x)+37*z = x by omega]) dz
      (by rwa [show 1369*(w-x)+37*z = 37*y by omega]) 10 1 (by omega) (by omega)
    simp [second] at res
  · have res := found (a:=A) (b:=B) (d:=D) (j:=x-w)
      (by rwa [show 685*(x-w)+37*y = x by omega])
      (by rwa [show 684*(x-w)+37*y = w by omega]) cy
      (by rwa [show 1369*(x-w)+37*y = 37*z by omega]) 10 1 (by omega) (by omega)
    simp [first] at res
