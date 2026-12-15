import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

import Mathlib.Order.Interval.Finset.Nat
namespace MirrorCount
open Finset
-- Parallel counts and geometric masks adapted from Refute3622bd1dbe14754a5600fe22
-- and Dusart1999ExplicitNthPrimeBounds.CertRun and SieveCert.
def swarMask (W step : ℕ) : ℕ :=
  let period := 2 * step
  let unit := (1 <<< step) - 1
  (((1 <<< W) - 1) / ((1 <<< period) - 1)) * unit

def mkSwarMasksGo : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, W, step, acc =>
    if step >= W then acc.reverse
    else mkSwarMasksGo fuel W (2 * step) ((step, swarMask W step) :: acc)

def mkSwarMasks (W : ℕ) : List (ℕ × ℕ) :=
  mkSwarMasksGo W W 1 []

def popcountMasks (masks : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  masks.foldl (fun acc sm => (acc &&& sm.2) + ((acc >>> sm.1) &&& sm.2)) x

def mkPat (W p : ℕ) : ℕ :=
  let m := W / p + 1
  ((1 <<< (p * m)) - 1) / ((1 <<< p) - 1)


def mark (back : Bool) (d : ℕ) : ℕ :=
  mkPat 131072 d <<< (if back then 65546 % d else 2*d)

def sweep (back : Bool) : ℕ → ℕ → ℕ
  | 0, a => mark back a
  | r+1, a => sweep back r a ||| sweep back r (a + 2 ^ r)

def low (w : ℕ) : ℕ := (1 <<< w) - 1
def pc (x : ℕ) := popcountMasks (mkSwarMasks 131072) x
def hits := low 65546 &&& (low 65546 ^^^ (low 3 ||| sweep false 8 2))
def comp := sweep true 8 2

-- The sieve and population count follow Refute08d338ba33c2c12a4bee0fde.
theorem sizeP : pc hits = 6544 := by rfl

lemma geom_quot_succ (p m : ℕ) (hp : 0 < p) :
    (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
      ((2 ^ (p * m) - 1) / (2 ^ p - 1)) * 2 ^ p + 1 := by
  have hd : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne' 2
    omega
  have hstep : ∀ k : ℕ, 2 ^ (p * (k + 1)) - 1 = (2 ^ (p * k) - 1) * 2 ^ p + (2 ^ p - 1) := by
    intro k
    have ha : 1 ≤ 2 ^ (p * k) := Nat.one_le_pow _ _ (by decide)
    have hb : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    zify [ha, hb, show 1 ≤ 2 ^ (p * k) * 2 ^ p from Nat.mul_pos ha hb]
    ring
  have hdvd : (2 ^ p - 1) ∣ (2 ^ (p * m) - 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [hstep k]
      exact Nat.dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl
  obtain ⟨q, hq⟩ := hdvd
  rw [hstep m, hq]
  have h2 : (2 ^ p - 1) * q * 2 ^ p + (2 ^ p - 1) = (2 ^ p - 1) * (q * 2 ^ p + 1) := by ring
  rw [h2, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]

lemma geom_quot_testBit (p m i : ℕ) (hp : 0 < p) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = (decide (i < p * m) && decide (i % p = 0)) := by
  induction m generalizing i with
  | zero => simp
  | succ k ih =>
    rw [geom_quot_succ p k hp]
    set q := (2 ^ (p * k) - 1) / (2 ^ p - 1)
    by_cases hi : i < p
    · have hdiv_eq : (q * 2 ^ p + 1) / 2 ^ i = q * 2 ^ (p - i) + 1 / 2 ^ i := by
        have hp_eq : p = (p - i) + i := by omega
        have hmul : q * 2 ^ p = 2 ^ i * (q * 2 ^ (p - i)) := by
          rw [mul_left_comm, ← pow_add, add_comm i, ← hp_eq]
        rw [hmul, Nat.mul_add_div (pow_pos (by decide : 0 < 2) i)]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
      by_cases hi0 : i = 0
      · subst hi0
        have h2d : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne'
        have heven : (q * 2 ^ p) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d q)
        have hmod1 : (q * 2 ^ p + 1) % 2 = 1 := by omega
        simp [hp, hmod1]
      · have hpi : 1 ≤ p - i := by omega
        have h2d : 2 ∣ 2 ^ (p - i) := dvd_pow_self 2 (by omega)
        have h1d : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_pow hi0 (by decide))
        rw [h1d, add_zero]
        have heven : (q * 2 ^ (p - i)) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d q)
        have hmod : i % p = i := Nat.mod_eq_of_lt hi
        simp [heven, hmod, hi0]
    · have hge : p ≤ i := by omega
      have hdiv_eq : (q * 2 ^ p + 1) / 2 ^ i = q / 2 ^ (i - p) := by
        have hi_eq : i = p + (i - p) := by omega
        conv_lhs => rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul]
        have h1 : (q * 2 ^ p + 1) / 2 ^ p = q := by
          rw [mul_comm q (2 ^ p), Nat.mul_add_div (pow_pos (by decide : 0 < 2) p),
            Nat.div_eq_of_lt (Nat.one_lt_pow hp.ne' (by decide)), add_zero]
        rw [h1]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq, ← Nat.testBit_eq_decide_div_mod_eq, ih (i - p)]
      have hlt_iff : i - p < p * k ↔ i < p * (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hmod_iff : (i - p) % p = 0 ↔ i % p = 0 := by
        have : i = (i - p) + p := by omega
        conv_rhs => rw [this, Nat.add_mod_right]
      simp [hlt_iff, hmod_iff]

def bitSum (W x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range W, if x.testBit i then 1 else 0

def laneSum (W s x : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (W / s), (x / 2 ^ (j * s)) % 2 ^ s

lemma laneSum_one (W x : ℕ) : laneSum W 1 x = bitSum W x := by
  unfold laneSum bitSum
  simp only [Nat.div_one, mul_one, pow_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

lemma laneSum_self (W x : ℕ) (hW : 0 < W) (hx : x < 2 ^ W) : laneSum W W x = x := by
  unfold laneSum
  rw [Nat.div_self hW, Finset.range_one, Finset.sum_singleton]
  simp [Nat.mod_eq_of_lt hx]

lemma swarMask_testBit (W s i : ℕ) (hs : 0 < s) (hdvd : 2 * s ∣ W) :
    (swarMask W s).testBit i = (decide (i < W) && decide ((i / s) % 2 = 0)) := by
  unfold swarMask
  obtain ⟨m, hm⟩ := hdvd
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [hm]
  have hmul : ∀ (k i : ℕ),
      (((2 ^ (2 * s * k) - 1) / (2 ^ (2 * s) - 1)) * (2 ^ s - 1)).testBit i =
        (decide (i < 2 * s * k) && decide ((i / s) % 2 = 0)) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [geom_quot_succ (2 * s) k (by omega)]
      set qk := (2 ^ (2 * s * k) - 1) / (2 ^ (2 * s) - 1)
      have heq : (qk * 2 ^ (2 * s) + 1) * (2 ^ s - 1) = (qk * (2 ^ s - 1)) * 2 ^ (2 * s) + (2 ^ s - 1) := by
        ring
      rw [heq]
      have h2s_lt : 2 ^ s - 1 < 2 ^ (2 * s) := by
        have h1 : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 0 < 2 ^ s := pow_pos (by decide) s
        omega
      by_cases hi : i < 2 * s
      · have hdiv_eq : ((qk * (2 ^ s - 1)) * 2 ^ (2 * s) + (2 ^ s - 1)) / 2 ^ i =
            (qk * (2 ^ s - 1)) * 2 ^ (2 * s - i) + (2 ^ s - 1) / 2 ^ i := by
          have hmul2 : (qk * (2 ^ s - 1)) * 2 ^ (2 * s) = 2 ^ i * ((qk * (2 ^ s - 1)) * 2 ^ (2 * s - i)) := by
            rw [mul_left_comm, ← pow_add, show i + (2 * s - i) = 2 * s by omega]
          rw [hmul2, Nat.mul_add_div (pow_pos (by decide : 0 < 2) i)]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
        have h2d : 2 ∣ 2 ^ (2 * s - i) := dvd_pow_self 2 (by omega)
        have hmod : ((qk * (2 ^ s - 1)) * 2 ^ (2 * s - i) + (2 ^ s - 1) / 2 ^ i) % 2 =
            ((2 ^ s - 1) / 2 ^ i) % 2 := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d _), zero_add, Nat.mod_mod]
        rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
        have hlt_k : i < 2 * s * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hdiv_s : i < s ↔ (i / s) % 2 = 0 := by
          constructor
          · intro h; rw [Nat.div_eq_of_lt h]
          · intro h
            have hlt2 : i / s < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
            have h0 : i / s = 0 := by
              rcases Nat.eq_zero_or_pos (i / s) with h0 | hpos
              · exact h0
              · have h1 : i / s = 1 := by omega
                rw [h1] at h; norm_num at h
            exact (Nat.div_eq_zero_iff_lt hs).mp h0
        simp [hlt_k, hdiv_s]
      · have hdiv_eq : ((qk * (2 ^ s - 1)) * 2 ^ (2 * s) + (2 ^ s - 1)) / 2 ^ i =
            (qk * (2 ^ s - 1)) / 2 ^ (i - 2 * s) := by
          have hi_eq : i = 2 * s + (i - 2 * s) := by omega
          conv_lhs => rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul]
          have h1 : ((qk * (2 ^ s - 1)) * 2 ^ (2 * s) + (2 ^ s - 1)) / 2 ^ (2 * s) = qk * (2 ^ s - 1) := by
            rw [mul_comm (qk * (2 ^ s - 1)) (2 ^ (2 * s)),
              Nat.mul_add_div (pow_pos (by decide : 0 < 2) (2 * s)), Nat.div_eq_of_lt h2s_lt, add_zero]
          rw [h1]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq, ← Nat.testBit_eq_decide_div_mod_eq, ih (i - 2 * s)]
        have hlt_iff : i - 2 * s < 2 * s * k ↔ i < 2 * s * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hdiv_iff : ((i - 2 * s) / s) % 2 = 0 ↔ (i / s) % 2 = 0 := by
          have h1 : i = (i - 2 * s) + s * 2 := by omega
          conv_rhs => rw [h1, Nat.add_mul_div_left _ _ hs, Nat.add_mod_right]
        simp [hlt_iff, hdiv_iff]
  exact hmul m i

lemma lane_extract_eq (W s x j : ℕ) (hs : 0 < s) (hdvd : 2 * s ∣ W)
    (hj : j < W / (2 * s)) :
    ((x &&& swarMask W s) / 2 ^ (j * (2 * s))) % 2 ^ (2 * s) = (x / 2 ^ ((2 * j) * s)) % 2 ^ s ∧
    (((x >>> s) &&& swarMask W s) / 2 ^ (j * (2 * s))) % 2 ^ (2 * s) = (x / 2 ^ ((2 * j + 1) * s)) % 2 ^ s := by
  have hlt1 : ∀ k < 2 * s, j * (2 * s) + k < W := by
    intro k hk
    have hmul : (j + 1) * (2 * s) ≤ W := by
      have : j + 1 ≤ W / (2 * s) := hj
      exact (Nat.mul_le_mul_right (2 * s) this).trans (Nat.div_mul_le_self W (2 * s))
    rw [Nat.add_mul, one_mul] at hmul; omega
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      Nat.testBit_and, swarMask_testBit W s _ hs hdvd]
    by_cases hk : k < s
    · have hk2 : k < 2 * s := by omega
      have hdiv : (j * (2 * s) + k) / s = 2 * j := by
        have : j * (2 * s) + k = k + s * (2 * j) := by ring
        rw [this, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hk, zero_add]
      have hmul_eq : 2 * j * s + k = j * (2 * s) + k := by ring
      rw [hmul_eq]
      simp [hk, hk2, hlt1 k hk2, hdiv]
    · by_cases hk2 : k < 2 * s
      · have hdiv : (j * (2 * s) + k) / s = 2 * j + 1 := by
          have : j * (2 * s) + k = (k - s) + s * (2 * j + 1) := by
            have : s * (2 * j + 1) = j * (2 * s) + s := by ring
            omega
          rw [this, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt (by omega), zero_add]
        simp [hk, hk2, hlt1 k hk2, hdiv]
      · simp [hk, hk2]
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      Nat.testBit_and, Nat.testBit_shiftRight, swarMask_testBit W s _ hs hdvd]
    by_cases hk : k < s
    · have hk2 : k < 2 * s := by omega
      have hdiv : (j * (2 * s) + k) / s = 2 * j := by
        have : j * (2 * s) + k = k + s * (2 * j) := by ring
        rw [this, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hk, zero_add]
      have hmul_eq : s + (j * (2 * s) + k) = (2 * j + 1) * s + k := by ring
      simp [hk, hk2, hlt1 k hk2, hdiv, hmul_eq]
    · by_cases hk2 : k < 2 * s
      · have hdiv : (j * (2 * s) + k) / s = 2 * j + 1 := by
          have : j * (2 * s) + k = (k - s) + s * (2 * j + 1) := by
            have : s * (2 * j + 1) = j * (2 * s) + s := by ring
            omega
          rw [this, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt (by omega), zero_add]
        simp [hk, hk2, hlt1 k hk2, hdiv]
      · simp [hk, hk2]

lemma lane_add_no_carry (m B a b : ℕ) (hB : 0 < B)
    (ha : a < B ^ m) (hb : b < B ^ m)
    (hno : ∀ j < m, (a / B ^ j) % B + (b / B ^ j) % B < B) :
    a + b < B ^ m ∧ ∀ j < m, ((a + b) / B ^ j) % B = (a / B ^ j) % B + (b / B ^ j) % B := by
  induction m generalizing a b with
  | zero =>
    simp only [pow_zero] at ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0; simp
  | succ m ih =>
    have ha' : a / B < B ^ m := by rw [pow_succ'] at ha; exact Nat.div_lt_of_lt_mul ha
    have hb' : b / B < B ^ m := by rw [pow_succ'] at hb; exact Nat.div_lt_of_lt_mul hb
    have h0 := hno 0 (Nat.succ_pos m)
    simp only [pow_zero, Nat.div_one] at h0
    have hno' : ∀ j < m, ((a / B) / B ^ j) % B + ((b / B) / B ^ j) % B < B := by
      intro j hj
      have h := hno (j + 1) (Nat.succ_lt_succ hj)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      exact h
    obtain ⟨hsum_lt, hlanes⟩ := ih (a / B) (b / B) ha' hb' hno'
    have hdiv_add : (a + b) / B = a / B + b / B := by
      have hae := Nat.div_add_mod a B
      have hbe := Nat.div_add_mod b B
      have heq : a + b = B * (a / B + b / B) + (a % B + b % B) := by linarith
      rw [heq, Nat.mul_add_div hB, Nat.div_eq_of_lt h0, add_zero]
    have hmod_add : (a + b) % B = a % B + b % B := by
      have hae := Nat.div_add_mod a B
      have hbe := Nat.div_add_mod b B
      have heq : a + b = B * (a / B + b / B) + (a % B + b % B) := by linarith
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      have := Nat.div_add_mod (a + b) B
      rw [hdiv_add, hmod_add] at this
      have h1 : B * (a / B + b / B + 1) ≤ B * B ^ m := Nat.mul_le_mul_left B hsum_lt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · intro j hj
      cases j with
      | zero => simpa using hmod_add
      | succ j =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_add,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        exact hlanes j (Nat.lt_of_succ_lt_succ hj)

lemma swarMask_lt (W s : ℕ) (hs : 0 < s) : swarMask W s < 2 ^ W := by
  unfold swarMask
  simp only [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ s - 1 ≤ 2 ^ (2 * s) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
  have h2 : ((2 ^ W - 1) / (2 ^ (2 * s) - 1)) * (2 ^ s - 1) ≤
      ((2 ^ W - 1) / (2 ^ (2 * s) - 1)) * (2 ^ (2 * s) - 1) := Nat.mul_le_mul_left _ h1
  have h3 : ((2 ^ W - 1) / (2 ^ (2 * s) - 1)) * (2 ^ (2 * s) - 1) ≤ 2 ^ W - 1 :=
    Nat.div_mul_le_self _ _
  have hpos : 0 < 2 ^ W := pow_pos (by decide) W
  omega

lemma swar_step_spec (W s x : ℕ) (hs : 0 < s) (hdvd : 2 * s ∣ W)
    (_hx : x < 2 ^ W) (hbound : ∀ j < W / s, (x / 2 ^ (j * s)) % 2 ^ s ≤ s) :
    let y := (x &&& swarMask W s) + ((x >>> s) &&& swarMask W s)
    y < 2 ^ W ∧
    (∀ j < W / (2 * s), (y / 2 ^ (j * (2 * s))) % 2 ^ (2 * s) ≤ 2 * s) ∧
    laneSum W (2 * s) y = laneSum W s x := by
  set a := x &&& swarMask W s
  set b := (x >>> s) &&& swarMask W s
  obtain ⟨m, hm⟩ := hdvd
  have hmask_lt : swarMask W s < 2 ^ W := swarMask_lt W s hs
  have ha_lt : a < (2 ^ (2 * s)) ^ m := by
    rw [← pow_mul, ← hm]; exact lt_of_le_of_lt Nat.and_le_right hmask_lt
  have hb_lt : b < (2 ^ (2 * s)) ^ m := by
    rw [← pow_mul, ← hm]; exact lt_of_le_of_lt Nat.and_le_right hmask_lt
  have h2s_le : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
  have hno : ∀ j < m, (a / (2 ^ (2 * s)) ^ j) % 2 ^ (2 * s) + (b / (2 ^ (2 * s)) ^ j) % 2 ^ (2 * s) < 2 ^ (2 * s) := by
    intro j hj
    have hj' : j < W / (2 * s) := by rw [hm, Nat.mul_div_cancel_left m (by omega)]; exact hj
    have hpow : (2 ^ (2 * s)) ^ j = 2 ^ (j * (2 * s)) := by rw [← pow_mul, mul_comm]
    rw [hpow]
    obtain ⟨h1, h2⟩ := lane_extract_eq W s x j hs ⟨m, hm⟩ hj'
    rw [h1, h2]
    have hWs : W / s = 2 * m := by
      have : W = s * (2 * m) := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ hs]
    have hb1 := hbound (2 * j) (by omega)
    have hb2 := hbound (2 * j + 1) (by omega)
    omega
  obtain ⟨hsum_lt, hlanes⟩ := lane_add_no_carry m (2 ^ (2 * s)) a b (pow_pos (by decide) _) ha_lt hb_lt hno
  have hW_div : W / (2 * s) = m := by rw [hm, Nat.mul_div_cancel_left m (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_mul, ← hm] at hsum_lt; exact hsum_lt
  · intro j hj
    rw [hW_div] at hj
    have hpow : 2 ^ (j * (2 * s)) = (2 ^ (2 * s)) ^ j := by rw [← pow_mul, mul_comm]
    rw [hpow, hlanes j hj, ← hpow]
    obtain ⟨h1, h2⟩ := lane_extract_eq W s x j hs ⟨m, hm⟩ (by omega)
    rw [h1, h2]
    have hWs : W / s = 2 * m := by
      have : W = s * (2 * m) := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ hs]
    have hb1 := hbound (2 * j) (by omega)
    have hb2 := hbound (2 * j + 1) (by omega)
    omega
  · unfold laneSum
    have hWs : W / s = 2 * m := by
      have : W = s * (2 * m) := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ hs]
    rw [hW_div, hWs]
    have hpair : ∀ k, (∑ i ∈ Finset.range (2 * k), (x / 2 ^ (i * s)) % 2 ^ s) =
        ∑ j ∈ Finset.range k, ((x / 2 ^ ((2 * j) * s)) % 2 ^ s + (x / 2 ^ ((2 * j + 1) * s)) % 2 ^ s) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, add_assoc]
    rw [hpair m]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hpow : 2 ^ (j * (2 * s)) = (2 ^ (2 * s)) ^ j := by rw [← pow_mul, mul_comm]
    rw [hpow, hlanes j hjm, ← hpow]
    obtain ⟨h1, h2⟩ := lane_extract_eq W s x j hs ⟨m, hm⟩ (by omega)
    rw [h1, h2]

lemma popcountMasks_eq_bitSum (e : ℕ) (x : ℕ) (hx : x < 2 ^ (2 ^ e)) :
    popcountMasks (mkSwarMasks (2 ^ e)) x = bitSum (2 ^ e) x := by
  set W := 2 ^ e
  have hW_pos : 0 < W := pow_pos (by decide) e
  have hgo : ∀ (fuel k : ℕ) (acc : List (ℕ × ℕ)),
      k ≤ e → e - k ≤ fuel →
      mkSwarMasksGo fuel W (2 ^ k) acc =
        acc.reverse ++ (List.range (e - k)).map (fun j => (2 ^ (k + j), swarMask W (2 ^ (k + j)))) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k acc hk hle
      have heq : e - k = 0 := by omega
      simp [mkSwarMasksGo, heq]
    | succ fuel ih =>
      intro k acc hk hle
      unfold mkSwarMasksGo
      by_cases hke : k = e
      · subst hke; simp [W]
      · have hlt : 2 ^ k < W := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
        have hnotge : ¬(2 ^ k ≥ W) := by omega
        rw [ite_eq_right hnotge, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']]
        rw [ih (k + 1) _ (by omega) (by omega)]
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 1
        have hsub : e - k = (e - (k + 1)) + 1 := by omega
        rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply]
        rw [show k + (j + 1) = k + 1 + j by omega]
  have hmasks : mkSwarMasks W = (List.range e).map (fun j => (2 ^ j, swarMask W (2 ^ j))) := by
    unfold mkSwarMasks
    have hle : e ≤ W := Nat.le_of_lt Nat.lt_two_pow_self
    have h := hgo W 0 [] (Nat.zero_le e) (by omega)
    simpa using h
  unfold popcountMasks
  rw [hmasks]
  have hfold : ∀ k ≤ e,
      let y := ((List.range k).map (fun j => (2 ^ j, swarMask W (2 ^ j)))).foldl
        (fun acc sm => (acc &&& sm.2) + ((acc >>> sm.1) &&& sm.2)) x
      y < 2 ^ W ∧
      (∀ j < W / (2 ^ k), (y / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) ≤ 2 ^ k) ∧
      laneSum W (2 ^ k) y = bitSum W x := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hx, ?_, laneSum_one W x⟩
      intro j _
      have : (x / 2 ^ (j * 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    | succ k ih =>
      intro hk
      obtain ⟨hy_lt, hy_bd, hy_sum⟩ := ih (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hdvd : 2 * 2 ^ k ∣ W := by
        rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']]
        exact Nat.pow_dvd_pow 2 hk
      have hstep := swar_step_spec W (2 ^ k) _ (pow_pos (by decide) k) hdvd hy_lt hy_bd
      rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']] at hstep
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.trans hy_sum⟩
  obtain ⟨hy_lt, _, hy_sum⟩ := hfold e le_rfl
  rw [← hy_sum, laneSum_self W _ hW_pos hy_lt]


lemma shifted {i d : ℕ} (hi : i < 131072) (hd : 0 < d) (s : ℕ) :
    (mkPat 131072 d <<< s).testBit i = true ↔ s ≤ i ∧ s % d = i % d := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun h => ?_
  unfold mkPat
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [geom_quot_testBit d _ _ hd, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    and_iff_right (lt_of_le_of_lt (Nat.sub_le i s) (hi.trans (Nat.lt_mul_div_succ _ hd))),
    ← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' h]
  rfl

lemma sweep_spec (back : Bool) (r a i : ℕ) :
    (sweep back r a).testBit i = true ↔ ∃ d, a ≤ d ∧ d < a + 2^r ∧ (mark back d).testBit i = true := by
  induction r generalizing a with
  | zero =>
    rw [sweep, pow_zero]
    exact ⟨fun h => ⟨a, le_rfl, by omega, h⟩, by
      rintro ⟨d, hd, hd', hh⟩
      rwa [show a = d by omega]⟩
  | succ r ih =>
    rw [sweep, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨d, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩) <;> exact ⟨d, by omega, by omega, h3⟩
    · rintro ⟨d, h1, h2, h3⟩
      by_cases h : d < a + 2^r
      · exact Or.inl ⟨d, h1, h, h3⟩
      · exact Or.inr ⟨d, by omega, by omega, h3⟩

lemma low_spec (w i : ℕ) : (low w).testBit i = decide (i < w) := by
  rw [low, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

lemma pc_card (x : ℕ) (hx : x ≤ low 131072) :
    ((range 131072).filter fun i => x.testBit i = true).card = pc x := by
  rw [card_filter]
  have hl : x < 2 ^ (2 ^ 17 : ℕ) := by
    change x < 2 ^ (131072 : ℕ)
    rw [low, Nat.shiftLeft_eq, one_mul] at hx
    exact Nat.lt_of_le_of_lt hx (Nat.sub_lt (pow_pos (by decide) _) (by decide))
  exact (popcountMasks_eq_bitSum 17 x hl).symm


lemma small_factor {x : ℕ} (hx : 2 ≤ x) (hu : x ≤ 65546) :
    x.Prime ↔ ¬ ∃ d, 2 ≤ d ∧ d < 258 ∧ 2*d ≤ x ∧ d ∣ x := by
  constructor
  · rintro hp ⟨d, hd, _, hdx, hv⟩
    have := hp.eq_one_or_self_of_dvd d hv
    omega
  · intro h
    refine Nat.prime_def_le_sqrt.mpr ⟨hx, fun d hd hl hv => ?_⟩
    have hs : Nat.sqrt 65546 < 258 := Nat.sqrt_lt.mpr (by omega)
    have hsq := Nat.le_sqrt.mp hl
    exact h ⟨d, hd, lt_of_le_of_lt (hl.trans (Nat.sqrt_le_sqrt hu)) hs,
      (Nat.mul_le_mul_right d hd).trans hsq, hv⟩

lemma front_spec {i : ℕ} (hi : i < 65546) (h5 : 3 ≤ i) :
    ¬ (sweep false 8 2).testBit i = true ↔ Nat.Prime i := by
  rw [small_factor (by omega : 2 ≤ i) (by omega), sweep_spec]
  apply not_congr
  refine exists_congr fun d => and_congr_right fun hd => and_congr_right fun _ => ?_
  change (mkPat 131072 d <<< (2*d)).testBit i = true ↔ _
  rw [shifted (by omega : i < 131072) (by omega : 0 < d), Nat.mul_mod_left,
    eq_comm (a := 0), Nat.dvd_iff_mod_eq_zero]

lemma hits_spec (i : ℕ) :
    hits.testBit i = true ↔ i < 65546 ∧ 3 ≤ i ∧ Nat.Prime i := by
  rw [hits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, low_spec]
  by_cases hi : i < 65546
  · simp only [decide_eq_true hi, true_and, Bool.true_xor, Bool.not_eq_true',
      ← Bool.not_eq_true, Nat.testBit_or, Bool.or_eq_true, low_spec, decide_eq_true_eq,
      not_or, not_lt]
    rw [and_iff_right hi]
    exact and_congr_right fun h5 => front_spec hi h5
  · simp only [hi, decide_false, Bool.false_eq_true, false_and]

lemma comp_spec {i : ℕ} (hi : i < 32773) :
    ¬ comp.testBit i = true ↔ Nat.Prime (65546-i) := by
  rw [small_factor (by omega : 2 ≤ 65546-i) (by omega), comp, sweep_spec]
  apply not_congr
  refine exists_congr fun d => and_congr_right fun hd => ?_
  change (d < 258 ∧ (mkPat 131072 d <<< (65546 % d)).testBit i = true) ↔ _
  refine and_congr_right fun hd' => ?_
  rw [shifted (by omega : i < 131072) (by omega : 0 < d), Nat.mod_mod, and_iff_right (by omega : 2*d ≤ 65546-i),
    ← Nat.modEq_iff_dvd' (by omega : i ≤ 65546)]
  change (_ ∧ _) ↔ i % d = 65546 % d
  exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ Nat.mod_le i d, h.symm⟩⟩

lemma hit_bound : hits ≤ low 131072 := by
  refine le_trans (Nat.and_le_left : hits ≤ low 65546) ?_
  unfold low
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) _

def primes := (Ico 3 65546).filter Nat.Prime

lemma size_primes : primes.card = 6544 := by
  have he : primes = (range 131072).filter (fun i => hits.testBit i = true) := by
    ext i
    simp only [primes, mem_filter, mem_Ico, mem_range, hits_spec]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      exact ⟨by omega,hu,hl,hp⟩
    · rintro ⟨_,hu,hl,hp⟩
      exact ⟨⟨hl,hu⟩,hp⟩
  rw [he, pc_card hits hit_bound, sizeP]

def strip (a b : ℕ) := low b &&& (low 65546 ^^^ low a)

lemma strip_spec {i : ℕ} (hi : i < 65546) (a b : ℕ) :
    (strip a b).testBit i = true ↔ i ∈ Ico a b := by
  simp only [strip, Nat.testBit_and, Nat.testBit_xor, low_spec, decide_eq_true hi,
    Bool.true_xor, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, mem_Ico, and_comm]

def cuts (a b : ℕ) := Ico a b ∪ Ico (65546-b) (65546-a)
def cnt (a b : ℕ) := (primes ∩ cuts a b).card
def countBits (a b : ℕ) :=
  pc (hits &&& (strip a b ||| strip (65546-b) (65546-a)))

lemma count_spec (a b : ℕ) : countBits a b = cnt a b := by
  unfold countBits cnt
  rw [← pc_card _ (le_trans Nat.and_le_left hit_bound)]
  refine congrArg Finset.card ?_
  refine Finset.ext fun i => ?_
  simp only [mem_filter, mem_range, Nat.testBit_and, Bool.and_eq_true, hits_spec,
    Nat.testBit_or, Bool.or_eq_true, mem_inter, primes, mem_Ico, cuts, mem_union]
  by_cases hi : i < 65546
  · rw [strip_spec hi, strip_spec hi, mem_Ico, mem_Ico]
    simp only [hi, show i < 131072 by omega, true_and, and_true]
  · simp [hi]

lemma monotone_count {a b c d : ℕ} (ha : c ≤ a) (hb : b ≤ d) : cnt a b ≤ cnt c d := by
  apply card_le_card
  intro i h
  simp only [mem_inter, cuts, mem_union, mem_Ico] at h ⊢
  exact ⟨h.1, by rcases h.2 with h' | h'
                 · exact Or.inl ⟨ha.trans h'.1, h'.2.trans_le hb⟩
                 · exact Or.inr ⟨(Nat.sub_le_sub_left hb _).trans h'.1,
                     h'.2.trans_le (Nat.sub_le_sub_left ha _)⟩⟩

def candidates := low 32773 &&& hits &&& (low 65546 ^^^ comp)
def vacant (l u : ℕ) := (candidates &&& strip l u) == 0

lemma candidate {i : ℕ} (hi : i < 32773) (hp : i ∈ primes) (hq : 65546-i ∈ primes) :
    candidates.testBit i = true := by
  rw [candidates, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
    low_spec, decide_eq_true hi, hits_spec, Nat.testBit_xor, low_spec,
    decide_eq_true (show i < 65546 by omega), Bool.true_xor, Bool.not_eq_true',
    ← Bool.not_eq_true, comp_spec hi]
  simp only [primes, mem_filter, mem_Ico] at hp hq
  exact ⟨⟨rfl, hp.1.2, hp.1.1, hp.2⟩, hq.2⟩

lemma absent {l u i : ℕ} (hv : vacant l u = true) (hc : candidates.testBit i = true)
    (hi : i < 32773) (hl : l ≤ i) (hu : i < u) : False := by
  have hz := eq_of_beq hv
  have ht := (strip_spec (show i < 65546 by omega) l u).mpr (mem_Ico.mpr ⟨hl,hu⟩)
  have hm : (candidates &&& strip l u).testBit i = true := by
    rw [Nat.testBit_and, hc, ht]; rfl
  rw [hz, Nat.zero_testBit] at hm
  contradiction

-- Each row covers l ≤ a < u. Outside a vacant interval [x,y) for b,
-- inclusion of both pieces gives a strict upper or lower bound.
def checkRow (l u x y : ℕ) : Bool :=
  vacant l u || (vacant x y &&
    (Nat.ble x (l+16330) || Nat.ble (countBits l (x-1)) 3271) &&
    (Nat.ble (u+16443) y || Nat.ble 3273 (countBits (u-1) y)))

def checkRows : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | l, [] => Nat.ble 16443 l
  | l, (u,x,y)::tail => checkRow l u x y && checkRows u tail

def rows : List (ℕ × ℕ × ℕ) :=
  [(379, 16333, 16339),
   (678, 16709, 16729),
   (1047, 17008, 17137),
   (1250, 17377, 17383),
   (1460, 17580, 17599),
   (1747, 17790, 17923),
   (1917, 18077, 18127),
   (2040, 18247, 18253),
   (2142, 18370, 18397),
   (2294, 18472, 18553),
   (2367, 18624, 18679),
   (2540, 18697, 18859),
   (2580, 18870, 18913),
   (2617, 0, 0),
   (2634, 18947, 18973),
   (2677, 0, 0),
   (2700, 19023, 19069),
   (2719, 0, 0),
   (2834, 19080, 19219),
   (2887, 0, 0),
   (2888, 19268, 19273),
   (3049, 0, 0),
   (3050, 19443, 19447),
   (3079, 0, 0),
   (3223, 19470, 19597),
   (3313, 0, 0),
   (3558, 19705, 19993),
   (3559, 0, 0),
   (3582, 19994, 20023),
   (3613, 0, 0),
   (3664, 20052, 20107),
   (3709, 0, 0),
   (3848, 20157, 20287),
   (3889, 0, 0),
   (3964, 20349, 20407),
   (4090, 20427, 20533),
   (4264, 20600, 20707),
   (4456, 20793, 20899),
   (4540, 20967, 20983),
   (4714, 21032, 21157),
   (4834, 21248, 21277),
   (5044, 21380, 21487),
   (5134, 21577, 21577),
   (5314, 21655, 21757),
   (5494, 21840, 21937),
   (5704, 22038, 22147),
   (5926, 22263, 22369),
   (6100, 22543, 22543),
   (6337, 0, 0),
   (6616, 22969, 23059),
   (7030, 23239, 23473),
   (7384, 23653, 23827),
   (7564, 23982, 24007),
   (7804, 24159, 24247),
   (8026, 24420, 24469),
   (8254, 24684, 24697),
   (8476, 24919, 24919),
   (8746, 25184, 25189),
   (9094, 25509, 25537),
   (9496, 25879, 25939),
   (9874, 26317, 26317),
   (10390, 26714, 26833),
   (10816, 27243, 27259),
   (11290, 27693, 27733),
   (11944, 28185, 28387),
   (12394, 28808, 28837),
   (12826, 29247, 29269),
   (13570, 29742, 30013),
   (14206, 30510, 30649),
   (14776, 31195, 31219),
   (15514, 31779, 31957),
   (16090, 32509, 32533),
   (16443, 32886, 32886)]

theorem checked : checkRows 3 rows = true := by rfl

lemma impossible {a b : ℕ} (ha : a < 32773) (hb : b < 32773)
    (ca : candidates.testBit a = true) (cb : candidates.testBit b = true)
    (dl : a+16330 ≤ b) (du : b ≤ a+16443) (he : cnt a b = 3272)
    (rs : List (ℕ × ℕ × ℕ)) (l : ℕ) (hl : l ≤ a) (hc : checkRows l rs = true) : False := by
  induction rs generalizing l with
  | nil =>
    rw [checkRows, Nat.ble_eq] at hc
    omega
  | cons r rs ih =>
    obtain ⟨u,x,y⟩ := r
    rw [checkRows, Bool.and_eq_true] at hc
    by_cases hu : a < u
    · have hr := hc.1
      simp only [checkRow, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, count_spec] at hr
      rcases hr with hv | ⟨⟨hv,hx⟩,hy⟩
      · exact absent hv ca ha hl hu
      · by_cases hbx : b < x
        · have hm := monotone_count hl (show b ≤ x-1 by omega)
          omega
        · by_cases hby : b < y
          · exact absent hv cb hb (by omega) hby
          · have hm := monotone_count (show a ≤ u-1 by omega) (show y ≤ b by omega)
            omega
    · exact ih u (by omega) hc.2

end MirrorCount

open MirrorCount

theorem Conjectures.Cuts.Refutecae1d4f566ec07adf4f7fd10 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      ∃ a ∈ C, ∃ b ∈ C, a < b ∧ 2*b < n ∧
        k^2 * Nat.dist (4*(b-a)) n ≤ n ∧
        let J := Finset.Ico a b ∪ Finset.Ico (n-b) (n-a)
        Nat.dist (2*(P ∩ J).card) P.card ≤ 1 ∧
        Nat.dist (2*((P.image (fun p => n-p)) ∩ J).card) P.card ≤ 1) := by
  intro h
  obtain ⟨a,ha,b,hb,hab,hb',hd,hc,_⟩ := h 65546 (by omega) ⟨32773, rfl⟩
  change a ∈ primes.filter (fun p => 65546-p ∈ primes) at ha
  change b ∈ primes.filter (fun p => 65546-p ∈ primes) at hb
  rw [Finset.mem_filter] at ha hb
  have ca := candidate (by omega : a < 32773) ha.1 ha.2
  have cb := candidate (by omega : b < 32773) hb.1 hb.2
  change 289 * Nat.dist (4*(b-a)) 65546 ≤ 65546 at hd
  change Nat.dist (2 * cnt a b) primes.card ≤ 1 at hc
  rw [size_primes] at hc
  unfold Nat.dist at hd hc
  have h3 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha.1).1).1
  exact impossible (by omega) (by omega) ca cb (by omega) (by omega) (by omega) rows 3 h3 checked
