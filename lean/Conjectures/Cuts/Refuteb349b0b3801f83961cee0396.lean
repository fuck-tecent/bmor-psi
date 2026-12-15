import Mathlib

namespace EvalDiv263338
open Finset

-- Geometric bit pattern and SWAR population count adapted from the verified
-- Conjectures.Goldbach.Dusart1999ExplicitNthPrimeBounds.{CertRun,SieveCert}.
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
set_option maxHeartbeats 4000000 in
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
      exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl
  obtain ⟨q, hq⟩ := hdvd
  rw [hstep m, hq]
  have h2 : (2 ^ p - 1) * q * 2 ^ p + (2 ^ p - 1) = (2 ^ p - 1) * (q * 2 ^ p + 1) := by ring
  rw [h2, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
lemma laneSum_one (W x : ℕ) : laneSum W 1 x = bitSum W x := by
  unfold laneSum bitSum
  simp only [Nat.div_one, mul_one, pow_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

set_option maxHeartbeats 4000000 in
lemma laneSum_self (W x : ℕ) (hW : 0 < W) (hx : x < 2 ^ W) : laneSum W W x = x := by
  unfold laneSum
  rw [Nat.div_self hW, Finset.range_one, Finset.sum_singleton]
  simp [Nat.mod_eq_of_lt hx]

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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


def N : ℕ := 263338
def W : ℕ := 2^19
def lo (i : ℕ) : ℕ := 2^i - 1
def hit (rev : Bool) (d : ℕ) : ℕ :=
  if rev then (mkPat N d <<< (N % d)) &&& lo (N - d)
  else mkPat N d ^^^ (mkPat N d &&& lo (d+1))

def sieve (rev : Bool) : ℕ :=
  let base := if rev then lo (N-2) ^^^ 1 else lo N ^^^ lo 3
  let bad := (List.range 512).foldl (fun a j => a ||| hit rev (j+2)) 0
  base ^^^ (bad &&& base)

lemma pat (d i : ℕ) (hd : 2 ≤ d) (hi : i < N) :
    (mkPat N d).testBit i = true ↔ d ∣ i := by
  unfold mkPat
  simp only [Nat.shiftLeft_eq, one_mul]
  have hp : 0 < d := by omega
  rw [geom_quot_testBit _ _ _ hp]
  simp [hi.trans (Nat.lt_mul_div_succ N hp), Nat.dvd_iff_mod_eq_zero]

lemma strip (a b i : ℕ) :
    (a ^^^ (a &&& b)).testBit i = true ↔
      a.testBit i = true ∧ ¬ b.testBit i = true := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

def posAt (rev : Bool) (i : ℕ) := if rev then N-i else i

lemma hit_iff (rev : Bool) (d i : ℕ) (hd : 2 ≤ d) (hi : i < N) :
    (hit rev d).testBit i = true ↔ d < posAt rev i ∧ d ∣ posAt rev i := by
  cases rev
  · simp only [hit, Bool.false_eq_true, ↓reduceIte, strip, pat d i hd hi, lo,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq, posAt]
    omega
  · simp only [hit, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft,
      decide_eq_true_eq, pat d (i - N % d) hd (by omega), lo, Nat.testBit_two_pow_sub_one, posAt]
    have h : d ∣ N-i ↔ i % d = N % d := (Nat.modEq_iff_dvd' hi.le).symm
    rw [h]
    have hr := Nat.mod_lt N (show 0 < d by omega)
    by_cases hl : N % d ≤ i
    · have h' : d ∣ i - N % d ↔ N % d = i % d := by
        rw [← Nat.modEq_iff_dvd' hl]
        exact (show (N % d) % d = i % d ↔ N % d = i % d by rw [Nat.mod_mod])
      rw [h']; omega
    · have := Nat.mod_le i d
      omega

lemma fold_iff (rev : Bool) (i : ℕ) (hi : i < N) (l : List ℕ) (a : ℕ) :
    (l.foldl (fun b j => b ||| hit rev (j+2)) a).testBit i = true ↔
    a.testBit i = true ∨ ∃ j ∈ l, j+2 < posAt rev i ∧ j+2 ∣ posAt rev i := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, hit_iff rev _ _ (by omega) hi]
    simp only [List.mem_cons]
    aesop

def P : Finset ℕ := (Ico 3 N).filter Nat.Prime

lemma prime_iff (x : ℕ) (h : 3 ≤ x) (hx : x < N) :
    Nat.Prime x ↔ ¬ ∃ j < 512, j+2 < x ∧ j+2 ∣ x := by
  constructor
  · rintro hp ⟨j, _, hj, hd⟩
    have := hp.eq_one_or_self_of_dvd _ hd
    omega
  · intro hn
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro m hm hms hd
    have hh := Nat.sqrt_le x
    have hs : x.sqrt ≤ 513 := by
      unfold N at hx
      nlinarith
    have ht : x.sqrt < x := by nlinarith
    apply hn
    refine ⟨m-2, by omega, by omega, ?_⟩
    rwa [Nat.sub_add_cancel hm]

lemma sieve_iff (rev : Bool) (i : ℕ) (hi : i < N) :
    (sieve rev).testBit i = true ↔ posAt rev i ∈ P := by
  unfold sieve
  dsimp only
  rw [Nat.and_comm _ (if rev then _ else _), strip, fold_iff rev i hi]
  have hb : (if rev then lo (N-2) ^^^ 1 else lo N ^^^ lo 3).testBit i = true ↔
      3 ≤ posAt rev i ∧ posAt rev i < N := by
    have hN : N = 263338 := rfl
    have ho : (1 : ℕ).testBit i = decide (i < 1) := Nat.testBit_two_pow_sub_one 1 i
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, lo, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, ho, posAt] <;>
      by_cases h₁ : i < 1 <;> by_cases h₃ : i < 3 <;> by_cases h₂ : i < N-2 <;> simp [hi, h₁, h₂, h₃] <;> omega
  rw [hb]
  simp only [List.mem_range, Nat.zero_testBit, Bool.false_eq_true, false_or, P, mem_filter, mem_Ico]
  exact and_congr_right fun h => (prime_iff _ h.1 h.2).symm

lemma sieve_all (p : ℕ) : (sieve false).testBit p = true ↔ p ∈ P := by
  by_cases hp : p < N
  · exact sieve_iff false p hp
  have h3 : ¬ p < 3 := by unfold N at hp; omega
  have h7 : Nat.testBit 7 p = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [sieve, Nat.testBit_xor, Nat.testBit_and, lo, Nat.testBit_two_pow_sub_one, hp, h7, P]

def D := P.filter (fun i => N-i ∈ P)
def cat (a b : Bool) (i : ℕ) := (decide (i+2 ∈ P) = a ∧ decide (N-i+2 ∈ P) = b)
instance (a b : Bool) (i : ℕ) : Decidable (cat a b i) := by unfold cat; infer_instance
def tally (a b : Bool) :=
  let x := sieve false &&& sieve true
  let y := sieve false >>> 2
  let z := sieve true <<< 2
  let t := if a then x &&& y else x ^^^ (x &&& y)
  popcountMasks (mkSwarMasks W) ((if b then t &&& z else t ^^^ (t &&& z)) % 2^W)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checkT : tally false false = 838 ∧ tally true false = 698 ∧
    tally false true = 698 ∧ tally true true = 416 := by decide +kernel
end EvalDiv263338
namespace EvalDiv263338
open Finset
abbrev S := Finset ℕ
abbrev E := S × S
abbrev F := Finset E
def sz (x : E) := x.1.card + x.2.card
def topF (s : F) (m : ℕ) := s.filter fun x => sz x = m
def Good (s : F) (m c : ℕ) := (∀ x ∈ s, sz x ≤ m) ∧ (topF s m).card = c ∧ 0 < c
def joinE (x y : E) : E := (x.1 ∪ y.1,x.2 ∪ y.2)
def MulF (s t : F) := (s ×ˢ t).image fun z => joinE z.1 z.2
def Apart (x y : E) := Disjoint x.1 y.1 ∧ Disjoint x.2 y.2
lemma goodMul {s t : F} {m c n d : ℕ} (hs : Good s m c) (ht : Good t n d)
    (h : ∀ x ∈ s, ∀ y ∈ t, Apart x y) : Good (MulF s t) (m+n) (c*d) := by
  have he (x) (hx : x ∈ s) (y) (hy : y ∈ t) : sz (joinE x y) = sz x + sz y := by
    simp only [sz,joinE,card_union_of_disjoint (h x hx y hy).1,card_union_of_disjoint (h x hx y hy).2]
    omega
  refine ⟨?_,?_,Nat.mul_pos hs.2.2 ht.2.2⟩
  · intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact (he x hx y hy).le.trans (Nat.add_le_add (hs.1 x hx) (ht.1 y hy))
  have eq : topF (MulF s t) (m+n) = MulF (topF s m) (topF t n) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      change sz (joinE x y) = _ at hz'
      rw [he x hx y hy] at hz'
      have := hs.1 x hx
      have := ht.1 y hy
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_filter.mpr ⟨hx,by dsimp; omega⟩,mem_filter.mpr ⟨hy,by dsimp; omega⟩⟩,rfl⟩
    · intro hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,
        (he x hx y hy).trans (congrArg₂ Nat.add hx' hy')⟩
  rw [eq,MulF,card_image_of_injOn,card_product,hs.2.1,ht.2.1]
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv heq
  simp only [mem_coe,mem_product,topF,mem_filter] at hxy huv
  have h1 := h x hxy.1.1 v huv.2.1
  have h2 := h u huv.1.1 y hxy.2.1
  have aux {a b c d : S} (ad : Disjoint a d) (cb : Disjoint c b) (e : a ∪ b = c ∪ d) :
      a = c ∧ b = d := by
    rw [disjoint_left] at ad cb
    constructor <;> ext i <;> have hh := Finset.ext_iff.mp e i <;>
      simp only [mem_union] at hh <;> specialize @ad i <;> specialize @cb i <;> tauto
  have l := aux h1.1 h2.1 (congrArg Prod.fst heq)
  have r := aux h1.2 h2.2 (congrArg Prod.snd heq)
  exact Prod.ext (Prod.ext l.1 r.1) (Prod.ext l.2 r.2)
end EvalDiv263338
namespace EvalDiv263338
open Finset
lemma bounds {i : ℕ} (hi : i ∈ P) : 3 ≤ i ∧ i < N := mem_Ico.mp (mem_filter.mp hi).1
lemma tallyEq (a b : Bool) : tally a b = (D.filter (cat a b)).card := by
  unfold tally W
  dsimp only
  rw [popcountMasks_eq_bitSum 19 _ (Nat.mod_lt _ (by positivity))]
  unfold bitSum
  have hsub : D.filter (cat a b) ⊆ range W := by
    intro p hp
    exact mem_range.mpr (lt_trans (bounds (mem_filter.mp (mem_filter.mp hp).1).1).2 (by decide : N < W))
  symm
  rw [← sum_const_nat (s := D.filter (cat a b)) (m := 1) (f := fun _ => 1) (by simp) |>.trans (Nat.mul_one _)]
  have iffbit (p : ℕ) (hp : p ∈ range W) :
      ((if b then (if a then (sieve false &&& sieve true) &&& (sieve false >>> 2)
        else (sieve false &&& sieve true) ^^^ ((sieve false &&& sieve true) &&& (sieve false >>> 2))) &&& (sieve true <<< 2)
        else (if a then (sieve false &&& sieve true) &&& (sieve false >>> 2)
        else (sieve false &&& sieve true) ^^^ ((sieve false &&& sieve true) &&& (sieve false >>> 2))) ^^^
        ((if a then (sieve false &&& sieve true) &&& (sieve false >>> 2)
        else (sieve false &&& sieve true) ^^^ ((sieve false &&& sieve true) &&& (sieve false >>> 2))) &&& (sieve true <<< 2))) % 2^(2^19)).testBit p = true ↔ p ∈ D.filter (cat a b) := by
    have hl : p < 2^19 := mem_range.mp hp
    rw [Nat.testBit_mod_two_pow]
    by_cases h : p ∈ P
    · obtain ⟨h3,hn⟩ := bounds h
      have e : N-(p-2) = N-p+2 := by omega
      cases a <;> cases b <;> simp only [Bool.false_eq_true,↓reduceIte, strip,Nat.testBit_and,
        Bool.and_eq_true,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,decide_eq_true_eq,hl,
        sieve_all,sieve_iff true p hn,sieve_iff true (p-2) (by omega),posAt,e,h,D,mem_filter,cat] <;>
        simp [show 2 ≤ p by omega, and_assoc,Nat.add_comm 2 p]
    · cases a <;> cases b <;> simp only [Bool.false_eq_true,↓reduceIte, strip,Nat.testBit_and,
        Bool.and_eq_true,sieve_all,h,D,mem_filter] <;> simp
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · exact sum_congr rfl fun p hp => (ite_eq_left ((iffbit p (hsub hp)).mpr hp)).symm
  · exact fun p hp hn => ite_eq_right (mt (iffbit p hp).mp hn)
end EvalDiv263338
namespace EvalDiv263338
open Finset
def Row (a : S) := a.powerset.filter fun s => ∀ i ∈ s, i+2 ∉ s
def Fam (a b : S) (v : Bool) : F := ((Row a) ×ˢ (Row b)).filter fun x =>
  ∀ i ∈ x.1, ∀ j ∈ x.2, v = true → i+j ≠ N
lemma memFam {a b : S} {v : Bool} {x y : S} : (x,y) ∈ Fam a b v ↔
    ((x ⊆ a ∧ ∀ i ∈ x, i+2 ∉ x) ∧ (y ⊆ b ∧ ∀ i ∈ y, i+2 ∉ y)) ∧
    ∀ i ∈ x, ∀ j ∈ y, v = true → i+j ≠ N := by
  simp [Fam,Row]
def Sep (a c : S) := Disjoint a c ∧ ∀ i ∈ a, ∀ j ∈ c, i+2 ≠ j ∧ j+2 ≠ i
def Cross (a b : S) := ∀ i ∈ a, ∀ j ∈ b, i+j ≠ N
lemma rowJoin {a c x y : S} (h : Sep a c) (hx : x ∈ Row a) (hy : y ∈ Row c) :
    x ∪ y ∈ Row (a ∪ c) := by
  simp only [Row,mem_filter,mem_powerset] at *
  refine ⟨union_subset_union hx.1 hy.1,?_⟩
  intro i hi h'
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp h' with hj|hj
  · exact hx.2 i hi hj
  · exact (h.2 i (hx.1 hi) _ (hy.1 hj)).1 rfl
  · exact (h.2 _ (hx.1 hj) i (hy.1 hi)).2 rfl
  · exact hy.2 i hi hj
lemma famMul {a b c d : S} (h : Sep a c) (k : Sep b d) (l : Cross a d) (r : Cross c b)
    (v : Bool) : Fam (a ∪ c) (b ∪ d) v = MulF (Fam a b v) (Fam c d v) := by
  ext ⟨x,y⟩
  constructor
  · intro hz
    obtain ⟨⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩,hv⟩ := memFam.mp hz
    have part (s t : S) : (x ∩ s,y ∩ t) ∈ Fam s t v := by
      refine memFam.mpr ⟨⟨⟨inter_subset_right,?_⟩,⟨inter_subset_right,?_⟩⟩,?_⟩
      · exact fun i hi hj => hx' i (mem_inter.mp hi).1 (mem_inter.mp hj).1
      · exact fun i hi hj => hy' i (mem_inter.mp hi).1 (mem_inter.mp hj).1
      · exact fun i hi j hj => hv i (mem_inter.mp hi).1 j (mem_inter.mp hj).1
    exact mem_image.mpr ⟨((x ∩ a,y ∩ b),(x ∩ c,y ∩ d)),mem_product.mpr ⟨part a b,part c d⟩,
      Prod.ext (by simp [joinE,← inter_union_distrib_left,inter_eq_left.mpr hx])
        (by simp [joinE,← inter_union_distrib_left,inter_eq_left.mpr hy])⟩
  · intro hz
    obtain ⟨⟨⟨s,t⟩,⟨u,w⟩⟩,hst,e⟩ := mem_image.mp hz
    rw [← e]
    obtain ⟨h1,h2⟩ := mem_product.mp hst
    have g := memFam.mp h1
    have f := memFam.mp h2
    obtain ⟨h1,_⟩ := mem_filter.mp h1
    obtain ⟨h2,_⟩ := mem_filter.mp h2
    obtain ⟨hs,ht⟩ := mem_product.mp h1
    obtain ⟨hu,hw⟩ := mem_product.mp h2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨rowJoin h hs hu,rowJoin k ht hw⟩,?_⟩
    intro i hi j hj hv
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact g.2 i hi j hj hv
    · exact l i (g.1.1.1 hi) j (f.1.2.1 hj)
    · exact r i (f.1.1.1 hi) j (g.1.2.1 hj)
    · exact f.2 i hi j hj hv
lemma combine {a b c d : S} (h : Sep a c) (k : Sep b d) (l : Cross a d) (r : Cross c b)
    {v : Bool} {m n i j : ℕ} (u : Good (Fam a b v) m i) (w : Good (Fam c d v) n j) :
    Good (Fam (a ∪ c) (b ∪ d) v) (m+n) (i*j) := by
  rw [famMul h k l r]
  apply goodMul u w
  rintro ⟨x,y⟩ hx ⟨z,t⟩ hz
  exact ⟨h.1.mono (memFam.mp hx).1.1.1 (memFam.mp hz).1.1.1,
    k.1.mono (memFam.mp hx).1.2.1 (memFam.mp hz).1.2.1⟩
end EvalDiv263338
namespace EvalDiv263338
open Finset
def piece (p : ℕ) (a : Bool) : S := if a then {p,p+2} else {p}
def gain (a b : Bool) : ℕ := if a || b then 2 else 1
def ways (a b : Bool) : ℕ := if a && b then 3 else if a || b then 1 else 2
def origWays (a b : Bool) : ℕ := (if a then 2 else 1) * (if b then 2 else 1)
lemma test (p : ℕ) : Row {p,p+2} = {∅,{p},{p+2}} := by
  simp [Row,powerset_insert]
  ext x
  simp
  constructor
  · rintro ⟨((rfl|rfl)|rfl|rfl),h⟩ <;> simp_all
  · rintro (rfl|rfl|rfl) <;> simp
lemma sing (p : ℕ) : Row {p} = {∅,{p}} := by
  ext x
  simp [Row,powerset_insert]
  aesop
set_option maxHeartbeats 2000000 in
lemma small000 (p q : ℕ) (e : p+q = N) :
    Good (Fam (piece p false) (piece q false) false) 2 (origWays false false) := by
  have eq : Fam (piece p false) (piece q false) false = {(∅,∅),(∅,{q}),({p},∅),({p},{q})} := by
    ext ⟨x,y⟩
    simp only [Fam,piece,Bool.false_eq_true,↓reduceIte,test,sing,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨(rfl|rfl),(rfl|rfl)⟩,h⟩ <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [← e] <;> omega
  rw [eq]
  simp only [Good,topF,filter_insert,filter_singleton]
  simp [sz,gain,ways,origWays,card_insert_of_notMem]

set_option maxHeartbeats 2000000 in
lemma small001 (p q : ℕ) (e : p+q = N) :
    Good (Fam (piece p false) (piece q false) true) (gain false false) (ways false false) := by
  have eq : Fam (piece p false) (piece q false) true = {(∅,∅),(∅,{q}),({p},∅)} := by
    ext ⟨x,y⟩
    simp only [Fam,piece,Bool.false_eq_true,↓reduceIte,test,sing,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨(rfl|rfl),(rfl|rfl)⟩,h⟩ <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [← e] <;> omega
  rw [eq]
  simp only [Good,topF,filter_insert,filter_singleton]
  simp [sz,gain,ways,origWays,card_insert_of_notMem]

set_option maxHeartbeats 2000000 in
lemma small010 (p q : ℕ) (e : p+q = N) :
    Good (Fam (piece p false) (piece q true) false) 2 (origWays false true) := by
  have eq : Fam (piece p false) (piece q true) false = {(∅,∅),(∅,{q}),(∅,{q+2}),({p},∅),({p},{q}),({p},{q+2})} := by
    ext ⟨x,y⟩
    simp only [Fam,piece,Bool.false_eq_true,↓reduceIte,test,sing,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨(rfl|rfl),(rfl|rfl|rfl)⟩,h⟩ <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [← e] <;> omega
  rw [eq]
  simp only [Good,topF,filter_insert,filter_singleton]
  simp [sz,gain,ways,origWays,card_insert_of_notMem]

set_option maxHeartbeats 2000000 in
lemma small011 (p q : ℕ) (e : p+q = N) :
    Good (Fam (piece p false) (piece q true) true) (gain false true) (ways false true) := by
  have eq : Fam (piece p false) (piece q true) true = {(∅,∅),(∅,{q}),(∅,{q+2}),({p},∅),({p},{q+2})} := by
    ext ⟨x,y⟩
    simp only [Fam,piece,Bool.false_eq_true,↓reduceIte,test,sing,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨(rfl|rfl),(rfl|rfl|rfl)⟩,h⟩ <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [← e] <;> omega
  rw [eq]
  simp only [Good,topF,filter_insert,filter_singleton]
  simp [sz,gain,ways,origWays,card_insert_of_notMem]

set_option maxHeartbeats 2000000 in
lemma small100 (p q : ℕ) (e : p+q = N) :
    Good (Fam (piece p true) (piece q false) false) 2 (origWays true false) := by
  have eq : Fam (piece p true) (piece q false) false = {(∅,∅),(∅,{q}),({p},∅),({p},{q}),({p+2},∅),({p+2},{q})} := by
    ext ⟨x,y⟩
    simp only [Fam,piece,Bool.false_eq_true,↓reduceIte,test,sing,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨(rfl|rfl|rfl),(rfl|rfl)⟩,h⟩ <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [← e] <;> omega
  rw [eq]
  simp only [Good,topF,filter_insert,filter_singleton]
  simp [sz,gain,ways,origWays,card_insert_of_notMem]

set_option maxHeartbeats 2000000 in
lemma small101 (p q : ℕ) (e : p+q = N) :
    Good (Fam (piece p true) (piece q false) true) (gain true false) (ways true false) := by
  have eq : Fam (piece p true) (piece q false) true = {(∅,∅),(∅,{q}),({p},∅),({p+2},∅),({p+2},{q})} := by
    ext ⟨x,y⟩
    simp only [Fam,piece,Bool.false_eq_true,↓reduceIte,test,sing,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨(rfl|rfl|rfl),(rfl|rfl)⟩,h⟩ <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [← e] <;> omega
  rw [eq]
  simp only [Good,topF,filter_insert,filter_singleton]
  simp [sz,gain,ways,origWays,card_insert_of_notMem]

set_option maxHeartbeats 2000000 in
lemma small110 (p q : ℕ) (e : p+q = N) :
    Good (Fam (piece p true) (piece q true) false) 2 (origWays true true) := by
  have eq : Fam (piece p true) (piece q true) false = {(∅,∅),(∅,{q}),(∅,{q+2}),({p},∅),({p},{q}),({p},{q+2}),({p+2},∅),({p+2},{q}),({p+2},{q+2})} := by
    ext ⟨x,y⟩
    simp only [Fam,piece,Bool.false_eq_true,↓reduceIte,test,sing,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨(rfl|rfl|rfl),(rfl|rfl|rfl)⟩,h⟩ <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [← e] <;> omega
  rw [eq]
  simp only [Good,topF,filter_insert,filter_singleton]
  simp [sz,gain,ways,origWays,card_insert_of_notMem]

set_option maxHeartbeats 2000000 in
lemma small111 (p q : ℕ) (e : p+q = N) :
    Good (Fam (piece p true) (piece q true) true) (gain true true) (ways true true) := by
  have eq : Fam (piece p true) (piece q true) true = {(∅,∅),(∅,{q}),(∅,{q+2}),({p},∅),({p},{q+2}),({p+2},∅),({p+2},{q}),({p+2},{q+2})} := by
    ext ⟨x,y⟩
    simp only [Fam,piece,Bool.false_eq_true,↓reduceIte,test,sing,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨(rfl|rfl|rfl),(rfl|rfl|rfl)⟩,h⟩ <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [← e] <;> omega
  rw [eq]
  simp only [Good,topF,filter_insert,filter_singleton]
  simp [sz,gain,ways,origWays,card_insert_of_notMem]

end EvalDiv263338
namespace EvalDiv263338
open Finset
lemma modP {x : ℕ} (hx : x ∈ P) (h : x ≠ 3) : x % 3 ≠ 0 := by
  intro he
  have := (mem_filter.mp hx).2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
  omega
lemma modD {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) (e : x+y=N) : 7 < x ∧ x % 3 = 2 := by
  have a : x ≠ 3 := by
    intro h
    have : y = 263335 := by unfold N at e; omega
    exact Nat.not_prime_of_dvd_of_lt (show 5 ∣ y from ⟨52667,by omega⟩) (by omega) (by omega) (mem_filter.mp hy).2
  have b : y ≠ 3 := by
    intro h
    have : x = 263335 := by unfold N at e; omega
    exact Nat.not_prime_of_dvd_of_lt (show 5 ∣ x from ⟨52667,by omega⟩) (by omega) (by omega) (mem_filter.mp hx).2
  have c : x ≠ 5 := by
    intro h
    have : y = 263333 := by unfold N at e; omega
    exact Nat.not_prime_of_dvd_of_lt (show 7 ∣ y from ⟨37619,by omega⟩) (by omega) (by omega) (mem_filter.mp hy).2
  have := modP hx a
  have := modP hy b
  have := bounds hx
  unfold N at e
  omega
def flipN (i : ℕ) := N-i
def OK (f : ℕ → ℕ) := Set.InjOn f D ∧ ∀ i ∈ D, f i ∈ P ∧ 7 < f i ∧ f i % 3 = 2
lemma pairD {i : ℕ} (hi : i ∈ D) : i ∈ P ∧ flipN i ∈ P ∧ i+flipN i=N := by
  obtain ⟨h,g⟩ := mem_filter.mp hi
  exact ⟨h,g,Nat.add_sub_of_le (bounds h).2.le⟩
lemma okL : OK id := by
  refine ⟨Set.injOn_id _,fun i hi => ?_⟩
  obtain ⟨h,g,e⟩ := pairD hi
  exact ⟨h,modD h g e⟩
lemma okR : OK flipN := by
  constructor
  · intro i hi j hj e
    have := (pairD hi).2.2
    have := (pairD hj).2.2
    omega
  · intro i hi
    obtain ⟨h,g,e⟩ := pairD hi
    exact ⟨g,modD g h ((Nat.add_comm ..).trans e)⟩
def region (f : ℕ → ℕ) (t : S) := P.filter fun x => ∀ i ∈ D, x = f i ∨ x = f i+2 → i ∈ t
def block (x : ℕ) := P.filter fun y => y = x ∨ y = x+2
lemma whole (f : ℕ → ℕ) : region f D = P := by
  ext i
  exact mem_filter.trans (and_iff_left (fun i hi _ => hi))
lemma splitR {f : ℕ → ℕ} (hf : OK f) {i : ℕ} (hi : i ∈ D) (t : S) :
    region f (insert i t) = block (f i) ∪ region f t := by
  ext x
  simp only [region,block,mem_filter,mem_union,mem_insert]
  constructor
  · rintro ⟨hx,h⟩
    by_cases hh : x = f i ∨ x = f i+2
    · exact .inl ⟨hx,hh⟩
    exact .inr ⟨hx,fun j hj he => (h j hj he).resolve_left (by rintro rfl; exact hh he)⟩
  · rintro (⟨hx,h⟩|⟨hx,h⟩)
    · refine ⟨hx, fun j hj he => .inl (hf.1 hj hi ?_)⟩
      have := (hf.2 i hi).2
      have := (hf.2 j hj).2
      omega
    exact ⟨hx,fun j hj he => .inr (h j hj he)⟩
lemma separate {f : ℕ → ℕ} (hf : OK f) {i : ℕ} (hi : i ∈ D) {t : S} (ht : i ∉ t) :
    Sep (block (f i)) (region f t) := by
  have ha := (hf.2 i hi).2
  constructor
  · rw [disjoint_left]
    exact fun _ hx hy => ht ((mem_filter.mp hy).2 i hi (mem_filter.mp hx).2)
  intro x hx y hy
  have hx' := (mem_filter.mp hx).2
  have hy' : ¬ (y = f i ∨ y = f i+2) := fun h => ht ((mem_filter.mp hy).2 i hi h)
  by_cases h3 : y = 3
  · omega
  have := modP (mem_filter.mp hy).1 h3
  omega
lemma separateCross {f g : ℕ → ℕ} (hf : OK f) {i : ℕ} (hi : i ∈ D) {t : S} (ht : i ∉ t)
    (e : f i + g i = N) : Cross (block (f i)) (region g t) := by
  intro x hx y hy he
  have ha := (hf.2 i hi).2
  have hm := modD (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
  have := (mem_filter.mp hx).2
  exact ht ((mem_filter.mp hy).2 i hi (by omega))
end EvalDiv263338
namespace EvalDiv263338
open Finset
lemma small (p q : ℕ) (e : p+q=N) (a b v : Bool) :
    Good (Fam (piece p a) (piece q b) v) (if v then gain a b else 2)
      (if v then ways a b else origWays a b) := by
  cases a <;> cases b <;> cases v
  · exact small000 p q e
  · exact small001 p q e
  · exact small010 p q e
  · exact small011 p q e
  · exact small100 p q e
  · exact small101 p q e
  · exact small110 p q e
  · exact small111 p q e
lemma pieceEq {p : ℕ} (hp : p ∈ P) : block p = piece p (decide (p+2 ∈ P)) := by
  ext x
  by_cases h : p+2 ∈ P <;> simp [block,piece,h] <;> aesop
def cnt (t : S) (a b : Bool) := (t.filter (cat a b)).card
def dim (t : S) (v : Bool) := (if v then 1 else 2) * cnt t false false +
  2*cnt t true false + 2*cnt t false true + 2*cnt t true true
def mult (t : S) (v : Bool) := if v then 2^cnt t false false * 3^cnt t true true
  else 2^cnt t true false * 2^cnt t false true * 4^cnt t true true
lemma cntStep {t : S} {i : ℕ} (h : i ∉ t) (a b : Bool) :
    cnt (insert i t) a b = cnt t a b + if cat a b i then 1 else 0 := by
  unfold cnt
  rw [filter_insert]
  split
  · exact card_insert_of_notMem (fun hi => h (mem_filter.mp hi).1)
  · simp
set_option maxHeartbeats 2000000 in
lemma step {t : S} {i : ℕ} (h : i ∉ t) (v : Bool) :
    let a := decide (i+2 ∈ P)
    let b := decide (flipN i+2 ∈ P)
    dim (insert i t) v = (if v then gain a b else 2) + dim t v ∧
    mult (insert i t) v = (if v then ways a b else origWays a b) * mult t v := by
  dsimp only [dim,mult,flipN]
  simp only [cntStep h,cat]
  cases v <;> by_cases ha : i+2 ∈ P <;> by_cases hb : N-i+2 ∈ P <;>
    simp [ha,hb,gain,ways,origWays,pow_succ] <;> (try constructor) <;> ring
def family (t : S) := Fam (region id t) (region flipN t)
lemma build {m c : ℕ} (hbase : Good (family ∅ false) m c) (t : S) (ht : t ⊆ D) (v : Bool) :
    Good (family t v) (dim t v + m) (mult t v * c) := by
  induction t using Finset.induction_on with
  | empty =>
    have eq : family ∅ v = family ∅ false := by
      ext ⟨x,y⟩
      unfold family
      rw [memFam,memFam]
      apply and_congr_right
      intro h
      refine iff_of_true ?_ (by simp)
      intro i hi j hj _ he
      obtain ⟨hiP,hi'⟩ := mem_filter.mp (h.1.1 hi)
      have hjP := (mem_filter.mp (h.2.1 hj)).1
      have hd : i ∈ D := mem_filter.mpr ⟨hiP,by rwa [show N-i=j by omega]⟩
      exact notMem_empty i (hi' i hd (.inl rfl))
    rw [eq]
    cases v <;> simpa [dim,mult,cnt] using hbase
  | @insert i t hi ih =>
    obtain ⟨hd,ht'⟩ := insert_subset_iff.mp ht
    obtain ⟨hl,hr,e⟩ := pairD hd
    have hsmall := small i (flipN i) e (decide (i+2 ∈ P)) (decide (flipN i+2 ∈ P)) v
    rw [← pieceEq hl,← pieceEq hr] at hsmall
    have h1 : Cross (block i) (region flipN t) := separateCross okL hd hi e
    have h2 : Cross (region id t) (block (flipN i)) := by
      intro x hx y hy he
      exact separateCross (g:=id) okR hd hi ((Nat.add_comm ..).trans e) y hy x hx ((Nat.add_comm ..).trans he)
    have hh := combine (separate okL hd hi) (separate okR hd hi) h1 h2 hsmall (ih ht')
    obtain ⟨h3,h4⟩ := step hi v
    unfold family
    rw [splitR okL hd,splitR okR hd,h3,h4,Nat.add_assoc,Nat.mul_assoc]
    exact hh
lemma goodEx {s : F} (h : s.Nonempty) : ∃ m c, Good s m c := by
  obtain ⟨x,hx,he⟩ := exists_mem_eq_sup s h sz
  exact ⟨s.sup sz,_,fun y hy => le_sup (f:=sz) hy,rfl,card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he.symm⟩⟩⟩
lemma readGood {s : F} {m c : ℕ} (h : Good s m c) :
    s.sup sz = m ∧ (topF s (s.sup sz)).card = c := by
  have hp := h.2.2
  rw [← h.2.1] at hp
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have e : s.sup sz = m := le_antisymm (Finset.sup_le h.1) (he ▸ le_sup (f:=sz) hx)
  rw [e]
  exact ⟨rfl,h.2.1⟩
end EvalDiv263338
namespace EvalDiv263338
open Finset
def U := (Row P) ×ˢ (Row P)
def V := U.filter fun e => ∀ i ∈ e.1, N-i ∉ e.2
lemma ueq : family D false = U := by
  rw [family,whole,whole]
  simp [Fam,U]
lemma eqAux (s : S) (hs : ∀ i ∈ s, i ≤ N) : Fam s s true = ((Row s) ×ˢ (Row s)).filter (fun e => ∀ i ∈ e.1, N-i ∉ e.2) := by
  ext ⟨x,y⟩
  simp only [Fam,mem_filter,mem_product]
  apply and_congr_right
  intro h
  have hx : x ⊆ s := mem_powerset.mp (mem_filter.mp h.1).1
  constructor
  · intro g i hi hj
    exact g i hi _ hj trivial (Nat.add_sub_of_le (hs i (hx hi)))
  · intro g i hi j hj _ he
    exact g i hi (by rwa [show N-i=j by omega])
lemma veq : family D true = V := by
  rw [family,whole,whole]
  exact eqAux P (fun _ h => (bounds h).2.le)
lemma arithAux (t : S) (a : cnt t false false = 838) (b : cnt t true false = 698)
    (d : cnt t false true = 698) (e : cnt t true true = 416) (m c : ℕ) (hc : 0 < c) :
    mult t true * c * 2^(dim t false + m) <
    mult t false * c * 2^(dim t true + m + N/(4*(Nat.log 2 N)^2)) := by
  unfold dim mult
  rw [a,b,d,e]
  have hl : Nat.log 2 N = 18 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> unfold N <;> norm_num
  rw [hl]
  change 2^838 * 3^416 * c * 2^(5300+m) < 2^698 * 2^698 * 4^416 * c * 2^(4462+m+203)
  rw [Nat.add_right_comm 4462 m 203,pow_add 2 5300 m,pow_add 2 (4462+203) m,
    mul_mul_mul_comm _ c _ (2^m),mul_mul_mul_comm _ c _ (2^m)]
  exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) (Nat.mul_pos hc (by positivity))
lemma arith (m c : ℕ) (hc : 0 < c) :
    mult D true * c * 2^(dim D false + m) <
    mult D false * c * 2^(dim D true + m + N/(4*(Nat.log 2 N)^2)) := by
  obtain ⟨a,b,d,e⟩ := checkT
  rw [tallyEq] at a b d e
  exact arithAux D a b d e m c hc
def weight (u v : F) (n : ℕ) : Prop :=
  (topF u (u.sup sz)).card * 2^(v.sup sz + n/(4*(Nat.log 2 n)^2)) ≤
    (topF v (v.sup sz)).card * 2^(u.sup sz)
def raw (n : ℕ) : Prop :=
      let k := Nat.log 2 n
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let R := P.powerset.filter (fun S => ∀ i ∈ S, i+2 ∉ S)
      let U := R.product R
      let V := U.filter (fun e => ∀ i ∈ e.1, n-i ∉ e.2)
      let size := fun e : Finset ℕ × Finset ℕ => e.1.card + e.2.card
      let M := fun F : Finset (Finset ℕ × Finset ℕ) => F.sup size
      let C := fun F : Finset (Finset ℕ × Finset ℕ) =>
        (F.filter (fun e => size e = M F)).card
      C U * 2^(M V + (n/(4*k^2))) ≤ C V * 2^(M U)
def pp (n : ℕ) := (Ico 3 n).filter Nat.Prime
def uu (n : ℕ) := (Row (pp n)) ×ˢ (Row (pp n))
def vv (n : ℕ) := (uu n).filter fun e => ∀ i ∈ e.1, n-i ∉ e.2
lemma bridge (n : ℕ) : raw n → weight (uu n) (vv n) n := by
  exact fun h => h
lemma doneAux (u v : F) (m c : ℕ) (hc : 0 < c)
    (hu : Good u (dim D false + m) (mult D false * c))
    (hv : Good v (dim D true + m) (mult D true * c)) :
    ¬ weight u v N := by
  unfold weight
  apply Nat.not_le_of_gt
  obtain ⟨eu,cu⟩ := readGood hu
  obtain ⟨ev,cv⟩ := readGood hv
  rw [cu,cv,eu,ev]
  exact arith m c hc
lemma failWeight : ¬ weight U V N := by
  have h0 (a b : S) : (Fam a b false).Nonempty := ⟨(∅,∅),memFam.mpr (by simp)⟩
  obtain ⟨m,c,h⟩ := goodEx (s:=family ∅ false) (h0 _ _)
  have hu := build h D (Subset.refl _) false
  have hv := build h D (Subset.refl _) true
  rw [ueq] at hu
  rw [veq] at hv
  exact doneAux U V m c h.2.2 hu hv
lemma finish (h : ∀ n : ℕ, 262144 ≤ n → Even n → raw n) : False := by
  have hh := bridge N (h N (by unfold N; omega) ⟨131669,rfl⟩)
  unfold vv uu pp at hh
  have hf := failWeight
  unfold V U P at hf
  exact hf hh
end EvalDiv263338
open EvalDiv263338

theorem Conjectures.Cuts.Refuteb349b0b3801f83961cee0396 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let R := P.powerset.filter (fun S => ∀ i ∈ S, i+2 ∉ S)
      let U := R.product R
      let V := U.filter (fun e => ∀ i ∈ e.1, n-i ∉ e.2)
      let size := fun e : Finset ℕ × Finset ℕ => e.1.card + e.2.card
      let M := fun F : Finset (Finset ℕ × Finset ℕ) => F.sup size
      let C := fun F : Finset (Finset ℕ × Finset ℕ) =>
        (F.filter (fun e => size e = M F)).card
      C U * 2^(M V + (n/(4*k^2))) ≤ C V * 2^(M U)) := by
  intro h
  exact finish h
