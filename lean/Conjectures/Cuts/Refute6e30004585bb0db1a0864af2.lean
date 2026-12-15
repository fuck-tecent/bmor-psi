import Mathlib

namespace EvalDiv465174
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
private lemma geom_quot_succ (p m : ℕ) (hp : 0 < p) :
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
private lemma geom_quot_testBit (p m i : ℕ) (hp : 0 < p) :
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

private def bitSum (W x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range W, if x.testBit i then 1 else 0

private def laneSum (W s x : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (W / s), (x / 2 ^ (j * s)) % 2 ^ s

set_option maxHeartbeats 4000000 in
private lemma laneSum_one (W x : ℕ) : laneSum W 1 x = bitSum W x := by
  unfold laneSum bitSum
  simp only [Nat.div_one, mul_one, pow_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

set_option maxHeartbeats 4000000 in
private lemma laneSum_self (W x : ℕ) (hW : 0 < W) (hx : x < 2 ^ W) : laneSum W W x = x := by
  unfold laneSum
  rw [Nat.div_self hW, Finset.range_one, Finset.sum_singleton]
  simp [Nat.mod_eq_of_lt hx]

set_option maxHeartbeats 4000000 in
private lemma swarMask_testBit (W s i : ℕ) (hs : 0 < s) (hdvd : 2 * s ∣ W) :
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
private lemma lane_extract_eq (W s x j : ℕ) (hs : 0 < s) (hdvd : 2 * s ∣ W)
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
private lemma lane_add_no_carry (m B a b : ℕ) (hB : 0 < B)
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
private lemma swarMask_lt (W s : ℕ) (hs : 0 < s) : swarMask W s < 2 ^ W := by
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
private lemma swar_step_spec (W s x : ℕ) (hs : 0 < s) (hdvd : 2 * s ∣ W)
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
private lemma popcountMasks_eq_bitSum (e : ℕ) (x : ℕ) (hx : x < 2 ^ (2 ^ e)) :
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


def N : ℕ := 465174
def W : ℕ := 2^19
def lo (i : ℕ) : ℕ := 2^i - 1
def hit (rev : Bool) (d : ℕ) : ℕ :=
  if rev then (mkPat N d <<< (N % d)) &&& lo (N - d)
  else mkPat N d ^^^ (mkPat N d &&& lo (d+1))

def sieve (rev : Bool) : ℕ :=
  let base := if rev then lo (N-2) ^^^ 1 else lo N ^^^ lo 3
  let bad := (List.range 681).foldl (fun a j => a ||| hit rev (j+2)) 0
  base ^^^ (bad &&& base)

def ranks : ℕ :=
  (((List.range 19).foldl (fun a j => a ^^^ (a <<< (2^j))) (sieve false)) <<< 1) &&& lo N

def rows (j : ℕ) : ℕ :=
  if j = 0 then sieve false ^^^ (sieve false &&& ranks)
  else sieve false &&& ranks

def coeff (j i : ℕ) : ℕ :=
  popcountMasks (mkSwarMasks W) ((rows j &&& (sieve true <<< (6*i))) % 2^W)

def tally (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => tally j i + (coeff j i : ℤ) * (-1)^i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rank_check :
    ranks = (((ranks ^^^ sieve false) <<< 1) &&& lo N) := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem tally_check :
    tally 0 16 = 0 ∧ tally 1 16 = 0 := by decide +kernel

private lemma pat (d i : ℕ) (hd : 2 ≤ d) (hi : i < N) :
    (mkPat N d).testBit i = true ↔ d ∣ i := by
  unfold mkPat
  simp only [Nat.shiftLeft_eq, one_mul]
  have hp : 0 < d := by omega
  rw [geom_quot_testBit _ _ _ hp]
  simp [hi.trans (Nat.lt_mul_div_succ N hp), Nat.dvd_iff_mod_eq_zero]

private lemma strip (a b i : ℕ) :
    (a ^^^ (a &&& b)).testBit i = true ↔
      a.testBit i = true ∧ ¬ b.testBit i = true := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

def posAt (rev : Bool) (i : ℕ) := if rev then N-i else i

private lemma hit_iff (rev : Bool) (d i : ℕ) (hd : 2 ≤ d) (hi : i < N) :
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

private lemma fold_iff (rev : Bool) (i : ℕ) (hi : i < N) (l : List ℕ) (a : ℕ) :
    (l.foldl (fun b j => b ||| hit rev (j+2)) a).testBit i = true ↔
    a.testBit i = true ∨ ∃ j ∈ l, j+2 < posAt rev i ∧ j+2 ∣ posAt rev i := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, hit_iff rev _ _ (by omega) hi]
    simp only [List.mem_cons]
    aesop

def P : Finset ℕ := (Ico 3 N).filter Nat.Prime

private lemma prime_iff (x : ℕ) (h : 3 ≤ x) (hx : x < N) :
    Nat.Prime x ↔ ¬ ∃ j < 681, j+2 < x ∧ j+2 ∣ x := by
  constructor
  · rintro hp ⟨j, _, hj, hd⟩
    have := hp.eq_one_or_self_of_dvd _ hd
    omega
  · intro hn
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro m hm hms hd
    have hh := Nat.sqrt_le x
    have hs : x.sqrt ≤ 682 := by
      unfold N at hx
      nlinarith
    have ht : x.sqrt < x := by nlinarith
    apply hn
    refine ⟨m-2, by omega, by omega, ?_⟩
    rwa [Nat.sub_add_cancel hm]

private lemma sieve_iff (rev : Bool) (i : ℕ) (hi : i < N) :
    (sieve rev).testBit i = true ↔ posAt rev i ∈ P := by
  unfold sieve
  dsimp only
  rw [Nat.and_comm _ (if rev then _ else _), strip, fold_iff rev i hi]
  have hb : (if rev then lo (N-2) ^^^ 1 else lo N ^^^ lo 3).testBit i = true ↔
      3 ≤ posAt rev i ∧ posAt rev i < N := by
    have hN : N = 465174 := rfl
    have ho : (1 : ℕ).testBit i = decide (i < 1) := Nat.testBit_two_pow_sub_one 1 i
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, lo, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, ho, posAt] <;>
      by_cases h₁ : i < 1 <;> by_cases h₃ : i < 3 <;> by_cases h₂ : i < N-2 <;> simp [hi, h₁, h₂, h₃] <;> omega
  rw [hb]
  simp only [List.mem_range, Nat.zero_testBit, Bool.false_eq_true, false_or, P, mem_filter, mem_Ico]
  exact and_congr_right fun h => (prime_iff _ h.1 h.2).symm

def r (p : ℕ) := (P.filter (fun q => q < p)).card

private lemma rs (p : ℕ) : r (p+1) = r p + if p ∈ P then 1 else 0 := by
  unfold r
  by_cases hp : p ∈ P
  · have h : P.filter (fun q => q < p+1) = insert p (P.filter (fun q => q < p)) := by
      ext q
      simp only [mem_filter, mem_insert, Nat.lt_succ_iff, le_iff_eq_or_lt]
      aesop
    rw [h, card_insert_of_notMem (by simp), ite_eq_left hp]
  · have h : P.filter (fun q => q < p+1) = P.filter (fun q => q < p) := by
      ext q
      simp only [mem_filter, Nat.lt_succ_iff, le_iff_eq_or_lt]
      aesop
    rw [h, ite_eq_right hp, add_zero]

private lemma rank_iff (p : ℕ) (hp : p < N) : ranks.testBit p = true ↔ r p % 2 = 1 := by
  induction p with
  | zero =>
    rw [rank_check, Nat.testBit_and, Nat.testBit_shiftLeft]
    simp [r]
  | succ p ih =>
    have hp' : p < N := by omega
    have hs : (sieve false).testBit p = true ↔ p ∈ P := sieve_iff false p hp'
    rw [rank_check, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_xor,
      lo, Nat.testBit_two_pow_sub_one, rs]
    specialize ih hp'
    simp only [Nat.succ_sub_one, show p + 1 ≥ 1 by omega, hp, decide_true, Bool.true_and,
      Bool.and_true]
    cases h : ranks.testBit p <;> cases h' : (sieve false).testBit p <;>
      simp [h,h'] at ih hs <;> simp [hs] <;> omega

private lemma sieve_all (p : ℕ) : (sieve false).testBit p = true ↔ p ∈ P := by
  by_cases hp : p < N
  · exact sieve_iff false p hp
  have h3 : ¬ p < 3 := by unfold N at hp; omega
  have h7 : Nat.testBit 7 p = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [sieve, Nat.testBit_xor, Nat.testBit_and, lo, Nat.testBit_two_pow_sub_one, hp, h7, P]

private lemma rows_iff (j p : ℕ) (hj : j ≤ 1) :
    (rows j).testBit p = true ↔ p ∈ P ∧ r p % 2 = j := by
  by_cases hp : p < N
  · have hr := rank_iff p hp
    interval_cases j
    · rw [rows, ite_eq_left rfl, strip, sieve_all, hr]
      exact and_congr_right fun _ => by omega
    · rw [rows, ite_eq_right (by decide : (1 : ℕ) ≠ 0), Nat.testBit_and, Bool.and_eq_true, sieve_all, hr]
  · have hn : p ∉ P := by simp [P, hp]
    unfold rows
    split <;> simp only [strip, Nat.testBit_and, Bool.and_eq_true, sieve_all, hn, false_and]

private lemma flip_iff (p d : ℕ) (hp : p ∈ P) :
    (sieve true <<< d).testBit p = true ↔ N+d-p ∈ P := by
  have hlt := (mem_Ico.mp (mem_filter.mp hp).1).2
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, sieve_iff _ _ (by omega)]
  change (p ≥ d ∧ N - (p-d) ∈ P) ↔ _
  by_cases h : p ≥ d
  · rw [and_iff_right h, show N - (p-d) = N+d-p by omega]
  · have hn : ¬ N+d-p < N := by omega
    simp [h, P, hn]

private lemma coeff_eq (j i : ℕ) (hj : j ≤ 1) :
    coeff j i = ∑ p ∈ P, if r p % 2 = j then (if N+6*i-p ∈ P then 1 else 0) else 0 := by
  unfold coeff W
  rw [popcountMasks_eq_bitSum 19 _ (Nat.mod_lt _ (by positivity))]
  unfold bitSum
  symm
  have hsub : P ⊆ range W := by
    intro p hp
    exact mem_range.mpr (lt_trans (mem_Ico.mp (mem_filter.mp hp).1).2 (by decide : N < W))
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · refine sum_congr rfl fun p hp => ?_
    have hp' : p < 2^19 := mem_range.mp (hsub hp)
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and, Bool.and_eq_true, decide_eq_true_eq,
      hp', true_and, rows_iff _ _ hj, flip_iff _ _ hp, hp, ite_and]
  · intro p hp hn
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and, Bool.and_eq_true, rows_iff _ _ hj,
      hn, false_and, and_false, ite_false]

def F (j t : ℕ) :=
  ∑ p ∈ P, if r p % 2 = j then
    ∑ i ∈ (univ : Finset (Fin 16)).filter (fun i => N+6*i.val-p ∈ P), t^i.val
    else 0

private lemma feq (j t : ℕ) (hj : j ≤ 1) :
    F j t = ∑ i ∈ range 16, coeff j i * t^i := by
  unfold F
  simp_rw [coeff_eq _ _ hj, sum_mul]
  rw [sum_comm (s := range 16)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_filter, Fin.sum_univ_eq_sum_range
    (fun i => if N+6*i-p ∈ P then t^i else 0) 16]
  by_cases h : r p % 2 = j <;> simp [h, ite_mul]

private lemma tally_eq (j k : ℕ) :
    tally j k = ∑ i ∈ range k, (coeff j i : ℤ) * (-1)^i := by
  induction k with
  | zero => simp [tally]
  | succ k ih => rw [tally, sum_range_succ, ih]

theorem divides (j t : ℕ) (hj : j ≤ 1) : t+1 ∣ F j t := by
  have ht : tally j 16 = 0 := by
    interval_cases j
    · exact tally_check.1
    · exact tally_check.2
  rw [tally_eq] at ht
  have hm : (t : ZMod (t+1)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ, ZMod.natCast_self]
  rw [feq j t hj, ← ZMod.natCast_eq_zero_iff]
  have hz := congrArg (fun z : ℤ => (z : ZMod (t+1))) ht
  push_cast at hz ⊢
  rw [hm]
  exact hz

end EvalDiv465174

open EvalDiv465174


theorem Conjectures.Cuts.Refute6e30004585bb0db1a0864af2 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k : ℕ := 2 ^ (Nat.log 2 (Nat.log 2 n))
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let S := fun p : ℕ => (Finset.univ : Finset (Fin k)).filter
        (fun i => n+6*i.val-p ∈ P)
      let r := fun p : ℕ => (P.filter (fun q => q < p)).card
      let F := fun j t : ℕ => ∑ p ∈ P, if r p % 2 = j then (∑ i ∈ S p, t^i.val) else 0
      ∃ B : ℕ, 0 < B ∧ B ≤ n^(2*k) ∧ ∀ t : ℕ, Nat.gcd (F 0 t) (F 1 t) ∣ B) := by
  intro h
  specialize h N (by decide) (by exact ⟨232587, rfl⟩)
  have hk : 2 ^ (Nat.log 2 (Nat.log 2 N)) = 16 := by decide +kernel
  rw [hk] at h
  obtain ⟨B, hB, _, hall⟩ := h
  have hd : Nat.gcd (F 0 B) (F 1 B) ∣ B := hall B
  have hbig := dvd_trans (Nat.dvd_gcd (divides 0 B (by decide)) (divides 1 B (by decide))) hd
  exact Nat.not_succ_le_self B (Nat.le_of_dvd hB hbig)
