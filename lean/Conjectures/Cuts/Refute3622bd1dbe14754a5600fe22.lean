import Mathlib
namespace Repair
open Finset
-- Geometric bit patterns and parallel population count adapted from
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

def mark (d : ℕ) : ℕ :=
  let p := mkPat 524288 d
  (p <<< (2 * d)) ||| (p <<< (1139036 % d))

def sweep : ℕ → ℕ → ℕ
  | 0, a => mark a
  | r+1, a => sweep r a ||| sweep r (a + 2 ^ r)

def low (w : ℕ) : ℕ := (1 <<< w) - 1
def invBits (x : ℕ) := low 524288 ^^^ x
def hits := low 524288 &&& invBits (low 5 ||| sweep 10 2 ||| sweep 6 1026)
def heavy :=
  let early := low 267644
  let lefts := mkPat 524288 4 <<< 1
  hits &&& (early ^^^ lefts)

def pc (x : ℕ) := popcountMasks (mkSwarMasks 524288) x

theorem sizes : pc hits = 4238 ∧ pc heavy = 2238 := by
  decide +kernel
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


lemma shifted {i d : ℕ} (hi : i < 524288) (hd : 0 < d) (s : ℕ) :
    (mkPat 524288 d <<< s).testBit i = true ↔ s ≤ i ∧ s % d = i % d := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun h => ?_
  unfold mkPat
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [geom_quot_testBit d _ _ hd, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    and_iff_right (lt_of_le_of_lt (Nat.sub_le i s) (hi.trans (Nat.lt_mul_div_succ _ hd))),
    ← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' h]
  rfl

lemma mark_spec {i d : ℕ} (hi : i < 524288) (hd : 2 ≤ d) :
    (mark d).testBit i = true ↔ (2 * d ≤ i ∧ d ∣ i) ∨ d ∣ 1139036 - i := by
  unfold mark
  rw [Nat.testBit_or, Bool.or_eq_true, shifted hi (by omega : 0 < d),
    shifted hi (by omega : 0 < d), Nat.mod_mod, Nat.mul_mod_left, eq_comm (a := 0),
    ← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' (by omega : i ≤ 1139036)]
  apply or_congr_right
  change (_ ∧ _) ↔ i % d = 1139036 % d
  exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ Nat.mod_le i d, h.symm⟩⟩

lemma sweep_spec (r a i : ℕ) :
    (sweep r a).testBit i = true ↔ ∃ d, a ≤ d ∧ d < a + 2^r ∧ (mark d).testBit i = true := by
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

lemma raw_spec {i : ℕ} (hi : i < 524288) :
    hits.testBit i = true ↔ 5 ≤ i ∧ ∀ d, 2 ≤ d → d < 1090 →
       ¬ ((2 * d ≤ i ∧ d ∣ i) ∨ d ∣ 1139036 - i) := by
  unfold hits invBits
  simp only [Nat.testBit_and, Nat.testBit_xor, low_spec, decide_eq_true hi,
    Bool.true_and, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true,
    Nat.testBit_or, Bool.or_eq_true, decide_eq_true_eq, sweep_spec]
  conv_lhs => norm_num
  simp only [← Bool.not_eq_true]
  constructor
  · intro h
    refine ⟨by omega, fun d hd hd' hm => ?_⟩
    have hbit := (mark_spec hi hd).mpr hm
    by_cases hlt : d < 1026
    · exact h.1.2 d hd hlt hbit
    · exact h.2 d (by omega) hd' hbit
  · rintro ⟨h, hn⟩
    refine ⟨⟨h, fun d hd hd' hbit => hn d hd (by omega) ((mark_spec hi hd).mp hbit)⟩,
      fun d hd hd' hbit => hn d (by omega) hd' ((mark_spec hi (by omega)).mp hbit)⟩

lemma hits_spec {i : ℕ} (hi : i < 524288) :
    hits.testBit i = true ↔ 5 ≤ i ∧ Nat.Prime i ∧ Nat.Prime (1139036 - i) := by
  rw [raw_spec hi]
  have hb : Nat.sqrt 1139036 < 1090 := Nat.sqrt_lt.mpr (by decide)
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩,
      Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩⟩
    · intro d hd hl hdv
      have hsq := Nat.le_sqrt.mp hl
      exact hn d hd (lt_of_le_of_lt (Nat.le_sqrt.mpr (by omega : d * d ≤ 1139036)) hb)
        (.inl ⟨le_trans (Nat.mul_le_mul_right d hd) hsq, hdv⟩)
    · intro d hd hl hdv
      have hsq := Nat.le_sqrt.mp hl
      exact hn d hd (lt_of_le_of_lt (Nat.le_sqrt.mpr (by omega : d * d ≤ 1139036)) hb)
        (.inr hdv)
  · rintro ⟨h, hp, hq⟩
    refine ⟨h, fun d hd hl hm => ?_⟩
    rcases hm with ⟨h2,hdv⟩ | hdv
    · have := hp.eq_one_or_self_of_dvd d hdv
      omega
    · have := hq.eq_one_or_self_of_dvd d hdv
      omega

def pairs := (Icc 5 524288).filter (fun i => Nat.Prime i ∧ Nat.Prime (1139036-i))

lemma pairs_mask : pairs = (range 524288).filter (fun i => hits.testBit i = true) := by
  ext i
  simp only [pairs, mem_filter, mem_Icc, mem_range]
  by_cases hi : i < 524288
  · rw [hits_spec hi]
    have h := hi.le
    tauto
  · have hp : ¬ Nat.Prime 524288 := by norm_num
    constructor
    · rintro ⟨⟨_,hle⟩,h,_⟩
      exact (hp ((show i = 524288 by omega) ▸ h)).elim
    · exact fun h => (hi h.1).elim

def costly (i : ℕ) : Prop := if i < 267644 then i % 4 ≠ 1 else i % 4 = 1
instance (i : ℕ) : Decidable (costly i) := by unfold costly; infer_instance

lemma heavy_spec {i : ℕ} (hi : i < 524288) :
    heavy.testBit i = true ↔ hits.testBit i = true ∧ costly i := by
  unfold heavy costly
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, low_spec]
  have he : (mkPat 524288 4 <<< 1).testBit i = true ↔ i % 4 = 1 := by
    rw [shifted hi (by decide)]
    omega
  by_cases h : i < 267644 <;> simp only [h, ite_true, ite_false, decide_true, decide_false, Bool.true_xor, Bool.false_xor, Bool.not_eq_true', ← Bool.not_eq_true, he]

lemma pc_card (x : ℕ) (hx : x ≤ low 524288) :
    ((range 524288).filter fun i => x.testBit i = true).card = pc x := by
  rw [card_filter]
  have hl : x < 2 ^ (2 ^ 19 : ℕ) := by
    change x < 2 ^ (524288 : ℕ)
    rw [low, Nat.shiftLeft_eq, one_mul] at hx
    exact Nat.lt_of_le_of_lt hx (Nat.sub_lt (pow_pos (by decide) _) (by decide))
  exact (popcountMasks_eq_bitSum 19 x hl).symm

lemma counts : pairs.card = 4238 ∧ (pairs.filter costly).card = 2238 := by
  have hl : hits ≤ low 524288 := Nat.and_le_left
  rw [pairs_mask, pc_card hits hl, filter_filter]
  have he : ((range 524288).filter (fun i => hits.testBit i = true ∧ costly i)) =
      ((range 524288).filter (fun i => heavy.testBit i = true)) := by
    exact filter_congr fun i hi => (heavy_spec (mem_range.mp hi)).symm
  rw [he, pc_card heavy (le_trans Nat.and_le_left hl)]
  exact sizes

def potential (p h : ℕ) : ℤ := if p < 267644 then h else -(h : ℤ)

lemma step (p q a b : ℕ) (hord : p ≤ q ∨ b = 0)
    (h : b = a ∨ (if p % 4 = 1 then b = a + 1 else a = b + 1)) :
    2 * (if costly p then (1 : ℤ) else 0) ≤
      1 + (if b = a then (1 : ℤ) else 0) + (potential p a - potential q b) := by
  unfold costly potential
  by_cases hl : p < 267644 <;> by_cases hr : q < 267644 <;>
    by_cases hm : p % 4 = 1 <;> simp [hl, hr, hm] at h ⊢ <;> split_ifs <;> omega

lemma score (P : Finset ℕ) :
    let L := P.sort (· ≤ ·)
    (∑ i ∈ range P.card, if costly (L.getD i 0) then (1 : ℤ) else 0) =
       ((P.filter costly).card : ℤ) := by
  intro L
  rw [card_filter, Nat.cast_sum]
  have len : L.length = P.card := length_sort _
  have inc : ∀ i j, i < P.card → j < P.card → i < j → L.getD i 0 < L.getD j 0 := by
    intro i j hi hj hij
    have hs : L.Pairwise (· < ·) := (sortedLT_sort P).pairwise
    rw [List.getD_eq_getElem L 0 (by omega), List.getD_eq_getElem L 0 (by omega)]
    exact List.pairwise_iff_getElem.mp hs i j _ _ hij
  refine sum_bij (fun i _ => L.getD i 0) ?_ ?_ ?_ ?_
  · intro i hi
    have h := mem_range.mp hi
    rw [List.getD_eq_getElem L 0 (by omega)]
    exact (mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  · intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((inc i j (mem_range.mp hi) (mem_range.mp hj) h).ne he).elim
    · exact h
    · exact ((inc j i (mem_range.mp hj) (mem_range.mp hi) h).ne he.symm).elim
  · intro p hp
    have hp' : p ∈ L := (mem_sort _).mpr hp
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp'
    exact ⟨i, mem_range.mpr (by omega), (List.getD_eq_getElem L 0 hi).trans he⟩
  · intro i _
    simp

lemma bound (P : Finset ℕ) (f : ℕ → ℕ) (h0 : f 0 = 0) (hn : f P.card = 0)
    (hs : ∀ i : ℕ, i < P.card → f (i+1) ≤ 20 ∧
      (f (i+1) = f i ∨ (if (P.sort (· ≤ ·)).getD i 0 % 4 = 1
        then f (i+1) = f i + 1 else f i = f (i+1) + 1))) :
    2 * (P.filter costly).card ≤ P.card +
      ((range P.card).filter (fun i => f (i+1) = f i)).card := by
  let L := P.sort (· ≤ ·)
  let v := fun i => potential (L.getD i 0) (f i)
  have len : L.length = P.card := length_sort _
  have hstep : ∀ i ∈ range P.card,
      2 * (if costly (L.getD i 0) then (1 : ℤ) else 0) ≤
        1 + (if f (i+1) = f i then (1 : ℤ) else 0) + (v i - v (i+1)) := by
    intro i hi
    have h := mem_range.mp hi
    apply step _ _ _ _ _ (hs i h).2
    by_cases he : i + 1 = P.card
    · exact .inr (he.symm ▸ hn)
    left
    rw [List.getD_eq_getElem L 0 (by omega), List.getD_eq_getElem L 0 (by omega)]
    exact List.pairwise_iff_getElem.mp (pairwise_sort P (· ≤ ·)) _ _ _ _ (by omega)
  have hsum := sum_le_sum hstep
  have hv₀ : v 0 = 0 := by simp [v, h0, potential]
  have hv₁ : v P.card = 0 := by simp [v, hn, potential]
  rw [← mul_sum, score P, sum_add_distrib, sum_range_sub', hv₀, hv₁,
    sum_add_distrib] at hsum
  simp [sum_const, card_range] at hsum
  exact_mod_cast hsum
end Repair

theorem Conjectures.Cuts.Refute3622bd1dbe14754a5600fe22 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 5 (N/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
        let L := P.sort (· ≤ ·)
        ∃ f : ℕ → ℕ, f 0 = 0 ∧ f P.card = 0 ∧
          (∀ i : ℕ, i < P.card → f (i+1) ≤ k ∧
            (f (i+1) = f i ∨
             (if L.getD i 0 % 4 = 1 then f (i+1) = f i + 1 else f i = f (i+1) + 1))) ∧
          k * ((Finset.range P.card).filter (fun i => f (i+1) = f i)).card < P.card) := by
  intro h
  obtain ⟨f, h0, hn, hs, hc⟩ := h 20 le_rfl 1139036 (by decide) (by decide)
    ⟨569518, by decide⟩
  have hb := Repair.bound Repair.pairs f h0 hn hs
  change 20 * ((Finset.range Repair.pairs.card).filter
    (fun i => f (i+1) = f i)).card < Repair.pairs.card at hc
  obtain ⟨hsize, hcost⟩ := Repair.counts
  omega
