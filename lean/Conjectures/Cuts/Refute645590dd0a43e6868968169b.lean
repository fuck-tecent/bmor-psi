import Mathlib

namespace FastSieve19
open Finset

theorem maskBits (p m i : ℕ) (hp : 0 < p) (hi : i < p * m) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = true ↔ p ∣ i := by
  have hp' : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have step : (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
        2 ^ p * ((2 ^ (p * m) - 1) / (2 ^ p - 1)) + 1 := by
      obtain ⟨q, hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p m)
      have hk : 2 ^ (p * m) = (2 ^ p - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (p * (m + 1)) - 1 = (2 ^ p - 1) * (2 ^ p * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ p - 1 := by omega
      rw [he, hq, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
    rw [step, Nat.testBit_two_pow_mul_add _ hp']
    split
    · rename_i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      exact (ih (i - p) (by omega)).trans (Nat.dvd_sub_iff_left (by omega) (dvd_refl p))

def strike (b p : ℕ) : ℕ :=
  (((1 <<< (p * ((b - p * p) / p + 1))) - 1) / ((1 <<< p) - 1)) <<< (p * p)

theorem strike_spec (b p i : ℕ) (hp : 0 < p) (hi : i < b) :
    (strike b p).testBit i = true ↔ p ≤ i.sqrt ∧ p ∣ i := by
  unfold strike
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.le_sqrt]
  refine and_congr_right fun hi' => ?_
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [maskBits _ _ _ hp (lt_of_le_of_lt (Nat.sub_le_sub_right hi.le _) (Nat.lt_mul_div_succ _ hp)),
      Nat.dvd_sub_iff_left hi' (dvd_mul_right p p)]

def composites (b : ℕ) : ℕ → ℕ
  | 0 => 3
  | n + 1 =>
    let c := composites b n
    if (composites 800 n).testBit (n + 2) then c else c ||| strike b (n + 2)

theorem composites_spec (b i n : ℕ) (hi : i < b) (hn : n ≤ 750) :
    (composites b n).testBit i = true ↔
      i < 2 ∨ ∃ p, p ≤ n + 1 ∧ p ≤ i.sqrt ∧ p ∣ i ∧ 2 ≤ p := by
  induction n generalizing i b with
  | zero =>
    have hthree : (3 : ℕ) = 2 ^ 2 - 1 := by decide
    rw [composites, hthree, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨p, hp, _, _, h⟩; omega)⟩
  | succ n ih =>
    rw [composites]
    split
    · rename_i h
      rw [ih b i hi (by omega)]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨p, hp, hw⟩
        exact ⟨p, by omega, hw⟩
      · rintro ⟨p, hp, hle, hd, hp2⟩
        rcases lt_or_eq_of_le hp with hp | rfl
        · exact ⟨p, by omega, hle, hd, hp2⟩
        obtain hbad | ⟨q, hq, hqle, hqd, hq2⟩ := (ih 800 (n + 2) (by omega) (by omega)).mp h
        · omega
        · exact ⟨q, hq, (hqle.trans (Nat.sqrt_le_self _)).trans hle, dvd_trans hqd hd, hq2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, ih b i hi (by omega), strike_spec b _ i (by omega) hi]
      constructor
      · rintro ((h | ⟨p, hp, h⟩) | ⟨hs, hd⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, by omega, h⟩
        · exact Or.inr ⟨n + 2, le_rfl, hs, hd, by omega⟩
      · rintro (h | ⟨p, hp, hs, hd, hp2⟩)
        · exact Or.inl (Or.inl h)
        rcases lt_or_eq_of_le hp with hp | rfl
        · exact Or.inl (Or.inr ⟨p, by omega, hs, hd, hp2⟩)
        · exact Or.inr ⟨hs, hd⟩

def bits : ℕ :=
  ((1 <<< 524288) - 1) ^^^ (HMod.hMod (composites 524288 730) (1 <<< 524288))

theorem is_prime (i : ℕ) (hi : i < 524288) : bits.testBit i = true ↔ Nat.Prime i := by
  simp only [bits, Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, Bool.true_xor, Bool.not_eq_true']
  rw [← Bool.not_eq_true, composites_spec 524288 i 730 hi (by decide), Nat.prime_def_le_sqrt]
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hlt => h (Or.inl hlt), ?_⟩
    intro m hm hmi hd
    have hs : i.sqrt < 730 := Nat.sqrt_lt.mpr (by omega)
    exact h (Or.inr ⟨m, by omega, hmi, hd, hm⟩)
  · rintro ⟨hi', h⟩ (hl | ⟨p, _, hle, hd, hp⟩)
    · omega
    · exact h p hp hle hd

def tile (w m d : ℕ) := (((1 <<< (w * m)) - 1) / ((1 <<< w) - 1)) * d

theorem tile_succ (w m d : ℕ) (hp : 0 < w) :
    tile w (m + 1) d = 2 ^ w * tile w m d + d := by
  have hp' : 1 < 2 ^ w := Nat.one_lt_two_pow hp.ne'
  unfold tile
  simp only [Nat.one_shiftLeft]
  have step : (2 ^ (w * (m + 1)) - 1) / (2 ^ w - 1) =
        2 ^ w * ((2 ^ (w * m) - 1) / (2 ^ w - 1)) + 1 := by
    obtain ⟨q, hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right w m)
    have hk : 2 ^ (w * m) = (2 ^ w - 1) * q + 1 := by
      rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
    have he : 2 ^ (w * (m + 1)) - 1 = (2 ^ w - 1) * (2 ^ w * q + 1) := by
      rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
      ring
    have hpos : 0 < 2 ^ w - 1 := by omega
    rw [he, hq, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
  rw [step]
  ring

theorem tile_bit (w m d j i : ℕ) (hi : i < w) (hj : j < m) (hd : d < 2 ^ w) :
    (tile w m d).testBit (w * j + i) = d.testBit i := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [tile_succ _ _ _ (by omega), Nat.testBit_two_pow_mul_add _ hd]
    cases j with
    | zero => simp [hi]
    | succ j =>
      rw [Nat.mul_succ, ite_eq_right (by omega), show w * j + w + i - w = w * j + i by omega]
      exact ih j (by omega)

def rev : ℕ → ℕ
  | 0 => bits
  | k + 1 =>
    let s := 2 ^ k
    let low := tile (2 * s) (2 ^ (18 - k)) ((1 <<< s) - 1)
    let a := rev k
    ((a <<< s) ^^^ ((a <<< s) &&& low)) ||| ((a >>> s) &&& low)

theorem rev_bit (k j i : ℕ) (hk : k ≤ 19) (hj : j < 2 ^ (19 - k)) (hi : i < 2 ^ k) :
    (rev k).testBit (2 ^ k * j + i) = bits.testBit (2 ^ k * j + (2 ^ k - 1 - i)) := by
  induction k generalizing j i with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    rfl
  | succ k ih =>
    rw [show 19 - k = 18 - k + 1 by omega, pow_succ] at ih
    rw [show 19 - (k + 1) = 18 - k by omega] at hj
    rw [pow_succ'] at hi ⊢
    rw [Nat.mul_assoc]
    rw [rev]
    let s := 2 ^ k
    have hlt : 2 ^ s - 1 < 2 ^ (2 * s) := by
      have := Nat.two_pow_pos s
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s ≤ 2 * s by omega)
      omega
    have he := tile_bit (2 * s) (2 ^ (18 - k)) (2 ^ s - 1) j i hi hj hlt
    rw [Nat.testBit_two_pow_sub_one, Nat.mul_assoc] at he
    dsimp [s] at he
    simp only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, he]
    by_cases hl : i < 2 ^ k
    · rw [decide_eq_true hl, Bool.and_true, Bool.xor_self, Bool.false_or,
          Bool.and_true, Nat.testBit_shiftRight]
      rw [show 2 ^ k + (2 * (2 ^ k * j) + i) = 2 ^ k * (2 * j + 1) + i by ring,
          ih (2 * j + 1) i (by omega) (by omega) hl, Nat.mul_add, Nat.mul_one, mul_left_comm]
      congr 1
      omega
    · rw [decide_eq_false hl, Bool.and_false, Bool.xor_false, Bool.and_false, Bool.or_false,
          Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
      rw [show 2 * (2 ^ k * j) + i - 2 ^ k = 2 ^ k * (2 * j) + (i - 2 ^ k) by rw [mul_left_comm]; omega,
          ih (2 * j) (i - 2 ^ k) (by omega) (by omega) (by omega), mul_left_comm]
      congr 1
      omega

theorem rev19_bit (i : ℕ) (hi : i < 524288) :
    (rev 19).testBit i = bits.testBit (524287 - i) := by
  simpa using rev_bit 19 0 i (le_refl 19) (by decide) (by simpa using hi)

end FastSieve19


namespace TwoAtomRefute

private def N : ℕ := 262762

-- Exact prime bitmask for P = [5, N) cap Prime
private def pMask : ℕ := (FastSieve19.bits % (1 <<< N)) &&& (((1 <<< N) - 1) ^^^ 31)

-- Exact reflected bitmask for Q = {N - p : p in P}
-- Note: x in Q <-> 1 <= x <= N - 5 and Prime (N - x)
private def qMask : ℕ := ((FastSieve19.rev 19 >>> (524287 - N)) % (1 <<< (N - 4))) &&& (((1 <<< (N - 4)) - 1) ^^^ 1)

private def goldMask : ℕ := pMask &&& qMask

private lemma pMask_testBit (x : ℕ) :
    pMask.testBit x = true ↔ x ∈ (Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p) := by
  unfold pMask
  rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
  by_cases hlt : x < N
  · simp only [hlt, true_and]
    have hlt5 : x < 524288 := by unfold N at hlt; omega
    have hmask : ((2 ^ N - 1) ^^^ 31).testBit x = decide (5 ≤ x) := by
      rw [Nat.testBit_xor]
      have h1 : (2 ^ N - 1).testBit x = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
      rw [h1]
      have h31 : (31 : ℕ).testBit x = decide (x < 5) := by
        have : (31 : ℕ) = 2 ^ 5 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]
      rw [h31]
      by_cases hx5 : x < 5
      · simp [hx5, show ¬ (5 ≤ x) by omega]
      · simp [hx5, show 5 ≤ x by omega]
    rw [hmask, decide_eq_true_eq, FastSieve19.is_prime x hlt5]
    tauto
  · simp [hlt]

private lemma qMask_testBit (x : ℕ) :
    qMask.testBit x = true ↔
      x ∈ ((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).image (fun p => N - p) := by
  unfold qMask
  rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  by_cases hlt : x < N - 4
  · simp only [hlt, true_and]
    have hmask : ((2 ^ (N - 4) - 1) ^^^ 1).testBit x = decide (1 ≤ x) := by
      rw [Nat.testBit_xor]
      have h1 : (2 ^ (N - 4) - 1).testBit x = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
      rw [h1]
      have h1' : (1 : ℕ).testBit x = decide (x < 1) := by
        cases x with
        | zero => decide
        | succ k =>
          simp only [show ¬ (k + 1 < 1) by omega, decide_false]
          exact Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (by omega))
      rw [h1']
      by_cases hx1 : x < 1
      · simp [hx1, show ¬ (1 ≤ x) by omega]
      · simp [hx1, show 1 ≤ x by omega]
    rw [hmask, decide_eq_true_eq, Nat.testBit_shiftRight]
    have hlt5 : 524287 - N + x < 524288 := by unfold N at *; omega
    rw [FastSieve19.rev19_bit (524287 - N + x) hlt5]
    have heq : 524287 - (524287 - N + x) = N - x := by unfold N at *; omega
    rw [heq, FastSieve19.is_prime (N - x) (by unfold N at *; omega)]
    constructor
    · rintro ⟨hp, h1⟩
      exact ⟨N - x, ⟨by unfold N at *; omega, by unfold N at *; omega, hp⟩, by unfold N at *; omega⟩
    · rintro ⟨p, ⟨hpn, hp5, hpp⟩, rfl⟩
      have heq2 : N - (N - p) = p := by omega
      rw [heq2]
      exact ⟨hpp, by omega⟩
  · constructor
    · rintro ⟨⟨hfalse, _⟩, _⟩; exact absurd hfalse hlt
    · rintro ⟨p, ⟨hpn, hp5, _⟩, rfl⟩; unfold N at *; omega

-- Check whether a bin j for width h has cell P j == cell Q j with exactly 2 elements!
-- Wait: we only need a SOUND check `binNotGood h j = true` -> NOT (cell P j = cell Q j ∧ card = 2)!
-- Notice: if maskP ≠ maskQ, then cell P j ≠ cell Q j!
-- If maskP = maskQ, then count bits of maskP: if ≠ 2, then card ≠ 2!
private def countBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => (if m % 2 = 1 then 1 else 0) + countBits fuel (m / 2)

private lemma countBits_eq_card (fuel base m : ℕ) (hm : m < 2 ^ fuel) :
    countBits fuel m = ((Finset.range fuel).filter (fun i => m.testBit i = true)).card := by
  induction fuel generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this; simp [countBits]
  | succ fuel ih =>
    have hdiv : m / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    unfold countBits
    rw [ih (m / 2) hdiv]
    have hsplit : (Finset.range (fuel + 1)).filter (fun i => m.testBit i = true) =
        (if m % 2 = 1 then {0} else ∅) ∪
        ((Finset.range fuel).filter (fun i => (m / 2).testBit i = true)).image (· + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases i with
      | zero =>
        simp only [Nat.testBit_zero, decide_eq_true_eq, Nat.zero_lt_succ, true_and]
        split_ifs with h1
        · simp [h1]
        · simp [h1]
      | succ i' =>
        have htb : m.testBit (i' + 1) = (m / 2).testBit i' := by
          rw [← Nat.shiftRight_one, Nat.testBit_shiftRight, Nat.add_comm]
        rw [htb]
        split_ifs <;> simp
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun a b hab => by omega)]
      split_ifs <;> simp
    · split_ifs
      · simp
      · simp

private def binMask (fullMask h j : ℕ) : ℕ :=
  (fullMask >>> (j * h)) % (1 <<< h)

private def isGoodBinBool (h j : ℕ) : Bool :=
  let mP := binMask pMask h j
  let mQ := binMask qMask h j
  decide (mP = mQ) && decide (countBits h mP = 2)

private lemma binMask_testBit (fullMask h j r : ℕ) (hr : r < h) :
    (binMask fullMask h j).testBit r = fullMask.testBit (j * h + r) := by
  unfold binMask
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
    Nat.testBit_shiftRight]

private lemma isGoodBinBool_of_good (h j : ℕ) (hh : 0 < h)
    (heq : ((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).filter (fun p => p / h = j) =
           (((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).image (fun p => N - p)).filter (fun p => p / h = j))
    (hcard : (((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).filter (fun p => p / h = j)).card = 2) :
    isGoodBinBool h j = true := by
  unfold isGoodBinBool
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hmP_lt : binMask pMask h j < 2 ^ h := by
    unfold binMask; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_lt _ (by positivity)
  have hmQ_lt : binMask qMask h j < 2 ^ h := by
    unfold binMask; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_lt _ (by positivity)
  have hmask_eq : binMask pMask h j = binMask qMask h j := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < h
    · rw [binMask_testBit pMask h j r hr, binMask_testBit qMask h j r hr]
      have hdiv : (j * h + r) / h = j := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt hr, Nat.zero_add]
      have hmemP : pMask.testBit (j * h + r) = true ↔
          (j * h + r) ∈ ((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).filter (fun p => p / h = j) := by
        rw [Finset.mem_filter, pMask_testBit]; simp [hdiv]
      have hmemQ : qMask.testBit (j * h + r) = true ↔
          (j * h + r) ∈ (((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).image (fun p => N - p)).filter (fun p => p / h = j) := by
        rw [Finset.mem_filter, qMask_testBit]; simp [hdiv]
      rw [Bool.eq_iff_iff, hmemP, hmemQ, heq]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hmP_lt (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hmQ_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
  refine ⟨hmask_eq, ?_⟩
  rw [countBits_eq_card h 0 (binMask pMask h j) hmP_lt]
  rw [← hcard]
  refine Finset.card_bij (fun r _ => j * h + r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    rw [binMask_testBit pMask h j r hr.1, pMask_testBit] at hr
    have hdiv : (j * h + r) / h = j := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt hr.1, Nat.zero_add]
    exact ⟨by simpa [Finset.mem_filter, Finset.mem_range] using hr.2, hdiv⟩
  · intro r1 _ r2 _ heq'; omega
  · intro p hp
    simp only [Finset.mem_filter] at hp
    refine ⟨p % h, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have hrm : p % h < h := Nat.mod_lt p hh
      have hrec : j * h + p % h = p := by
        have := Nat.div_add_mod p h
        rw [hp.2, Nat.mul_comm] at this
        exact this
      refine ⟨hrm, ?_⟩
      rw [binMask_testBit pMask h j (p % h) hrm, hrec, pMask_testBit]
      exact Finset.mem_filter.mpr hp.1
    · have := Nat.div_add_mod p h
      rw [hp.2, Nat.mul_comm] at this
      exact this

private def badTable : List (ℕ × ℕ × ℕ) := [(21, 4948, 999999), (23, 7910, 9850), (24, 6618, 7332), (25, 6353, 9062), (26, 1903, 9618), (27, 469, 999999), (28, 3711, 8931), (30, 422, 5294), (31, 3352, 999999), (32, 3247, 999999), (33, 999999, 999999), (34, 3056, 7371), (35, 999999, 999999), (36, 999999, 999999)]

private def checkLeaf (a : ℕ) : Bool :=
  if (goldMask >>> (a + 1)) % (1 <<< 35) = 0 then true
  else
    badTable.all (fun e =>
      let h := e.1
      let b0 := e.2.1
      let b1 := e.2.2
      let j := a / h
      decide (j = b0) || decide (j = b1) || !isGoodBinBool h j)

private def checkMask : ℕ → ℕ → ℕ → Bool
  | 0, lo, m => if m = 0 then true else checkLeaf lo
  | dep + 1, lo, m =>
    if m = 0 then true
    else
      let half := 1 <<< dep
      let mLo := m % (1 <<< half)
      let mHi := m >>> half
      checkMask dep lo mLo && checkMask dep (lo + half) mHi

private lemma checkMask_sound (dep lo m : ℕ) (h : checkMask dep lo m = true) :
    ∀ x, lo ≤ x → x < lo + (1 <<< dep) → m.testBit (x - lo) = true → checkLeaf x = true := by
  induction dep generalizing lo m with
  | zero =>
    intro x hx1 hx2 hbit
    have hx : x = lo := by
      have : (1 <<< 0 : ℕ) = 1 := rfl
      omega
    subst hx
    simp only [checkMask] at h
    by_cases hm0 : m = 0
    · subst hm0; simp at hbit
    · simp [hm0] at h; exact h
  | succ dep ih =>
    intro x hx1 hx2 hbit
    simp only [checkMask] at h
    by_cases hm0 : m = 0
    · subst hm0; simp at hbit
    · simp only [hm0, ↓reduceIte, Bool.and_eq_true] at h
      have hpow : (1 <<< (dep + 1) : ℕ) = (1 <<< dep) + (1 <<< dep) := by
        simp [Nat.shiftLeft_eq]; ring
      by_cases hside : x < lo + (1 <<< dep)
      · apply ih lo (m % (1 <<< (1 <<< dep))) h.1 x hx1 hside
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]
        have hlt : x - lo < (1 <<< dep) := by omega
        simp [hlt, hbit]
      · apply ih (lo + (1 <<< dep)) (m >>> (1 <<< dep)) h.2 x (by omega) (by omega)
        rw [Nat.testBit_shiftRight]
        have heq : (1 <<< dep) + (x - (lo + (1 <<< dep))) = x - lo := by omega
        rw [heq]
        exact hbit

private lemma all_checked : checkMask 19 0 goldMask = true := by
  decide +kernel

private lemma two_atoms_eq (A D : Finset ℕ) (hA : A.card = 2) (hD : D.card = 2)
    (hs1 : (∑ x ∈ A, x) = ∑ x ∈ D, x) (hs2 : (∑ x ∈ A, x ^ 2) = ∑ x ∈ D, x ^ 2) :
    A = D := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hD
  rw [Finset.sum_pair hab, Finset.sum_pair hcd] at hs1 hs2
  have hmul : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
    have h1 : (a : ℤ) + b = c + d := by exact_mod_cast hs1
    have h2 : (a : ℤ) ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by exact_mod_cast hs2
    nlinarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · have hac : a = c := by omega
    subst hac
    have hbd : b = d := by omega
    subst hbd
    rfl
  · have had : a = d := by omega
    subst had
    have hbc : b = c := by omega
    subst hbc
    exact Finset.pair_comm a b

private lemma not_good_of_in_badTable (e : ℕ × ℕ × ℕ) (he : e ∈ badTable)
    (hh1 : 18 ≤ e.1) (hh2 : e.1 ≤ 36) :
    ¬ ∃ J : Finset ℕ, 3 ≤ J.card ∧ ∀ j ∈ J,
      let P := (Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let Q := P.image (fun p => N - p)
      let A := P.filter (fun p => p / e.1 = j)
      let D := Q.filter (fun p => p / e.1 = j)
      A.card = 2 ∧ D.card = 2 ∧ (∑ x ∈ A, x) = (∑ x ∈ D, x) ∧ (∑ x ∈ A, x ^ 2) = ∑ x ∈ D, x ^ 2 := by
  rintro ⟨J, hJcard, hJ⟩
  have hJsub : J ⊆ {e.2.1, e.2.2} := by
    intro j hj
    obtain ⟨hAcard, hDcard, hs1, hs2⟩ := hJ j hj
    have hAD := two_atoms_eq _ _ hAcard hDcard hs1 hs2
    have hgood : isGoodBinBool e.1 j = true := isGoodBinBool_of_good e.1 j (by omega) hAD hAcard
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hAcard
    -- Pick smaller of a, b as x, larger as y!
    have hx_lt_y : ∃ x y : ℕ, x < y ∧
        x ∈ ((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).filter (fun p => p / e.1 = j) ∧
        y ∈ ((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).filter (fun p => p / e.1 = j) := by
      have ha : a ∈ ((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).filter (fun p => p / e.1 = j) := by
        rw [hpair]; simp
      have hb : b ∈ ((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).filter (fun p => p / e.1 = j) := by
        rw [hpair]; simp
      by_cases hlt : a < b
      · exact ⟨a, b, hlt, ha, hb⟩
      · exact ⟨b, a, by omega, hb, ha⟩
    obtain ⟨x, y, hxy, hxA, hyA⟩ := hx_lt_y
    have hxD : x ∈ (((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).image (fun p => N - p)).filter (fun p => p / e.1 = j) := by
      rw [← hAD]; exact hxA
    have hyD : y ∈ (((Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)).image (fun p => N - p)).filter (fun p => p / e.1 = j) := by
      rw [← hAD]; exact hyA
    have hgx : goldMask.testBit x = true := by
      unfold goldMask; rw [Nat.testBit_and]
      rw [(pMask_testBit x).mpr (Finset.mem_filter.mp hxA).1, (qMask_testBit x).mpr (Finset.mem_filter.mp hxD).1]; rfl
    have hgy : goldMask.testBit y = true := by
      unfold goldMask; rw [Nat.testBit_and]
      rw [(pMask_testBit y).mpr (Finset.mem_filter.mp hyA).1, (qMask_testBit y).mpr (Finset.mem_filter.mp hyD).1]; rfl
    have hxN : x < 524288 := by
      have := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxA).1).1)
      unfold N at this; omega
    have hleaf : checkLeaf x = true :=
      checkMask_sound 19 0 goldMask all_checked x (Nat.zero_le _) (by show x < 0 + 524288; omega) (by simpa using hgx)
    have hxdiv : x / e.1 = j := (Finset.mem_filter.mp hxA).2
    have hydiv : y / e.1 = j := (Finset.mem_filter.mp hyA).2
    have hdiff : y - (x + 1) < 35 := by
      have h1 : x / e.1 * e.1 ≤ x := Nat.div_mul_le_self x e.1
      have h2 : y < (y / e.1 + 1) * e.1 := by
        have := Nat.lt_div_mul_add (a := y) (show 0 < e.1 by omega)
        linarith
      rw [hxdiv] at h1; rw [hydiv] at h2
      have h3 : (j + 1) * e.1 = j * e.1 + e.1 := by ring
      omega
    have hne0 : (goldMask >>> (x + 1)) % (1 <<< 35) ≠ 0 := by
      intro h0
      have htb : ((goldMask >>> (x + 1)) % (1 <<< 35)).testBit (y - (x + 1)) = false := by
        rw [h0]; simp
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, decide_eq_true hdiff, Bool.true_and,
          Nat.testBit_shiftRight, show x + 1 + (y - (x + 1)) = y by omega, hgy] at htb
      exact Bool.noConfusion htb
    unfold checkLeaf at hleaf
    simp only [hne0, ↓reduceIte, List.all_eq_true] at hleaf
    have hres := hleaf e he
    simp only [hxdiv, hgood, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hres
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hres
  have hle : J.card ≤ ({e.2.1, e.2.2} : Finset ℕ).card := Finset.card_le_card hJsub
  have h2 : ({e.2.1, e.2.2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

end TwoAtomRefute

theorem Conjectures.Cuts.Refute645590dd0a43e6868968169b : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let Q := P.image (fun p => n-p)
      let good := fun h : ℕ =>
        let cell := fun (S : Finset ℕ) (j : ℕ) => S.filter (fun p => p/h = j)
        ∃ J : Finset ℕ, 3 ≤ J.card ∧ ∀ j ∈ J,
          let A := cell P j
          let D := cell Q j
          A.card = 2 ∧ D.card = 2 ∧ (∑ x ∈ A, x) = (∑ x ∈ D, x) ∧
          (∑ x ∈ A, x^2) = ∑ x ∈ D, x^2
      ∃ H : Finset ℕ, H ⊆ Finset.Icc k (2*k) ∧ k+1 ≤ 3*H.card ∧ ∀ h ∈ H, good h) := by
  intro h
  have h1 := h TwoAtomRefute.N (by unfold TwoAtomRefute.N; omega)
    ⟨131381, by unfold TwoAtomRefute.N; norm_num⟩
  have hk : Nat.log 2 TwoAtomRefute.N = 18 := by decide
  dsimp only at h1
  rw [hk] at h1
  obtain ⟨H, hHsub, hHcard, hHgood⟩ := h1
  have hsub5 : H ⊆ {18, 19, 20, 22, 29} := by
    intro x hx
    have hmem : x ∈ Finset.Icc 18 36 := hHsub hx
    rw [Finset.mem_Icc] at hmem
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hex : ∃ e ∈ TwoAtomRefute.badTable, e.1 = x := by
      have : ∀ y, 18 ≤ y → y ≤ 36 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 22 → y ≠ 29 →
          ∃ e ∈ TwoAtomRefute.badTable, e.1 = y := by decide
      exact this x hmem.1 hmem.2 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2
    obtain ⟨e, he, rfl⟩ := hex
    exact TwoAtomRefute.not_good_of_in_badTable e he hmem.1 hmem.2 (hHgood e.1 hx)
  have hle5 : H.card ≤ ({18, 19, 20, 22, 29} : Finset ℕ).card := Finset.card_le_card hsub5
  have h5 : ({18, 19, 20, 22, 29} : Finset ℕ).card = 5 := by decide
  omega
