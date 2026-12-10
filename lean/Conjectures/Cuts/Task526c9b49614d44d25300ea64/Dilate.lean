import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges

noncomputable section

namespace Ap2PowDilate
open Finset Ap2PowWords Ap2PowMomentLaw

/-- Zero-division bottom-up bit-doubling expansion from width `w0` to `w1` for `2^d` lanes. -/
def expandPow2 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w0, w1, x =>
    let r := expandPow2 d (2 * w0) (2 * w1) x
    let rep := repetitions (2 * w1) d
    let mk := (rep <<< w0) - rep
    (r &&& mk) + (((r >>> w0) &&& mk) <<< w1)

theorem expandPow2_eq (d w0 w1 : ℕ) (hw1 : 0 < w1) (hw : w0 ≤ w1) (f : ℕ → ℕ) (fit : Fits w0 (2 ^ d) f) :
    expandPow2 d w0 w1 (packed w0 (2 ^ d) f) = packed w1 (2 ^ d) f := by
  induction d generalizing w0 w1 f with
  | zero => simp [expandPow2, packed, word]
  | succ d ih =>
    let n := 2 ^ d
    let pair := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w0
    have sz : 2 ^ (d + 1) = 2 * n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2 * i) < 2 ^ w0 := fit _ (sz ▸ (by omega : 2 * i < 2 * n))
    have up (i : ℕ) (hi : i < n) : f (2 * i + 1) < 2 ^ w0 := fit _ (sz ▸ (by omega : 2 * i + 1 < 2 * n))
    have pairsFit : Fits (2 * w0) n pair := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
    have inH : Fits (2 * w1) n pair := fun i hi =>
      (pairsFit i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have lowest (i : ℕ) (hi : i < n) : (pair i >>> 0) % 2 ^ w0 = f (2 * i) := (read_pair le_rfl (lo i hi) (up i hi)).1
    have highest (i : ℕ) (hi : i < n) : (pair i >>> w0) % 2 ^ w0 = f (2 * i + 1) := (read_pair le_rfl (lo i hi) (up i hi)).2
    have hmk : (repetitions (2 * w1) d <<< w0) - repetitions (2 * w1) d = mask (2 * w1) n w0 := by
      rw [Nat.shiftLeft_eq, show repetitions (2 * w1) d * 2 ^ w0 - repetitions (2 * w1) d =
        repetitions (2 * w1) d * (2 ^ w0 - 1) from by rw [Nat.mul_sub, Nat.mul_one],
        repetitions_ok (2 * w1) d (by omega), mask, Nat.one_shiftLeft]
    rw [sz, pairs w0 n f, expandPow2]
    rw [ih (2 * w0) (2 * w1) (by omega) (by omega) pair pairsFit, hmk]
    have h0 := Ap2PowMomentLaw.slice_eq (by omega : 0 < 2 * w1) 0 w0 pair inH (by omega)
    have h1 := Ap2PowMomentLaw.slice_eq (by omega : 0 < 2 * w1) w0 w0 pair inH (by omega)
    simp only [Ap2PowMomentLaw.slice, Nat.shiftRight_zero] at h0 h1
    dsimp only [n] at h0 h1 ⊢
    rw [h0, h1, Nat.shiftLeft_eq, pack_scale, pack_add, pairs w1 n f]
    apply sum_congr rfl
    intro i hi
    dsimp only
    have hlow := lowest i (mem_range.mp hi)
    rw [Nat.shiftRight_zero] at hlow
    rw [hlow, highest i (mem_range.mp hi)]

theorem expandPow2_n {d w0 w1 n : ℕ} (hw1 : 0 < w1) (hw : w0 ≤ w1) (hn : n ≤ 2 ^ d)
    (f : ℕ → ℕ) (fit : Fits w0 n f) :
    expandPow2 d w0 w1 (packed w0 n f) = packed w1 n f := by
  rw [← padded w0 n (2 ^ d) f hn, expandPow2_eq d w0 w1 hw1 hw _ (fits_pad fit), padded w1 n _ f hn]

def expandTwo (d1 d0 w0 w1 x : ℕ) : ℕ :=
  let cut := w0 * (1 <<< d1)
  let hi := x >>> cut
  let lo := x - (hi <<< cut)
  expandPow2 d1 w0 w1 lo + ((expandPow2 d0 w0 w1 hi) <<< (w1 * (1 <<< d1)))

theorem expandTwo_eq (d1 d0 w0 w1 : ℕ) (hw1 : 0 < w1) (hw : w0 ≤ w1) (f : ℕ → ℕ)
    (fit : Fits w0 (2 ^ d1 + 2 ^ d0) f) :
    expandTwo d1 d0 w0 w1 (packed w0 (2 ^ d1 + 2 ^ d0) f) = packed w1 (2 ^ d1 + 2 ^ d0) f := by
  have f1 : Fits w0 (2 ^ d1) f := fun i hi => fit i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  have f2 : Fits w0 (2 ^ d0) (fun j => f (2 ^ d1 + j)) := fun j hj => fit (2 ^ d1 + j) (Nat.add_lt_add_left hj _)
  have hsp1 := Ap2PowWords.split (2 ^ w0) (2 ^ d1) (2 ^ d0) f
  have hlow : word (2 ^ w0) (2 ^ d1) f < 2 ^ (w0 * 2 ^ d1) := packed_lt w0 (2 ^ d1) f f1
  have hhi : (packed w0 (2 ^ d1 + 2 ^ d0) f) >>> (w0 * (1 <<< d1)) =
      packed w0 (2 ^ d0) (fun j => f (2 ^ d1 + j)) := by
    rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]
    change word (2 ^ w0) (2 ^ d1 + 2 ^ d0) f / 2 ^ (w0 * 2 ^ d1) = _
    rw [hsp1, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w0)),
      Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
  have hlo : packed w0 (2 ^ d1 + 2 ^ d0) f - ((packed w0 (2 ^ d1 + 2 ^ d0) f >>> (w0 * (1 <<< d1))) <<< (w0 * (1 <<< d1))) =
      packed w0 (2 ^ d1) f := by
    rw [hhi, Nat.one_shiftLeft, Nat.shiftLeft_eq]
    change word (2 ^ w0) (2 ^ d1 + 2 ^ d0) f - _ * 2 ^ (w0 * 2 ^ d1) = _
    rw [hsp1, pow_mul, Nat.mul_comm _ ((2 ^ w0) ^ 2 ^ d1), Nat.add_sub_cancel]
  unfold expandTwo
  dsimp only
  rw [hlo, hhi, expandPow2_eq d1 w0 w1 hw1 hw f f1, expandPow2_eq d0 w0 w1 hw1 hw _ f2,
    Nat.one_shiftLeft, Nat.shiftLeft_eq]
  change packed w1 (2 ^ d1) f + packed w1 (2 ^ d0) _ * (2 ^ (w1 * 2 ^ d1)) = packed w1 (2 ^ d1 + 2 ^ d0) f
  rw [pow_mul, Nat.mul_comm _ ((2 ^ w1) ^ 2 ^ d1)]
  exact (Ap2PowWords.split (2 ^ w1) (2 ^ d1) (2 ^ d0) f).symm

/-- Zero-division `compactFast` using `repetitions` shift-subtract instead of `ones` division + multiply. -/
def compactFast : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, h, x =>
    let rep := repetitions (2 * w) d
    let mk := (rep <<< h) - rep
    compactFast d (2 * w) (2 * h) ((x &&& mk) + (((x >>> w) &&& mk) <<< h))

theorem compactFast_eq (d w h x : ℕ) (hw : 0 < w) :
    compactFast d w h x = compact d w h x := by
  induction d generalizing w h x with
  | zero => rfl
  | succ d ih =>
    have hmk : (repetitions (2 * w) d <<< h) - repetitions (2 * w) d = mask (2 * w) (2 ^ d) h := by
      rw [Nat.shiftLeft_eq, show repetitions (2 * w) d * 2 ^ h - repetitions (2 * w) d =
        repetitions (2 * w) d * (2 ^ h - 1) from by rw [Nat.mul_sub, Nat.mul_one],
        repetitions_ok (2 * w) d (by omega), mask, Nat.one_shiftLeft]
    rw [compactFast, ih (2 * w) (2 * h) _ (by omega), hmk, compact, Ap2PowMomentLaw.one,
      Ap2PowMomentLaw.slice, Ap2PowMomentLaw.slice, Nat.shiftRight_zero, Nat.shiftLeft_eq,
      Nat.one_shiftLeft]

/-- Coarsen 2^d adjacent w-bit lanes in pairs (`s = 2`) into 2^(d-1) w-bit lanes. -/
def coarsen2Pow2 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, w, x =>
    let rep := repetitions (2 * w) d
    let mk := (rep <<< w) - rep
    let x2 := (x &&& mk) + ((x >>> w) &&& mk)
    compactFast d (2 * w) w x2

theorem coarsen2Pow2_eq (d w : ℕ) (hw : 0 < w) (f : ℕ → ℕ)
    (fit : Fits w (2 ^ (d + 1)) f)
    (sum_fit : ∀ i < 2 ^ d, f (2 * i) + f (2 * i + 1) < 2 ^ w) :
    coarsen2Pow2 (d + 1) w (packed w (2 ^ (d + 1)) f) =
      packed w (2 ^ d) (fun i => f (2 * i) + f (2 * i + 1)) := by
  have h2m : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
  have hfit : Fits w (2 * 2 ^ d) f := h2m ▸ fit
  have hmk : (repetitions (2 * w) d <<< w) - repetitions (2 * w) d = mask (2 * w) (2 ^ d) w := by
    rw [Nat.shiftLeft_eq, show repetitions (2 * w) d * 2 ^ w - repetitions (2 * w) d =
      repetitions (2 * w) d * (2 ^ w - 1) from by rw [Nat.mul_sub, Nat.mul_one],
      repetitions_ok (2 * w) d (by omega), mask, Nat.one_shiftLeft]
  have hev := evens_eq hw f hfit
  have hod := odds_eq hw f hfit
  unfold coarsen2Pow2
  dsimp only
  rw [h2m, hmk, compactFast_eq d (2 * w) w _ (by omega)]
  change compact d (2 * w) w (evens w (2 ^ d) (packed w (2 * 2 ^ d) f) + odds w (2 ^ d) (packed w (2 * 2 ^ d) f)) = _
  rw [hev, hod, pack_add]
  exact compact_eq d (2 * w) w (by omega) (by omega) _ sum_fit

/-- Coarsen `n = 2^d` w-bit lanes by factor 4 (`d ≥ 2`). -/
def coarsen4Pow2 (d w x : ℕ) : ℕ :=
  coarsen2Pow2 (d - 1) w (coarsen2Pow2 d w x)

theorem coarsen4Pow2_eq (d w : ℕ) (hd : 2 ≤ d) (hw : 0 < w) (f : ℕ → ℕ)
    (fit : Fits w (2 ^ d) f)
    (fit2 : ∀ i < 2 ^ (d - 1), f (2 * i) + f (2 * i + 1) < 2 ^ w)
    (fit4 : ∀ i < 2 ^ (d - 2), f (4 * i) + f (4 * i + 1) + f (4 * i + 2) + f (4 * i + 3) < 2 ^ w) :
    coarsen4Pow2 d w (packed w (2 ^ d) f) =
      packed w (2 ^ (d - 2)) (fun i => f (4 * i) + f (4 * i + 1) + f (4 * i + 2) + f (4 * i + 3)) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  rw [coarsen4Pow2, show d' + 2 - 1 = d' + 1 by rfl, show d' + 2 - 2 = d' by rfl]
  rw [coarsen2Pow2_eq (d' + 1) w hw f fit fit2,
    coarsen2Pow2_eq d' w hw (fun i => f (2 * i) + f (2 * i + 1)) fit2
      (fun i hi => by
        have h4 := fit4 i hi
        have h1 : 2 * (2 * i) = 4 * i := by ring
        have h2 : 2 * (2 * i + 1) = 4 * i + 2 := by ring
        rw [h1, h2, show 4 * i + 2 + 1 = 4 * i + 3 by ring]
        linarith)]
  exact pack_congr _ _ fun i _ => by ring_nf

/-- Coarsen `2^(d1) + 2^(d0)` lanes (with `d0 ≥ 2, d1 ≥ 2`) by factor 4 without padding. -/
def coarsen4Two (d1 d0 w x : ℕ) : ℕ :=
  let cut := w * (1 <<< d1)
  let hi := x >>> cut
  let lo := x - (hi <<< cut)
  coarsen4Pow2 d1 w lo + ((coarsen4Pow2 d0 w hi) <<< (w * (1 <<< (d1 - 2))))

theorem coarsen4Two_eq (d1 d0 w : ℕ) (hd1 : 2 ≤ d1) (hd0 : 2 ≤ d0) (hw : 0 < w) (f : ℕ → ℕ)
    (fit : Fits w (2 ^ d1 + 2 ^ d0) f)
    (fit2 : ∀ i < 2 ^ (d1 - 1) + 2 ^ (d0 - 1), f (2 * i) + f (2 * i + 1) < 2 ^ w)
    (fit4 : ∀ i < 2 ^ (d1 - 2) + 2 ^ (d0 - 2), f (4 * i) + f (4 * i + 1) + f (4 * i + 2) + f (4 * i + 3) < 2 ^ w) :
    coarsen4Two d1 d0 w (packed w (2 ^ d1 + 2 ^ d0) f) =
      packed w (2 ^ (d1 - 2) + 2 ^ (d0 - 2)) (fun i => f (4 * i) + f (4 * i + 1) + f (4 * i + 2) + f (4 * i + 3)) := by
  have f1 : Fits w (2 ^ d1) f := fun i hi => fit i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  have f2 : Fits w (2 ^ d0) (fun j => f (2 ^ d1 + j)) := fun j hj => fit (2 ^ d1 + j) (Nat.add_lt_add_left hj _)
  have hsp1 := Ap2PowWords.split (2 ^ w) (2 ^ d1) (2 ^ d0) f
  have hlow : word (2 ^ w) (2 ^ d1) f < 2 ^ (w * 2 ^ d1) := packed_lt w (2 ^ d1) f f1
  have hhi : (packed w (2 ^ d1 + 2 ^ d0) f) >>> (w * (1 <<< d1)) =
      packed w (2 ^ d0) (fun j => f (2 ^ d1 + j)) := by
    rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]
    change word (2 ^ w) (2 ^ d1 + 2 ^ d0) f / 2 ^ (w * 2 ^ d1) = _
    rw [hsp1, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
      Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
  have hlo : packed w (2 ^ d1 + 2 ^ d0) f - ((packed w (2 ^ d1 + 2 ^ d0) f >>> (w * (1 <<< d1))) <<< (w * (1 <<< d1))) =
      packed w (2 ^ d1) f := by
    rw [hhi, Nat.one_shiftLeft, Nat.shiftLeft_eq]
    change word (2 ^ w) (2 ^ d1 + 2 ^ d0) f - _ * 2 ^ (w * 2 ^ d1) = _
    rw [hsp1, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ 2 ^ d1), Nat.add_sub_cancel]
  have e2d1 : 2 ^ d1 = 2 * 2 ^ (d1 - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 1 := ⟨d1 - 1, by omega⟩; exact pow_succ' 2 m
  have e4d1 : 2 ^ d1 = 4 * 2 ^ (d1 - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 2 := ⟨d1 - 2, by omega⟩
    rw [show m + 2 = 2 + m by omega, pow_add]; norm_num
  have hfit2_1 : ∀ i < 2 ^ (d1 - 1), f (2 * i) + f (2 * i + 1) < 2 ^ w :=
    fun i hi => fit2 i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  have hfit4_1 : ∀ i < 2 ^ (d1 - 2), f (4 * i) + f (4 * i + 1) + f (4 * i + 2) + f (4 * i + 3) < 2 ^ w :=
    fun i hi => fit4 i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  have hfit2_2 : ∀ i < 2 ^ (d0 - 1), f (2 ^ d1 + 2 * i) + f (2 ^ d1 + (2 * i + 1)) < 2 ^ w := fun i hi => by
    have hidx : 2 ^ d1 + 2 * i = 2 * (2 ^ (d1 - 1) + i) := by rw [e2d1]; ring
    have hidx1 : 2 ^ d1 + (2 * i + 1) = 2 * (2 ^ (d1 - 1) + i) + 1 := by rw [e2d1]; ring
    rw [hidx, hidx1]; exact fit2 (2 ^ (d1 - 1) + i) (Nat.add_lt_add_left hi _)
  have hfit4_2 : ∀ i < 2 ^ (d0 - 2),
      f (2 ^ d1 + 4 * i) + f (2 ^ d1 + (4 * i + 1)) + f (2 ^ d1 + (4 * i + 2)) + f (2 ^ d1 + (4 * i + 3)) < 2 ^ w := fun i hi => by
    have idx0 : 2 ^ d1 + 4 * i = 4 * (2 ^ (d1 - 2) + i) := by rw [e4d1]; ring
    have idx1 : 2 ^ d1 + (4 * i + 1) = 4 * (2 ^ (d1 - 2) + i) + 1 := by rw [e4d1]; ring
    have idx2 : 2 ^ d1 + (4 * i + 2) = 4 * (2 ^ (d1 - 2) + i) + 2 := by rw [e4d1]; ring
    have idx3 : 2 ^ d1 + (4 * i + 3) = 4 * (2 ^ (d1 - 2) + i) + 3 := by rw [e4d1]; ring
    rw [idx0, idx1, idx2, idx3]; exact fit4 (2 ^ (d1 - 2) + i) (Nat.add_lt_add_left hi _)
  unfold coarsen4Two
  dsimp only
  rw [hlo, hhi, coarsen4Pow2_eq d1 w hd1 hw f f1 hfit2_1 hfit4_1,
    coarsen4Pow2_eq d0 w hd0 hw _ f2 hfit2_2 hfit4_2, Nat.one_shiftLeft, Nat.shiftLeft_eq]
  change word (2 ^ w) (2 ^ (d1 - 2)) _ + packed w (2 ^ (d0 - 2)) _ * 2 ^ (w * 2 ^ (d1 - 2)) = _
  rw [pow_mul, Nat.mul_comm _ ((2 ^ w) ^ 2 ^ (d1 - 2))]
  have hsp2 := Ap2PowWords.split (2 ^ w) (2 ^ (d1 - 2)) (2 ^ (d0 - 2))
    (fun i => f (4 * i) + f (4 * i + 1) + f (4 * i + 2) + f (4 * i + 3))
  simp only [packed] at hsp2 ⊢
  rw [hsp2]
  congr 1
  congr 1
  apply pack_congr
  intro i _
  simp only [Nat.mul_add, ← e4d1, Nat.add_assoc]

/-- Truncate chunk list `cs` (each chunk `K` lanes of width `W`) to first `lim` entries. -/
def truncChunkAt (W K lim c x : ℕ) : ℕ :=
  let lo := c * K
  if lim ≤ lo then 0
  else if lo + K ≤ lim then x
  else
    let sh := W * (lim - lo)
    x - ((x >>> sh) <<< sh)

theorem truncChunkAt_eq {W K lim c : ℕ} (hw : 0 < W) (f : ℕ → ℕ) (fit : Fits W K f) :
    truncChunkAt W K lim c (packed W K f) =
      packed W K (fun i => if c * K + i < lim then f i else 0) := by
  unfold truncChunkAt
  dsimp only
  by_cases h1 : lim ≤ c * K
  · rw [if_pos h1]
    symm
    change word (2 ^ W) K _ = 0
    apply Finset.sum_eq_zero
    intro i _
    have hnot : ¬ c * K + i < lim := by omega
    simp [hnot]
  · rw [if_neg h1]
    by_cases h2 : c * K + K ≤ lim
    · rw [if_pos h2]
      exact pack_congr W K fun i hi => by rw [if_pos (by omega)]
    · rw [if_neg h2]
      let r := lim - c * K
      have hr_lt : r < K := by omega
      have hK : K = r + (K - r) := by omega
      have hsp := Ap2PowWords.split (2 ^ W) r (K - r) f
      have hlow : word (2 ^ W) r f < 2 ^ (W * r) := packed_lt W r f (fun i hi => fit i (by omega))
      have hsh : (packed W K f) >>> (W * r) = packed W (K - r) (fun j => f (r + j)) := by
        rw [Nat.shiftRight_eq_div_pow]
        change word (2 ^ W) K f / 2 ^ (W * r) = _
        conv_lhs => arg 1; arg 2; rw [hK]
        rw [hsp, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos W)),
          Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
      have hlo : packed W K f - ((packed W K f >>> (W * r)) <<< (W * r)) = packed W r f := by
        rw [hsh, Nat.shiftLeft_eq]
        change word (2 ^ W) K f - word (2 ^ W) (K - r) (fun j => f (r + j)) * 2 ^ (W * r) = _
        conv_lhs => arg 1; arg 2; rw [hK]
        rw [hsp, pow_mul, Nat.mul_comm ((2 ^ W) ^ r), Nat.add_sub_cancel]
      rw [hlo, ← padded W r K f hr_lt.le]
      apply pack_congr W K
      intro i _
      by_cases hi : i < r
      · have hlt : c * K + i < lim := by dsimp [r] at hi; omega
        simp [hi, hlt]
      · have hnot : ¬ c * K + i < lim := by dsimp [r] at hi; omega
        simp [hi, hnot]

def truncChunks (W K lim : ℕ) (cs : List ℕ) : List ℕ :=
  (cs.zip (List.range cs.length)).filterMap (fun ⟨x, c⟩ =>
    if c * K < lim then some (truncChunkAt W K lim c x) else none)

private theorem rep_step_eq (u k : ℕ) (hu : 0 < u) :
    repetitions (2 * u) k + (repetitions (2 * u) k <<< u) = repetitions u (k + 1) := by
  rw [repetitions_ok (2 * u) k (by omega), repetitions_ok u (k + 1) hu,
    ones_eq (2 * u) (2 ^ k) (by omega), ones_eq u (2 ^ (k + 1)) hu,
    Nat.shiftLeft_eq, pack_scale, pack_add, pow_succ', pairs u (2 ^ k) (fun _ => 1)]

private theorem mask_of_rep (w n h : ℕ) :
    (ones w n <<< h) - ones w n = mask w n h := by
  rw [Nat.shiftLeft_eq, show ones w n * 2 ^ h - ones w n = ones w n * (2 ^ h - 1) from by
    rw [Nat.mul_sub, Nat.mul_one], mask, Nat.one_shiftLeft]

private theorem two_pow_shl_shr_sub {a b x : ℕ} (hab : b ≤ a) :
    ((x <<< a) >>> (a - b)) = x <<< b := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show a = b + (a - b) by omega, pow_add, ← Nat.mul_assoc,
    show b + (a - b) - b = a - b by omega,
    Nat.mul_div_cancel _ (Nat.two_pow_pos (a - b))]

private theorem two_pow_shl_shl_sub {a b x : ℕ} (hab : a ≤ b) :
    ((x <<< a) <<< (b - a)) = x <<< b := by
  rw [← Nat.shiftLeft_add, show a + (b - a) = b by omega]

private def stepExpandChunk (w0 w1 rep x : ℕ) : ℕ :=
  let mk := (rep <<< w0) - rep
  let lo := x &&& mk
  lo + ((x - lo) <<< (w1 - w0))

private def stepCompactChunk (w h rep x : ℕ) : ℕ :=
  let mk := (rep <<< h) - rep
  let lo := x &&& mk
  lo + ((x - lo) >>> (w - h))

private theorem stepExpandChunk_eq {w w0 u k : ℕ} (hu : 0 < u) (huw0 : u ≤ w0) (hw0w : w0 ≤ w)
    (A B : ℕ → ℕ) (hA : Fits u (2 ^ k) A) (hB : Fits u (2 ^ k) B) :
    stepExpandChunk w0 w (repetitions (2 * w) k)
        (packed (2 * w) (2 ^ k) (fun i => A i + B i * 2 ^ w0)) =
      packed w (2 ^ (k + 1)) (fun j => if j % 2 = 0 then A (j / 2) else B (j / 2)) := by
  let g := fun i => A i + B i * 2 ^ w0
  have hfit : Fits (2 * w) (2 ^ k) g := fun i hi => by
    have ha : A i < 2 ^ w0 := (hA i hi).trans_le (Nat.pow_le_pow_right (by decide) huw0)
    have hb : B i < 2 ^ w0 := (hB i hi).trans_le (Nat.pow_le_pow_right (by decide) huw0)
    exact (pair_bound le_rfl ha hb).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hmk : (repetitions (2 * w) k <<< w0) - repetitions (2 * w) k = mask (2 * w) (2 ^ k) w0 := by
    rw [repetitions_ok (2 * w) k (by omega), mask_of_rep (2 * w) (2 ^ k) w0]
  have hlo : (packed (2 * w) (2 ^ k) g &&& mask (2 * w) (2 ^ k) w0) = packed (2 * w) (2 ^ k) A := by
    change slice (2 * w) (2 ^ k) 0 w0 (packed (2 * w) (2 ^ k) g) = _
    rw [slice_eq (by omega) 0 w0 g hfit (by omega)]
    refine pack_congr (2 * w) (2 ^ k) fun i hi => ?_
    have ha : A i < 2 ^ w0 := (hA i hi).trans_le (Nat.pow_le_pow_right (by decide) huw0)
    have hb : B i < 2 ^ w0 := (hB i hi).trans_le (Nat.pow_le_pow_right (by decide) huw0)
    simpa only [Nat.shiftRight_zero] using (read_pair le_rfl ha hb).1
  have hsub : packed (2 * w) (2 ^ k) g - packed (2 * w) (2 ^ k) A = packed (2 * w) (2 ^ k) B <<< w0 := by
    rw [pack_sub (2 * w) (2 ^ k) g A (fun _ _ => Nat.le_add_right _ _),
      Nat.shiftLeft_eq, pack_scale]
    exact pack_congr (2 * w) (2 ^ k) fun i _ => by simp only [g, Nat.add_sub_cancel_left]
  unfold stepExpandChunk
  dsimp only
  rw [hmk, hlo, hsub, two_pow_shl_shl_sub hw0w, Nat.shiftLeft_eq, pack_scale, pack_add,
    pow_succ', pairs w (2 ^ k)]
  refine pack_congr (2 * w) (2 ^ k) fun i _ => ?_
  have he : (2 * i) % 2 = 0 := by omega
  have ho : ¬ (2 * i + 1) % 2 = 0 := by omega
  simp only [he, ho, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
    show (2 * i + 1) / 2 = i by omega]

private theorem stepCompactChunk_eq {w h : ℕ} (hh : 0 < h) (hhw : h ≤ w) (k : ℕ)
    (A B : ℕ → ℕ) (hA : Fits h (2 ^ k) A) (hB : Fits h (2 ^ k) B) :
    stepCompactChunk w h (repetitions (2 * w) k)
        (packed (2 * w) (2 ^ k) (fun i => A i + B i * 2 ^ w)) =
      packed (2 * w) (2 ^ k) (fun i => A i + B i * 2 ^ h) := by
  let g := fun i => A i + B i * 2 ^ w
  have hfit : Fits (2 * w) (2 ^ k) g := fun i hi => pair_bound hhw (hA i hi) (hB i hi)
  have hmk : (repetitions (2 * w) k <<< h) - repetitions (2 * w) k = mask (2 * w) (2 ^ k) h := by
    rw [repetitions_ok (2 * w) k (by omega), mask_of_rep (2 * w) (2 ^ k) h]
  have hlo : (packed (2 * w) (2 ^ k) g &&& mask (2 * w) (2 ^ k) h) = packed (2 * w) (2 ^ k) A := by
    change slice (2 * w) (2 ^ k) 0 h (packed (2 * w) (2 ^ k) g) = _
    rw [slice_eq (by omega) 0 h g hfit (by omega)]
    refine pack_congr (2 * w) (2 ^ k) fun i hi => ?_
    simpa only [Nat.shiftRight_zero] using (read_pair hhw (hA i hi) (hB i hi)).1
  have hsub : packed (2 * w) (2 ^ k) g - packed (2 * w) (2 ^ k) A = packed (2 * w) (2 ^ k) B <<< w := by
    rw [pack_sub (2 * w) (2 ^ k) g A (fun _ _ => Nat.le_add_right _ _),
      Nat.shiftLeft_eq, pack_scale]
    exact pack_congr (2 * w) (2 ^ k) fun i _ => by simp only [g, Nat.add_sub_cancel_left]
  unfold stepCompactChunk
  dsimp only
  change (packed (2 * w) (2 ^ k) g &&& (repetitions (2 * w) k <<< h - repetitions (2 * w) k)) +
      (packed (2 * w) (2 ^ k) g - (packed (2 * w) (2 ^ k) g &&&
        (repetitions (2 * w) k <<< h - repetitions (2 * w) k))) >>> (w - h) = _
  rw [hmk, hlo, hsub, two_pow_shl_shr_sub hhw, Nat.shiftLeft_eq, pack_scale, pack_add]

/-- Tail-recursive bottom-up bit expansion from `w0 * 2^(d-1)` down to `w0`. -/
def expandFastAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, x => x
  | 1, w0, w1, rep, x =>
    let mk := (rep <<< w0) - rep
    let lo := x &&& mk
    lo + ((x - lo) <<< (w1 - w0))
  | d + 2, w0, w1, rep, x =>
    let mk := (rep <<< w0) - rep
    let lo := x &&& mk
    let y := lo + ((x - lo) <<< (w1 - w0))
    let rep' := rep + (rep <<< w1)
    expandFastAux (d + 1) (w0 >>> 1) (w1 >>> 1) rep' y

def applyExpandSteps : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | st :: rest, x =>
    let lo := x &&& st.1
    applyExpandSteps rest (lo + ((x - lo) <<< st.2))

def buildExpandSteps : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | 1, w0, w1, rep => [((rep <<< w0) - rep, w1 - w0)]
  | d + 2, w0, w1, rep =>
    ((rep <<< w0) - rep, w1 - w0) :: buildExpandSteps (d + 1) (w0 >>> 1) (w1 >>> 1) (rep + (rep <<< w1))

theorem applyExpandSteps_buildExpandSteps (d w0 w1 rep x : ℕ) :
    applyExpandSteps (buildExpandSteps d w0 w1 rep) x = expandFastAux d w0 w1 rep x := by
  induction d generalizing w0 w1 rep x with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [buildExpandSteps, applyExpandSteps, expandFastAux]
      exact ih (w0 >>> 1) (w1 >>> 1) (rep + (rep <<< w1)) _

private theorem packed_eq_zero_of_packed_zero {w0 w1 n : ℕ} {f : ℕ → ℕ}
    (h : packed w0 n f = 0) : packed w1 n f = 0 := by
  simp only [packed, word] at h ⊢
  rw [Finset.sum_eq_zero_iff] at h ⊢
  intro i hi
  have h0 := Nat.mul_eq_zero.mp (h i hi)
  have hpow : (2 ^ w0) ^ i ≠ 0 := (pow_pos (Nat.two_pow_pos w0) i).ne'
  rcases h0 with hfi | hzero
  · simp [hfi]
  · exact absurd hzero hpow

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def expSteps_8_44_12 : {s : List (ℕ × ℕ) // s = buildExpandSteps 12 (8 <<< 11) (44 <<< 11) 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def expSteps_8_96_12 : {s : List (ℕ × ℕ) // s = buildExpandSteps 12 (8 <<< 11) (96 <<< 11) 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def expSteps_8_16_12 : {s : List (ℕ × ℕ) // s = buildExpandSteps 12 (8 <<< 11) (16 <<< 11) 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def expSteps_16_44_12 : {s : List (ℕ × ℕ) // s = buildExpandSteps 12 (16 <<< 11) (44 <<< 11) 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def expSteps_30_44_12 : {s : List (ℕ × ℕ) // s = buildExpandSteps 12 (30 <<< 11) (44 <<< 11) 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def expSteps_44_96_10 : {s : List (ℕ × ℕ) // s = buildExpandSteps 10 (44 <<< 9) (96 <<< 9) 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

def expandLeafSpec (w0 w1 : ℕ) : Option (ℕ × List (ℕ × ℕ)) :=
  if w0 = 8 ∧ w1 = 44 then some (12, expSteps_8_44_12.1)
  else if w0 = 8 ∧ w1 = 96 then some (12, expSteps_8_96_12.1)
  else if w0 = 8 ∧ w1 = 16 then some (12, expSteps_8_16_12.1)
  else if w0 = 16 ∧ w1 = 44 then some (12, expSteps_16_44_12.1)
  else if w0 = 30 ∧ w1 = 44 then some (12, expSteps_30_44_12.1)
  else if w0 = 44 ∧ w1 = 96 then some (10, expSteps_44_96_10.1)
  else none

def expandTreeZ (steps : List (ℕ × ℕ)) (inLeaf outLeaf : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x == 0 then 0 else applyExpandSteps steps x
  | d + 1, x =>
    if x == 0 then 0
    else
      let inHalf := inLeaf <<< d
      let outHalf := outLeaf <<< d
      let hi := x >>> inHalf
      let lo := x - (hi <<< inHalf)
      expandTreeZ steps inLeaf outLeaf d lo + (expandTreeZ steps inLeaf outLeaf d hi <<< outHalf)

def expandPow2Direct (d w0 w1 x : ℕ) : ℕ :=
  if d = 0 then x else expandFastAux d (w0 <<< (d - 1)) (w1 <<< (d - 1)) 1 x

def expandPow2Fast (d w0 w1 x : ℕ) : ℕ :=
  match expandLeafSpec w0 w1 with
  | some (dL, steps) =>
    if d ≤ dL then expandPow2Direct d w0 w1 x
    else expandTreeZ steps (w0 <<< dL) (w1 <<< dL) (d - dL) x
  | none => expandPow2Direct d w0 w1 x

def expandTwoFast (d1 d0 w0 w1 x : ℕ) : ℕ :=
  let cut := w0 <<< d1
  let hi := x >>> cut
  let lo := x - (hi <<< cut)
  expandPow2Fast d1 w0 w1 lo + (expandPow2Fast d0 w0 w1 hi <<< (w1 <<< d1))

private theorem expandFastAux_inv (w0 w1 : ℕ) (hw1 : 0 < w1) (hw : w0 ≤ w1) (f : ℕ → ℕ) :
    ∀ r k, Fits w0 (2 ^ (k + r + 1)) f →
    expandFastAux (r + 1) (w0 * 2 ^ r) (w1 * 2 ^ r) (repetitions (2 * (w1 * 2 ^ r)) k)
        (packed (2 * (w1 * 2 ^ r)) (2 ^ k)
          (fun i => packed w0 (2 ^ (r + 1)) (fun j => f (i * 2 ^ (r + 1) + j)))) =
      packed w1 (2 ^ (k + r + 1)) f := by
  intro r
  induction r with
  | zero =>
    intro k fit
    simp only [pow_zero, Nat.mul_one]
    have hsplit : (fun i => packed w0 (2 ^ (0 + 1)) (fun j => f (i * 2 ^ (0 + 1) + j))) =
        (fun i => f (i * 2) + f (i * 2 + 1) * 2 ^ w0) := by
      funext i; simp [packed, word, Finset.sum_range_succ]
    have hfitA : Fits w0 (2 ^ k) (fun i => f (i * 2)) := fun i hi =>
      fit (i * 2) (by rw [show k + 0 + 1 = k + 1 by omega, pow_succ']; omega)
    have hfitB : Fits w0 (2 ^ k) (fun i => f (i * 2 + 1)) := fun i hi =>
      fit (i * 2 + 1) (by rw [show k + 0 + 1 = k + 1 by omega, pow_succ']; omega)
    rw [hsplit]
    change stepExpandChunk w0 w1 (repetitions (2 * w1) k)
        (packed (2 * w1) (2 ^ k) (fun i => f (i * 2) + f (i * 2 + 1) * 2 ^ w0)) = _
    by_cases hw0 : w0 = 0
    · subst hw0
      have hA0 : ∀ i < 2 ^ k, f (i * 2) = 0 := fun i hi => Nat.lt_one_iff.mp (by simpa using hfitA i hi)
      have hB0 : ∀ i < 2 ^ k, f (i * 2 + 1) = 0 := fun i hi => Nat.lt_one_iff.mp (by simpa using hfitB i hi)
      have hp0 : packed (2 * w1) (2 ^ k) (fun i => f (i * 2) + f (i * 2 + 1) * 2 ^ 0) = 0 := by
        apply Finset.sum_eq_zero; intro i hi; simp [hA0 i (mem_range.mp hi), hB0 i (mem_range.mp hi)]
      have hf0 : packed w1 (2 ^ (k + 0 + 1)) f = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        have hft : f t = 0 := Nat.lt_one_iff.mp (by simpa using fit t (mem_range.mp ht))
        simp [hft]
      rw [hp0, hf0]
      simp [stepExpandChunk]
    · have hst := stepExpandChunk_eq (by omega : 0 < w0) le_rfl hw
        (fun i => f (i * 2)) (fun i => f (i * 2 + 1)) hfitA hfitB
      rw [hst]
      exact pack_congr w1 (2 ^ (k + 1)) fun j _ => by
        by_cases hj : j % 2 = 0
        · rw [if_pos hj, show (j / 2) * 2 = j by omega]
        · rw [if_neg hj, show (j / 2) * 2 + 1 = j by omega]
  | succ r ih =>
    intro k fit
    let u0 := w0 * 2 ^ (r + 1)
    let u1 := w1 * 2 ^ (r + 1)
    let A := fun i => packed w0 (2 ^ (r + 1)) (fun j => f (i * 2 ^ (r + 2) + j))
    let B := fun i => packed w0 (2 ^ (r + 1)) (fun j => f (i * 2 ^ (r + 2) + 2 ^ (r + 1) + j))
    have hsplit : (fun i => packed w0 (2 ^ (r + 2)) (fun j => f (i * 2 ^ (r + 2) + j))) =
        (fun i => A i + B i * 2 ^ u0) := by
      funext i
      have hadd2 : 2 ^ (r + 1) + 2 ^ (r + 1) = 2 ^ (r + 2) := by rw [pow_succ]; ring
      have hsp := Ap2PowWords.split (2 ^ w0) (2 ^ (r + 1)) (2 ^ (r + 1)) (fun j => f (i * 2 ^ (r + 2) + j))
      change word (2 ^ w0) (2 ^ (r + 2)) (fun j => f (i * 2 ^ (r + 2) + j)) = A i + B i * 2 ^ u0
      conv_lhs => arg 2; rw [← hadd2]
      rw [← hadd2] at hsp
      have hsp' := Ap2PowWords.split (2 ^ w0) (2 ^ (r + 1)) (2 ^ (r + 1)) (fun j => f (i * 2 ^ (r + 2) + j))
      rw [hsp', ← pow_mul, Nat.mul_comm (2 ^ (w0 * _))]
      refine congrArg (fun x => A i + x * 2 ^ u0) (pack_congr w0 (2 ^ (r + 1)) fun j _ => ?_)
      rw [Nat.add_assoc]
    have hA_fit : Fits u0 (2 ^ k) A := fun i hi => by
      dsimp [A, u0]
      exact packed_lt w0 (2 ^ (r + 1)) _ fun j hj => by
        apply fit
        calc i * 2 ^ (r + 2) + j < i * 2 ^ (r + 2) + 2 ^ (r + 2) := by
                have := hj.trans (Nat.pow_lt_pow_right (by decide) (by omega : r + 1 < r + 2)); omega
          _ = (i + 1) * 2 ^ (r + 2) := by ring
          _ ≤ 2 ^ k * 2 ^ (r + 2) := Nat.mul_le_mul_right _ hi
          _ = 2 ^ (k + (r + 1) + 1) := by rw [← pow_add, Nat.add_assoc]
    have hB_fit : Fits u0 (2 ^ k) B := fun i hi => by
      dsimp [B, u0]
      exact packed_lt w0 (2 ^ (r + 1)) _ fun j hj => by
        apply fit
        have hadd2 : 2 ^ (r + 1) + 2 ^ (r + 1) = 2 ^ (r + 2) := by rw [pow_succ]; ring
        calc i * 2 ^ (r + 2) + 2 ^ (r + 1) + j < i * 2 ^ (r + 2) + 2 ^ (r + 2) := by omega
          _ = (i + 1) * 2 ^ (r + 2) := by ring
          _ ≤ 2 ^ k * 2 ^ (r + 2) := Nat.mul_le_mul_right _ hi
          _ = 2 ^ (k + (r + 1) + 1) := by rw [← pow_add, Nat.add_assoc]
    by_cases hw0 : w0 = 0
    · subst hw0
      have hf0 : ∀ t < 2 ^ (k + (r + 1) + 1), f t = 0 := fun t ht => Nat.lt_one_iff.mp (by simpa using fit t ht)
      have hxp0 : packed (2 * u1) (2 ^ k) (fun i => A i + B i * 2 ^ u0) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hA0 : A i = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have h1 : i * 2 ^ (r + 2) + j < 2 ^ (k + (r + 1) + 1) := by
            calc i * 2 ^ (r + 2) + j < i * 2 ^ (r + 2) + 2 ^ (r + 2) := by
                    have := (mem_range.mp hj).trans (Nat.pow_lt_pow_right (by decide) (by omega : r + 1 < r + 2)); omega
              _ = (i + 1) * 2 ^ (r + 2) := by ring
              _ ≤ 2 ^ k * 2 ^ (r + 2) := Nat.mul_le_mul_right _ (mem_range.mp hi)
              _ = 2 ^ (k + (r + 1) + 1) := by rw [← pow_add, Nat.add_assoc]
          dsimp only; rw [hf0 _ h1, Nat.zero_mul]
        have hB0 : B i = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have h1 : i * 2 ^ (r + 2) + 2 ^ (r + 1) + j < 2 ^ (k + (r + 1) + 1) := by
            have hadd2 : 2 ^ (r + 1) + 2 ^ (r + 1) = 2 ^ (r + 2) := by rw [pow_succ]; ring
            calc i * 2 ^ (r + 2) + 2 ^ (r + 1) + j < i * 2 ^ (r + 2) + 2 ^ (r + 2) := by have := mem_range.mp hj; omega
              _ = (i + 1) * 2 ^ (r + 2) := by ring
              _ ≤ 2 ^ k * 2 ^ (r + 2) := Nat.mul_le_mul_right _ (mem_range.mp hi)
              _ = 2 ^ (k + (r + 1) + 1) := by rw [← pow_add, Nat.add_assoc]
          dsimp only; rw [hf0 _ h1, Nat.zero_mul]
        simp [hA0, hB0]
      have h0step : ∀ d a b c, expandFastAux d a b c 0 = 0 := by
        intro d; induction d with
        | zero => intro a b c; rfl
        | succ d ihd =>
          intro a b c; cases d with
          | zero => simp [expandFastAux]
          | succ d => simp only [expandFastAux, Nat.zero_and, Nat.sub_zero, Nat.zero_shiftLeft, Nat.zero_add]; exact ihd _ _ _
      have hfout0 : packed w1 (2 ^ (k + (r + 1) + 1)) f = 0 := by
        apply Finset.sum_eq_zero; intro t ht; rw [hf0 t (mem_range.mp ht), Nat.zero_mul]
      change expandFastAux (r + 2) u0 u1 (repetitions (2 * u1) k)
          (packed (2 * u1) (2 ^ k) (fun i => packed 0 (2 ^ (r + 2)) (fun j => f (i * 2 ^ (r + 2) + j)))) = _
      rw [hsplit, hxp0, h0step, hfout0]
    · have hu0_pos : 0 < u0 := Nat.mul_pos (Nat.pos_of_ne_zero hw0) (Nat.two_pow_pos _)
      have hu_le : u0 ≤ u1 := Nat.mul_le_mul_right _ hw
      have hu1_pos : 0 < u1 := Nat.mul_pos hw1 (Nat.two_pow_pos _)
      have hstep := stepExpandChunk_eq hu0_pos le_rfl hu_le A B hA_fit hB_fit
      have hnext_x : packed u1 (2 ^ (k + 1)) (fun j => if j % 2 = 0 then A (j / 2) else B (j / 2)) =
          packed (2 * (w1 * 2 ^ r)) (2 ^ (k + 1))
            (fun j => packed w0 (2 ^ (r + 1)) (fun t => f (j * 2 ^ (r + 1) + t))) := by
        have hu1_eq : u1 = 2 * (w1 * 2 ^ r) := by dsimp [u1]; rw [pow_succ']; ring
        rw [hu1_eq]
        refine pack_congr (2 * (w1 * 2 ^ r)) (2 ^ (k + 1)) fun j hj => ?_
        by_cases hje : j % 2 = 0
        · rw [if_pos hje]
          refine pack_congr w0 (2 ^ (r + 1)) fun t _ => ?_
          have hj2 : (j / 2) * 2 ^ (r + 2) = j * 2 ^ (r + 1) := by
            have : j = (j / 2) * 2 := by omega
            conv_rhs => rw [this, mul_assoc, ← pow_succ']
          rw [hj2]
        · rw [if_neg hje]
          refine pack_congr w0 (2 ^ (r + 1)) fun t _ => ?_
          have hj2 : (j / 2) * 2 ^ (r + 2) + 2 ^ (r + 1) = j * 2 ^ (r + 1) := by
            have : j = (j / 2) * 2 + 1 := by omega
            conv_rhs => rw [this, add_mul, one_mul, mul_assoc, ← pow_succ']
          rw [hj2]
      have hshr0 : u0 >>> 1 = w0 * 2 ^ r := by
        dsimp [u0]; rw [Nat.shiftRight_eq_div_pow, pow_one, pow_succ', show w0 * (2 * 2 ^ r) = (w0 * 2 ^ r) * 2 by ring,
          Nat.mul_div_cancel _ (by decide)]
      have hshr1 : u1 >>> 1 = w1 * 2 ^ r := by
        dsimp [u1]; rw [Nat.shiftRight_eq_div_pow, pow_one, pow_succ', show w1 * (2 * 2 ^ r) = (w1 * 2 ^ r) * 2 by ring,
          Nat.mul_div_cancel _ (by decide)]
      have hrep : repetitions (2 * u1) k + (repetitions (2 * u1) k <<< u1) = repetitions (2 * (w1 * 2 ^ r)) (k + 1) := by
        have hreq : u1 = 2 * (w1 * 2 ^ r) := by dsimp [u1]; rw [pow_succ']; ring
        rw [hreq]
        exact rep_step_eq (2 * (w1 * 2 ^ r)) k (by omega)
      change expandFastAux (r + 2) u0 u1 (repetitions (2 * u1) k)
          (packed (2 * u1) (2 ^ k) (fun i => packed w0 (2 ^ (r + 2)) (fun j => f (i * 2 ^ (r + 2) + j)))) = _
      rw [hsplit]
      unfold expandFastAux
      dsimp only
      change expandFastAux (r + 1) (u0 >>> 1) (u1 >>> 1) (repetitions (2 * u1) k + (repetitions (2 * u1) k <<< u1))
          (stepExpandChunk u0 u1 (repetitions (2 * u1) k) (packed (2 * u1) (2 ^ k) (fun i => A i + B i * 2 ^ u0))) = _
      rw [hstep, hnext_x, hshr0, hshr1, hrep]
      have hk_eq : k + (r + 1) + 1 = (k + 1) + r + 1 := by omega
      rw [hk_eq]
      exact ih (k + 1) (hk_eq ▸ fit)

theorem expandPow2Direct_eq (d w0 w1 : ℕ) (hw1 : 0 < w1) (hw : w0 ≤ w1) (f : ℕ → ℕ) (fit : Fits w0 (2 ^ d) f) :
    expandPow2Direct d w0 w1 (packed w0 (2 ^ d) f) = packed w1 (2 ^ d) f := by
  unfold expandPow2Direct
  by_cases hd0 : d = 0
  · subst hd0; simp [packed, word]
  · rw [if_neg hd0]
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
    rw [show r + 1 - 1 = r by omega, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hinv := expandFastAux_inv w0 w1 hw1 hw f r 0 (by simpa using fit)
    simpa only [Nat.zero_add, pow_zero, Nat.zero_mul, repetitions, packed, word, Finset.range_one,
      Finset.sum_singleton, Nat.mul_one] using hinv

private theorem expandTreeZ_eq (steps : List (ℕ × ℕ)) (dL w0 w1 : ℕ)
    (hdL : 0 < dL) (hw1 : 0 < w1) (hw : w0 ≤ w1)
    (hsteps : steps = buildExpandSteps dL (w0 <<< (dL - 1)) (w1 <<< (dL - 1)) 1) :
    ∀ (k : ℕ) (f : ℕ → ℕ), Fits w0 (2 ^ (k + dL)) f →
      expandTreeZ steps (w0 <<< dL) (w1 <<< dL) k (packed w0 (2 ^ (k + dL)) f) = packed w1 (2 ^ (k + dL)) f := by
  intro k
  induction k with
  | zero =>
    intro f fit
    simp only [Nat.zero_add] at fit ⊢
    by_cases hx : packed w0 (2 ^ dL) f = 0
    · simp only [expandTreeZ, hx, beq_self_eq_true, ↓reduceIte]
      exact (packed_eq_zero_of_packed_zero hx).symm
    · simp only [expandTreeZ, beq_iff_eq, hx, ↓reduceIte, hsteps, applyExpandSteps_buildExpandSteps]
      have hd0 : dL ≠ 0 := Nat.ne_of_gt hdL
      have hdir := expandPow2Direct_eq dL w0 w1 hw1 hw f fit
      simpa [expandPow2Direct, hd0] using hdir
  | succ k ih =>
    intro f fit
    by_cases hx : packed w0 (2 ^ (k + 1 + dL)) f = 0
    · simp only [expandTreeZ, hx, beq_self_eq_true, ↓reduceIte]
      exact (packed_eq_zero_of_packed_zero hx).symm
    · have hpow : 2 ^ (k + 1 + dL) = 2 ^ (k + dL) + 2 ^ (k + dL) := by
        rw [show k + 1 + dL = (k + dL) + 1 by omega, pow_succ]; ring
      have f1 : Fits w0 (2 ^ (k + dL)) f := fun i hi => fit i (hpow ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
      have f2 : Fits w0 (2 ^ (k + dL)) (fun j => f (2 ^ (k + dL) + j)) := fun j hj =>
        fit (2 ^ (k + dL) + j) (hpow ▸ Nat.add_lt_add_left hj _)
      have hsp1 := Ap2PowWords.split (2 ^ w0) (2 ^ (k + dL)) (2 ^ (k + dL)) f
      have hlow : word (2 ^ w0) (2 ^ (k + dL)) f < 2 ^ (w0 * 2 ^ (k + dL)) := packed_lt w0 (2 ^ (k + dL)) f f1
      have hinHalf : (w0 <<< dL) <<< k = w0 * 2 ^ (k + dL) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add]; ring
      have houtHalf : (w1 <<< dL) <<< k = w1 * 2 ^ (k + dL) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add]; ring
      have hhi : (packed w0 (2 ^ (k + 1 + dL)) f) >>> ((w0 <<< dL) <<< k) =
          packed w0 (2 ^ (k + dL)) (fun j => f (2 ^ (k + dL) + j)) := by
        rw [hinHalf, Nat.shiftRight_eq_div_pow, hpow]
        change word (2 ^ w0) (2 ^ (k + dL) + 2 ^ (k + dL)) f / 2 ^ (w0 * 2 ^ (k + dL)) = _
        rw [hsp1, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w0)),
          Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
      have hlo : packed w0 (2 ^ (k + 1 + dL)) f -
          ((packed w0 (2 ^ (k + 1 + dL)) f >>> ((w0 <<< dL) <<< k)) <<< ((w0 <<< dL) <<< k)) =
          packed w0 (2 ^ (k + dL)) f := by
        rw [hhi, hinHalf, Nat.shiftLeft_eq, hpow]
        change word (2 ^ w0) (2 ^ (k + dL) + 2 ^ (k + dL)) f - _ * 2 ^ (w0 * 2 ^ (k + dL)) = _
        rw [hsp1, pow_mul, Nat.mul_comm _ ((2 ^ w0) ^ 2 ^ (k + dL)), Nat.add_sub_cancel]
      unfold expandTreeZ
      simp only [beq_iff_eq, hx, ↓reduceIte]
      rw [hlo, hhi, ih f f1, ih _ f2, houtHalf, Nat.shiftLeft_eq, hpow]
      change packed w1 (2 ^ (k + dL)) f + packed w1 (2 ^ (k + dL)) _ * (2 ^ (w1 * 2 ^ (k + dL))) =
        packed w1 (2 ^ (k + dL) + 2 ^ (k + dL)) f
      rw [pow_mul, Nat.mul_comm _ ((2 ^ w1) ^ 2 ^ (k + dL))]
      exact (Ap2PowWords.split (2 ^ w1) (2 ^ (k + dL)) (2 ^ (k + dL)) f).symm

private theorem expandLeaf_branch (steps : List (ℕ × ℕ)) (dL d w0 w1 : ℕ)
    (hdL : 0 < dL) (hw1 : 0 < w1) (hw : w0 ≤ w1)
    (hsteps : steps = buildExpandSteps dL (w0 <<< (dL - 1)) (w1 <<< (dL - 1)) 1)
    (hd : ¬ d ≤ dL) (f : ℕ → ℕ) (fit : Fits w0 (2 ^ d) f) :
    expandTreeZ steps (w0 <<< dL) (w1 <<< dL) (d - dL) (packed w0 (2 ^ d) f) = packed w1 (2 ^ d) f := by
  have hk : d - dL + dL = d := by omega
  have hfit : Fits w0 (2 ^ (d - dL + dL)) f := hk.symm ▸ fit
  have htr := expandTreeZ_eq steps dL w0 w1 hdL hw1 hw hsteps (d - dL) f hfit
  rw [hk] at htr
  exact htr

theorem expandPow2Fast_eq (d w0 w1 : ℕ) (hw1 : 0 < w1) (hw : w0 ≤ w1) (f : ℕ → ℕ) (fit : Fits w0 (2 ^ d) f) :
    expandPow2Fast d w0 w1 (packed w0 (2 ^ d) f) = packed w1 (2 ^ d) f := by
  unfold expandPow2Fast expandLeafSpec
  by_cases h1 : w0 = 8 ∧ w1 = 44
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    split_ifs with hd
    · exact expandPow2Direct_eq d 8 44 hw1 hw f fit
    · exact expandLeaf_branch expSteps_8_44_12.1 12 d 8 44 (by decide) hw1 hw expSteps_8_44_12.2 hd f fit
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w0 = 8 ∧ w1 = 96
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      split_ifs with hd
      · exact expandPow2Direct_eq d 8 96 hw1 hw f fit
      · exact expandLeaf_branch expSteps_8_96_12.1 12 d 8 96 (by decide) hw1 hw expSteps_8_96_12.2 hd f fit
    · simp only [h2, ↓reduceIte]
      by_cases h3 : w0 = 8 ∧ w1 = 16
      · rcases h3 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        split_ifs with hd
        · exact expandPow2Direct_eq d 8 16 hw1 hw f fit
        · exact expandLeaf_branch expSteps_8_16_12.1 12 d 8 16 (by decide) hw1 hw expSteps_8_16_12.2 hd f fit
      · simp only [h3, ↓reduceIte]
        by_cases h4 : w0 = 16 ∧ w1 = 44
        · rcases h4 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          split_ifs with hd
          · exact expandPow2Direct_eq d 16 44 hw1 hw f fit
          · exact expandLeaf_branch expSteps_16_44_12.1 12 d 16 44 (by decide) hw1 hw expSteps_16_44_12.2 hd f fit
        · simp only [h4, ↓reduceIte]
          by_cases h5 : w0 = 30 ∧ w1 = 44
          · rcases h5 with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            split_ifs with hd
            · exact expandPow2Direct_eq d 30 44 hw1 hw f fit
            · exact expandLeaf_branch expSteps_30_44_12.1 12 d 30 44 (by decide) hw1 hw expSteps_30_44_12.2 hd f fit
          · simp only [h5, ↓reduceIte]
            by_cases h6 : w0 = 44 ∧ w1 = 96
            · rcases h6 with ⟨rfl, rfl⟩
              simp only [and_self, ↓reduceIte]
              split_ifs with hd
              · exact expandPow2Direct_eq d 44 96 hw1 hw f fit
              · exact expandLeaf_branch expSteps_44_96_10.1 10 d 44 96 (by decide) hw1 hw expSteps_44_96_10.2 hd f fit
            · simp only [h6, ↓reduceIte]
              exact expandPow2Direct_eq d w0 w1 hw1 hw f fit

theorem expandPow2Fast_n {d w0 w1 n : ℕ} (hw1 : 0 < w1) (hw : w0 ≤ w1) (hn : n ≤ 2 ^ d)
    (f : ℕ → ℕ) (fit : Fits w0 n f) :
    expandPow2Fast d w0 w1 (packed w0 n f) = packed w1 n f := by
  rw [← padded w0 n (2 ^ d) f hn, expandPow2Fast_eq d w0 w1 hw1 hw _ (fits_pad fit), padded w1 n _ f hn]

theorem expandTwoFast_eq (d1 d0 w0 w1 : ℕ) (hw1 : 0 < w1) (hw : w0 ≤ w1) (f : ℕ → ℕ)
    (fit : Fits w0 (2 ^ d1 + 2 ^ d0) f) :
    expandTwoFast d1 d0 w0 w1 (packed w0 (2 ^ d1 + 2 ^ d0) f) = packed w1 (2 ^ d1 + 2 ^ d0) f := by
  have f1 : Fits w0 (2 ^ d1) f := fun i hi => fit i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  have f2 : Fits w0 (2 ^ d0) (fun j => f (2 ^ d1 + j)) := fun j hj => fit (2 ^ d1 + j) (Nat.add_lt_add_left hj _)
  have hsp1 := Ap2PowWords.split (2 ^ w0) (2 ^ d1) (2 ^ d0) f
  have hlow : word (2 ^ w0) (2 ^ d1) f < 2 ^ (w0 * 2 ^ d1) := packed_lt w0 (2 ^ d1) f f1
  have hhi : (packed w0 (2 ^ d1 + 2 ^ d0) f) >>> (w0 <<< d1) =
      packed w0 (2 ^ d0) (fun j => f (2 ^ d1 + j)) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    change word (2 ^ w0) (2 ^ d1 + 2 ^ d0) f / 2 ^ (w0 * 2 ^ d1) = _
    rw [hsp1, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w0)),
      Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
  have hlo : packed w0 (2 ^ d1 + 2 ^ d0) f - ((packed w0 (2 ^ d1 + 2 ^ d0) f >>> (w0 <<< d1)) <<< (w0 <<< d1)) =
      packed w0 (2 ^ d1) f := by
    rw [hhi, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    change word (2 ^ w0) (2 ^ d1 + 2 ^ d0) f - _ * 2 ^ (w0 * 2 ^ d1) = _
    rw [hsp1, pow_mul, Nat.mul_comm _ ((2 ^ w0) ^ 2 ^ d1), Nat.add_sub_cancel]
  unfold expandTwoFast
  dsimp only
  rw [hlo, hhi, expandPow2Fast_eq d1 w0 w1 hw1 hw f f1, expandPow2Fast_eq d0 w0 w1 hw1 hw _ f2,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  change packed w1 (2 ^ d1) f + packed w1 (2 ^ d0) _ * (2 ^ (w1 * 2 ^ d1)) = packed w1 (2 ^ d1 + 2 ^ d0) f
  rw [pow_mul, Nat.mul_comm _ ((2 ^ w1) ^ 2 ^ d1)]
  exact (Ap2PowWords.split (2 ^ w1) (2 ^ d1) (2 ^ d0) f).symm

/-- Tail-recursive `repetitions` builder for bottom-up `compactV2`. -/
def buildReps : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | 1, _, rep, acc => rep :: acc
  | k + 2, span, rep, acc =>
    let half := span >>> 1
    buildReps (k + 1) half (rep + (rep <<< half)) (rep :: acc)

def compactAux : ℕ → ℕ → List ℕ → ℕ → ℕ
  | _, _, [], x => x
  | w, h, rep :: reps, x =>
    let mk := (rep <<< h) - rep
    let lo := x &&& mk
    let y := lo + ((x - lo) >>> (w - h))
    compactAux (2 * w) (2 * h) reps y

def buildCompSteps : ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | _, _, [] => []
  | w, h, rep :: reps => ((rep <<< h) - rep, w - h) :: buildCompSteps (2 * w) (2 * h) reps

def applyCompSteps : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | step :: rest, x =>
    let lo := x &&& step.1
    applyCompSteps rest (lo + ((x - lo) >>> step.2))

theorem applyCompSteps_buildCompSteps (w h : ℕ) (reps : List ℕ) (x : ℕ) :
    applyCompSteps (buildCompSteps w h reps) x = compactAux w h reps x := by
  induction reps generalizing w h x with
  | nil => rfl
  | cons rep reps ih =>
    rw [buildCompSteps, applyCompSteps, compactAux]
    exact ih (2 * w) (2 * h) _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def compSteps_176_44_12 : {s : List (ℕ × ℕ) // s = buildCompSteps 176 44 (buildReps 12 (176 <<< 12) 1 [])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def compSteps_704_44_10 : {s : List (ℕ × ℕ) // s = buildCompSteps 704 44 (buildReps 10 (704 <<< 10) 1 [])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def compSteps_2816_44_8 : {s : List (ℕ × ℕ) // s = buildCompSteps 2816 44 (buildReps 8 (2816 <<< 8) 1 [])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def compSteps_11264_44_6 : {s : List (ℕ × ℕ) // s = buildCompSteps 11264 44 (buildReps 6 (11264 <<< 6) 1 [])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

def compactLeafSpec (w h : ℕ) : Option (ℕ × List (ℕ × ℕ)) :=
  if w = 176 ∧ h = 44 then some (12, compSteps_176_44_12.1)
  else if w = 704 ∧ h = 44 then some (10, compSteps_704_44_10.1)
  else if w = 2816 ∧ h = 44 then some (8, compSteps_2816_44_8.1)
  else if w = 11264 ∧ h = 44 then some (6, compSteps_11264_44_6.1)
  else none

def compactTreeZ (steps : List (ℕ × ℕ)) (inLeaf outLeaf : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x == 0 then 0 else applyCompSteps steps x
  | d + 1, x =>
    if x == 0 then 0
    else
      let inHalf := inLeaf <<< d
      let outHalf := outLeaf <<< d
      let hi := x >>> inHalf
      let lo := x - (hi <<< inHalf)
      compactTreeZ steps inLeaf outLeaf d lo + (compactTreeZ steps inLeaf outLeaf d hi <<< outHalf)

def compactV2Direct (d w h x : ℕ) : ℕ :=
  compactAux w h (buildReps d (w <<< d) 1 []) x

def compactV2 (d w h x : ℕ) : ℕ :=
  match compactLeafSpec w h with
  | some (dL, steps) =>
    if d ≤ dL then compactV2Direct d w h x
    else compactTreeZ steps (w <<< dL) (h <<< dL) (d - dL) x
  | none => compactV2Direct d w h x

private noncomputable def compactBlock (w h : ℕ) (f : ℕ → ℕ) (b r : ℕ) : ℕ :=
  packed (2 * (w * 2 ^ b)) (2 ^ r)
    (fun i => packed h (2 ^ b) (fun t => f ((2 * i) * 2 ^ b + t)) +
              packed h (2 ^ b) (fun t => f ((2 * i + 1) * 2 ^ b + t)) * 2 ^ (w * 2 ^ b))

private theorem compactBlock_step {w h : ℕ} (hh : 0 < h) (hw : h ≤ w) (f : ℕ → ℕ) (b r : ℕ)
    (fit : Fits h (2 ^ (b + 1 + r)) f) :
    stepCompactChunk (w * 2 ^ b) (h * 2 ^ b) (repetitions (2 * (w * 2 ^ b)) r) (compactBlock w h f b r) =
      match r with
      | 0 => packed h (2 ^ (b + 1)) f
      | r' + 1 => compactBlock w h f (b + 1) r' := by
  let A := fun i => packed h (2 ^ b) (fun t => f ((2 * i) * 2 ^ b + t))
  let B := fun i => packed h (2 ^ b) (fun t => f ((2 * i + 1) * 2 ^ b + t))
  have hA : Fits (h * 2 ^ b) (2 ^ r) A := fun i hi => by
    dsimp [A]
    exact packed_lt h (2 ^ b) _ fun t ht => by
      apply fit
      calc (2 * i) * 2 ^ b + t < (2 * i) * 2 ^ b + 2 ^ b := Nat.add_lt_add_left ht _
        _ = (2 * i + 1) * 2 ^ b := by ring
        _ ≤ (2 * 2 ^ r) * 2 ^ b := Nat.mul_le_mul_right (2 ^ b) (by omega)
        _ = 2 ^ (b + 1 + r) := by rw [pow_add, pow_add, pow_one]; ring
  have hB : Fits (h * 2 ^ b) (2 ^ r) B := fun i hi => by
    dsimp [B]
    exact packed_lt h (2 ^ b) _ fun t ht => by
      apply fit
      calc (2 * i + 1) * 2 ^ b + t < (2 * i + 1) * 2 ^ b + 2 ^ b := Nat.add_lt_add_left ht _
        _ = (2 * i + 2) * 2 ^ b := by ring
        _ ≤ (2 * 2 ^ r) * 2 ^ b := Nat.mul_le_mul_right (2 ^ b) (by omega)
        _ = 2 ^ (b + 1 + r) := by rw [pow_add, pow_add, pow_one]; ring
  have hst := stepCompactChunk_eq (w := w * 2 ^ b) (h := h * 2 ^ b) (Nat.mul_pos hh (Nat.two_pow_pos b))
    (Nat.mul_le_mul_right _ hw) r A B hA hB
  change stepCompactChunk (w * 2 ^ b) (h * 2 ^ b) (repetitions (2 * (w * 2 ^ b)) r)
      (packed (2 * (w * 2 ^ b)) (2 ^ r) (fun i => A i + B i * 2 ^ (w * 2 ^ b))) = _
  rw [hst]
  have hAB : ∀ i, A i + B i * 2 ^ (h * 2 ^ b) = packed h (2 ^ (b + 1)) (fun t => f (i * 2 ^ (b + 1) + t)) := by
    intro i
    have hsp := Ap2PowWords.split (2 ^ h) (2 ^ b) (2 ^ b) (fun t => f (i * 2 ^ (b + 1) + t))
    have hadd2 : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by rw [pow_succ]; ring
    change packed h (2 ^ b) (fun t => f ((2 * i) * 2 ^ b + t)) +
        packed h (2 ^ b) (fun t => f ((2 * i + 1) * 2 ^ b + t)) * 2 ^ (h * 2 ^ b) = _
    change _ = word (2 ^ h) (2 ^ (b + 1)) (fun t => f (i * 2 ^ (b + 1) + t))
    conv_rhs => arg 2; rw [← hadd2]
    rw [hsp]
    conv_rhs => rw [← pow_mul, Nat.mul_comm (2 ^ (h * _))]
    have h1 : (fun t => f ((2 * i) * 2 ^ b + t)) = (fun t => f (i * 2 ^ (b + 1) + t)) := by
      funext t; congr 1; rw [pow_succ']; ring
    have h2 : (fun t => f ((2 * i + 1) * 2 ^ b + t)) = (fun t => f (i * 2 ^ (b + 1) + (2 ^ b + t))) := by
      funext t; congr 1; rw [pow_succ']; ring
    rw [h1, h2]
  cases r with
  | zero =>
    dsimp only
    conv_lhs => simp only [pow_zero, packed, word, Finset.range_one, Finset.sum_singleton, mul_one]
    simpa only [Nat.zero_mul, Nat.zero_add] using hAB 0
  | succ r' =>
    dsimp only [compactBlock]
    rw [pow_succ', pairs (2 * (w * 2 ^ b)) (2 ^ r')]
    have hw2 : 2 * (w * 2 ^ b) = w * 2 ^ (b + 1) := by rw [pow_succ']; ring
    have hmul2 : 2 * (w * 2 ^ (b + 1)) = 2 * (2 * (w * 2 ^ b)) := by rw [hw2]
    rw [hmul2]
    refine pack_congr (2 * (2 * (w * 2 ^ b))) (2 ^ r') fun i _ => ?_
    rw [hAB (2 * i), hAB (2 * i + 1), hw2]

private theorem compactAux_buildReps {w h : ℕ} (hh : 0 < h) (hw : h ≤ w) (f : ℕ → ℕ) (m : ℕ) :
    ∀ b r acc,
      Fits h (2 ^ (b + m + 1 + r)) f →
      compactAux (w * 2 ^ b) (h * 2 ^ b)
          (buildReps (m + 1) (2 * (w * 2 ^ (b + m))) (repetitions (2 * (w * 2 ^ (b + m))) r) acc)
          (compactBlock w h f b (r + m)) =
        match r with
        | 0 => compactAux (w * 2 ^ (b + m + 1)) (h * 2 ^ (b + m + 1)) acc (packed h (2 ^ (b + m + 1)) f)
        | r' + 1 => compactAux (w * 2 ^ (b + m + 1)) (h * 2 ^ (b + m + 1)) acc (compactBlock w h f (b + m + 1) r') := by
  induction m with
  | zero =>
    intro b r acc fit
    simp only [Nat.add_zero, buildReps, compactAux]
    have hst := compactBlock_step (w := w) (h := h) hh hw f b r (by simpa using fit)
    change compactAux (2 * (w * 2 ^ b)) (2 * (h * 2 ^ b)) acc
        (stepCompactChunk (w * 2 ^ b) (h * 2 ^ b) (repetitions (2 * (w * 2 ^ b)) r) (compactBlock w h f b r)) = _
    rw [hst]
    cases r with
    | zero => simp [show 2 * (w * 2 ^ b) = w * 2 ^ (b + 1) by rw [pow_succ']; ring,
                    show 2 * (h * 2 ^ b) = h * 2 ^ (b + 1) by rw [pow_succ']; ring]
    | succ r' => simp [show 2 * (w * 2 ^ b) = w * 2 ^ (b + 1) by rw [pow_succ']; ring,
                       show 2 * (h * 2 ^ b) = h * 2 ^ (b + 1) by rw [pow_succ']; ring]
  | succ m ih =>
    intro b r acc fit
    let span := 2 * (w * 2 ^ (b + (m + 1)))
    let half := span >>> 1
    let repOuter := repetitions span r
    have hhalf : half = 2 * (w * 2 ^ (b + m)) := by
      dsimp [half, span]
      rw [Nat.shiftRight_eq_div_pow, pow_one, show b + (m + 1) = (b + m) + 1 by omega, pow_succ',
        show 2 * (w * (2 * 2 ^ (b + m))) = (2 * (w * 2 ^ (b + m))) * 2 by ring,
        Nat.mul_div_cancel _ (by decide)]
    have hrep : repOuter + (repOuter <<< half) = repetitions (2 * (w * 2 ^ (b + m))) (r + 1) := by
      dsimp [repOuter, span]
      have hsp : 2 * (w * 2 ^ (b + (m + 1))) = 2 * (2 * (w * 2 ^ (b + m))) := by
        rw [show b + (m + 1) = (b + m) + 1 by omega, pow_succ']; ring
      rw [hhalf, hsp]
      have hwpos : 0 < 2 * (w * 2 ^ (b + m)) := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.lt_of_lt_of_le hh hw) (Nat.two_pow_pos _))
      exact rep_step_eq (2 * (w * 2 ^ (b + m))) r hwpos
    change compactAux (w * 2 ^ b) (h * 2 ^ b)
        (buildReps (m + 1) half (repOuter + (repOuter <<< half)) (repOuter :: acc))
        (compactBlock w h f b (r + (m + 1))) = _
    rw [hrep, hhalf, show r + (m + 1) = (r + 1) + m by omega]
    have hfit' : Fits h (2 ^ (b + m + 1 + (r + 1))) f := by
      rw [show b + m + 1 + (r + 1) = b + (m + 1) + 1 + r by omega]; exact fit
    have hrec := ih b (r + 1) (repOuter :: acc) hfit'
    rw [hrec]
    dsimp only [compactAux]
    have hbm1 : b + m + 1 = b + (m + 1) := by omega
    have hst := compactBlock_step (w := w) (h := h) hh hw f (b + m + 1) r
      (by rw [show b + m + 1 + 1 + r = b + (m + 1) + 1 + r by omega]; exact fit)
    change compactAux (2 * (w * 2 ^ (b + m + 1))) (2 * (h * 2 ^ (b + m + 1))) acc
        (stepCompactChunk (w * 2 ^ (b + m + 1)) (h * 2 ^ (b + m + 1)) repOuter (compactBlock w h f (b + m + 1) r)) = _
    have hrep_eq : repOuter = repetitions (2 * (w * 2 ^ (b + m + 1))) r := by
      dsimp [repOuter, span]; rw [hbm1]
    rw [hrep_eq, hst]
    have hw2 : 2 * (w * 2 ^ (b + m + 1)) = w * 2 ^ (b + (m + 1) + 1) := by
      rw [show b + (m + 1) + 1 = (b + m + 1) + 1 by omega, pow_succ']; ring
    have hh2 : 2 * (h * 2 ^ (b + m + 1)) = h * 2 ^ (b + (m + 1) + 1) := by
      rw [show b + (m + 1) + 1 = (b + m + 1) + 1 by omega, pow_succ']; ring
    cases r with
    | zero =>
      dsimp only
      rw [hw2, hh2, show b + m + 1 + 1 = b + (m + 1) + 1 by omega]
    | succ r' =>
      dsimp only
      rw [hw2, hh2, show b + m + 1 + 1 = b + (m + 1) + 1 by omega]

theorem compactV2Direct_eq (d w h : ℕ) (hw : 0 < w) (hh : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2 ^ d) f) :
    compactV2Direct d w h (packed w (2 ^ d) f) = packed h (2 ^ d) f := by
  by_cases hh0 : h = 0
  · subst hh0
    have hf0 : ∀ i < 2 ^ d, f i = 0 := fun i hi => Nat.lt_one_iff.mp (by simpa using fit i hi)
    have hp0 : packed w (2 ^ d) f = 0 := by
      apply Finset.sum_eq_zero; intro i hi; simp [hf0 i (mem_range.mp hi)]
    have hp1 : packed 0 (2 ^ d) f = 0 := by
      apply Finset.sum_eq_zero; intro i hi; simp [hf0 i (mem_range.mp hi)]
    have haux0 : ∀ reps w0, compactAux w0 0 reps 0 = 0 := fun reps => by
      induction reps with
      | nil => intro w0; simp [compactAux]
      | cons r rs ih =>
        intro w0
        dsimp [compactAux]
        simp only [Nat.sub_self, Nat.and_zero, Nat.zero_add, Nat.zero_shiftRight, Nat.sub_zero]
        exact ih (2 * w0)
    rw [compactV2Direct, hp0, hp1, haux0]
  · have hh_pos : 0 < h := by omega
    cases d with
    | zero =>
      simp only [compactV2Direct, buildReps, compactAux, pow_zero, packed, word, Finset.range_one, Finset.sum_singleton, mul_one]
    | succ m =>
      unfold compactV2Direct
      have hspan : w <<< (m + 1) = 2 * (w * 2 ^ m) := by
        rw [Nat.shiftLeft_eq, pow_succ']; ring
      have hblk : compactBlock w h f 0 m = packed w (2 ^ (m + 1)) f := by
        have heq : compactBlock w h f 0 m =
            packed (2 * w) (2 ^ m) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w) := by
          dsimp [compactBlock]
          simp only [pow_zero, Nat.mul_one]
          refine pack_congr (2 * w) (2 ^ m) fun i _ => ?_
          simp only [packed, word, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.mul_one, Nat.add_zero]
        rw [heq, ← pairs w (2 ^ m) f, ← pow_succ']
      have hrep1 : (1 : ℕ) = repetitions (2 * (w * 2 ^ (0 + m))) 0 := rfl
      rw [hspan, ← hblk]
      have h0 : w = w * 2 ^ 0 := by simp
      have hh0' : h = h * 2 ^ 0 := by simp
      conv_lhs =>
        arg 1; rw [h0]
      conv_lhs =>
        arg 2; rw [hh0']
      have hbm : 2 * (w * 2 ^ m) = 2 * (w * 2 ^ (0 + m)) := by simp
      have hblk0 : compactBlock w h f 0 m = compactBlock w h f 0 (0 + m) := by simp
      rw [hbm, hrep1, hblk0]
      have hres := compactAux_buildReps hh_pos hh f m 0 0 [] (by simpa using fit)
      simpa only [Nat.zero_add, pow_zero, Nat.mul_one, repetitions, compactAux] using hres

private theorem compactTreeZ_eq (steps : List (ℕ × ℕ)) (dL w h : ℕ)
    (hw : 0 < w) (hh : h ≤ w)
    (hsteps : steps = buildCompSteps w h (buildReps dL (w <<< dL) 1 [])) :
    ∀ (k : ℕ) (f : ℕ → ℕ), Fits h (2 ^ (k + dL)) f →
      compactTreeZ steps (w <<< dL) (h <<< dL) k (packed w (2 ^ (k + dL)) f) = packed h (2 ^ (k + dL)) f := by
  intro k
  induction k with
  | zero =>
    intro f fit
    simp only [Nat.zero_add] at fit ⊢
    by_cases hx : packed w (2 ^ dL) f = 0
    · simp only [compactTreeZ, hx, beq_self_eq_true, ↓reduceIte]
      exact (packed_eq_zero_of_packed_zero hx).symm
    · simp only [compactTreeZ, beq_iff_eq, hx, ↓reduceIte, hsteps, applyCompSteps_buildCompSteps]
      exact compactV2Direct_eq dL w h hw hh f fit
  | succ k ih =>
    intro f fit
    by_cases hx : packed w (2 ^ (k + 1 + dL)) f = 0
    · simp only [compactTreeZ, hx, beq_self_eq_true, ↓reduceIte]
      exact (packed_eq_zero_of_packed_zero hx).symm
    · have hpow : 2 ^ (k + 1 + dL) = 2 ^ (k + dL) + 2 ^ (k + dL) := by
        rw [show k + 1 + dL = (k + dL) + 1 by omega, pow_succ]; ring
      have f1 : Fits h (2 ^ (k + dL)) f := fun i hi => fit i (hpow ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
      have f2 : Fits h (2 ^ (k + dL)) (fun j => f (2 ^ (k + dL) + j)) := fun j hj =>
        fit (2 ^ (k + dL) + j) (hpow ▸ Nat.add_lt_add_left hj _)
      have hw_le : 2 ^ h ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hh
      have f1_w : Fits w (2 ^ (k + dL)) f := fun i hi => lt_of_lt_of_le (f1 i hi) hw_le
      have hsp1 := Ap2PowWords.split (2 ^ w) (2 ^ (k + dL)) (2 ^ (k + dL)) f
      have hlow : word (2 ^ w) (2 ^ (k + dL)) f < 2 ^ (w * 2 ^ (k + dL)) := packed_lt w (2 ^ (k + dL)) f f1_w
      have hinHalf : (w <<< dL) <<< k = w * 2 ^ (k + dL) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add]; ring
      have houtHalf : (h <<< dL) <<< k = h * 2 ^ (k + dL) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add]; ring
      have hhi : (packed w (2 ^ (k + 1 + dL)) f) >>> ((w <<< dL) <<< k) =
          packed w (2 ^ (k + dL)) (fun j => f (2 ^ (k + dL) + j)) := by
        rw [hinHalf, Nat.shiftRight_eq_div_pow, hpow]
        change word (2 ^ w) (2 ^ (k + dL) + 2 ^ (k + dL)) f / 2 ^ (w * 2 ^ (k + dL)) = _
        rw [hsp1, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
          Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
      have hlo : packed w (2 ^ (k + 1 + dL)) f -
          ((packed w (2 ^ (k + 1 + dL)) f >>> ((w <<< dL) <<< k)) <<< ((w <<< dL) <<< k)) =
          packed w (2 ^ (k + dL)) f := by
        rw [hhi, hinHalf, Nat.shiftLeft_eq, hpow]
        change word (2 ^ w) (2 ^ (k + dL) + 2 ^ (k + dL)) f - _ * 2 ^ (w * 2 ^ (k + dL)) = _
        rw [hsp1, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ 2 ^ (k + dL)), Nat.add_sub_cancel]
      unfold compactTreeZ
      simp only [beq_iff_eq, hx, ↓reduceIte]
      rw [hlo, hhi, ih f f1, ih _ f2, houtHalf, Nat.shiftLeft_eq, hpow]
      change packed h (2 ^ (k + dL)) f + packed h (2 ^ (k + dL)) _ * (2 ^ (h * 2 ^ (k + dL))) =
        packed h (2 ^ (k + dL) + 2 ^ (k + dL)) f
      rw [pow_mul, Nat.mul_comm _ ((2 ^ h) ^ 2 ^ (k + dL))]
      exact (Ap2PowWords.split (2 ^ h) (2 ^ (k + dL)) (2 ^ (k + dL)) f).symm

private theorem compactLeaf_branch (steps : List (ℕ × ℕ)) (dL d w h : ℕ)
    (hw : 0 < w) (hh : h ≤ w)
    (hsteps : steps = buildCompSteps w h (buildReps dL (w <<< dL) 1 []))
    (hd : ¬ d ≤ dL) (f : ℕ → ℕ) (fit : Fits h (2 ^ d) f) :
    compactTreeZ steps (w <<< dL) (h <<< dL) (d - dL) (packed w (2 ^ d) f) = packed h (2 ^ d) f := by
  have hk : d - dL + dL = d := by omega
  have hfit : Fits h (2 ^ (d - dL + dL)) f := hk.symm ▸ fit
  have htr := compactTreeZ_eq steps dL w h hw hh hsteps (d - dL) f hfit
  rw [hk] at htr
  exact htr

theorem compactV2_eq (d w h : ℕ) (hw : 0 < w) (hh : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2 ^ d) f) :
    compactV2 d w h (packed w (2 ^ d) f) = packed h (2 ^ d) f := by
  unfold compactV2 compactLeafSpec
  by_cases h1 : w = 176 ∧ h = 44
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    split_ifs with hd
    · exact compactV2Direct_eq d 176 44 hw hh f fit
    · exact compactLeaf_branch compSteps_176_44_12.1 12 d 176 44 hw hh compSteps_176_44_12.2 hd f fit
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w = 704 ∧ h = 44
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      split_ifs with hd
      · exact compactV2Direct_eq d 704 44 hw hh f fit
      · exact compactLeaf_branch compSteps_704_44_10.1 10 d 704 44 hw hh compSteps_704_44_10.2 hd f fit
    · simp only [h2, ↓reduceIte]
      by_cases h3 : w = 2816 ∧ h = 44
      · rcases h3 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        split_ifs with hd
        · exact compactV2Direct_eq d 2816 44 hw hh f fit
        · exact compactLeaf_branch compSteps_2816_44_8.1 8 d 2816 44 hw hh compSteps_2816_44_8.2 hd f fit
      · simp only [h3, ↓reduceIte]
        by_cases h4 : w = 11264 ∧ h = 44
        · rcases h4 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          split_ifs with hd
          · exact compactV2Direct_eq d 11264 44 hw hh f fit
          · exact compactLeaf_branch compSteps_11264_44_6.1 6 d 11264 44 hw hh compSteps_11264_44_6.2 hd f fit
        · simp only [h4, ↓reduceIte]
          exact compactV2Direct_eq d w h hw hh f fit

theorem compactV2_n {d w h n : ℕ} (hw : 0 < w) (hh : h ≤ w) (hn : n ≤ 2 ^ d)
    (f : ℕ → ℕ) (fit : Fits h n f) :
    compactV2 d w h (packed w n f) = packed h n f := by
  rw [← padded w n (2 ^ d) f hn, ← padded h n (2 ^ d) f hn]
  exact compactV2_eq d w h hw hh _ (fits_pad fit)

end Ap2PowDilate

namespace Ap2PowIntPoly
open Finset Ap2PowWords Ap2PowMomentLaw

def InBounds (W n : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ i < n, -(2 ^ (W - 1) : ℤ) ≤ f i ∧ f i < (2 ^ (W - 1) : ℤ)

def bias (W n : ℕ) : ℕ := ones W n * (1 <<< (W - 1))
def halfBias (W n : ℕ) : ℕ := ones W n * (1 <<< (W - 2))

def encZ (W n : ℕ) (f : ℕ → ℤ) : ℕ :=
  packed W n (fun i => (f i + (2 ^ (W - 1) : ℤ)).toNat)

def evalZ (W n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, f i * ((2 : ℤ) ^ W) ^ i

theorem bias_eq (W n : ℕ) (hW : 1 ≤ W) :
    bias W n = packed W n (fun _ => 2 ^ (W - 1)) := by
  rw [bias, Nat.one_shiftLeft, constant_eq W n (2 ^ (W - 1)) (by omega)]

theorem halfBias_eq (W n : ℕ) (hW : 2 ≤ W) :
    halfBias W n = packed W n (fun _ => 2 ^ (W - 2)) := by
  rw [halfBias, Nat.one_shiftLeft, constant_eq W n (2 ^ (W - 2)) (by omega)]

theorem two_mul_halfBias (W n : ℕ) (hW : 2 ≤ W) : 2 * halfBias W n = bias W n := by
  rw [halfBias_eq W n hW, bias_eq W n (by omega), scale_pack]
  exact pack_congr W n fun _ _ => by
    rw [show W - 1 = (W - 2) + 1 by omega, pow_succ]; ring

theorem encZ_fits {W n : ℕ} (hW : 2 ≤ W) {f : ℕ → ℤ} (hf : InBounds W n f) :
    Fits W n (fun i => (f i + (2 ^ (W - 1) : ℤ)).toNat) := by
  intro i hi
  obtain ⟨hl, hu⟩ := hf i hi
  have h2W : (2 : ℤ) ^ W = 2 * (2 ^ (W - 1) : ℤ) := by
    rw [show W = (W - 1) + 1 by omega, pow_succ']; rfl
  have hpos : (0 : ℤ) ≤ f i + (2 ^ (W - 1) : ℤ) := by linarith
  have hlt : f i + (2 ^ (W - 1) : ℤ) < (2 ^ W : ℤ) := by linarith [h2W]
  exact_mod_cast (by rw [Int.toNat_of_nonneg hpos]; exact hlt : ((f i + 2 ^ (W - 1)).toNat : ℤ) < 2 ^ W)

theorem encZ_lt {W n : ℕ} (hW : 2 ≤ W) {f : ℕ → ℤ} (hf : InBounds W n f) :
    encZ W n f < 2 ^ (W * n) :=
  packed_lt W n _ (encZ_fits hW hf)

theorem encZ_cast {W n : ℕ} (hW : 1 ≤ W) {f : ℕ → ℤ} (hf : InBounds W n f) :
    (encZ W n f : ℤ) = evalZ W n f + (bias W n : ℤ) := by
  rw [encZ, bias_eq W n hW]
  simp only [packed, word, evalZ]
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hl, _⟩ := hf i (mem_range.mp hi)
  have hnn : 0 ≤ f i + (2 ^ (W - 1) : ℤ) := by linarith
  push_cast
  rw [Int.toNat_of_nonneg hnn]
  ring

theorem evalZ_inj {W n : ℕ} (hW : 1 ≤ W) {f g : ℕ → ℤ}
    (hf : InBounds W n f) (hg : InBounds W n g) (heq : evalZ W n f = evalZ W n g) :
    ∀ i < n, f i = g i := by
  have hc1 := encZ_cast hW hf
  have hc2 := encZ_cast hW hg
  have henc : encZ W n f = encZ W n g := by omega
  have hpos : ∀ i < n, f i + (2 ^ (W - 1) : ℤ) = g i + (2 ^ (W - 1) : ℤ) := by
    intro i hi
    have h2W : (2 : ℤ) ^ W = 2 * (2 ^ (W - 1) : ℤ) := by
      rw [show W = (W - 1) + 1 by omega, pow_succ']; rfl
    have lf : (f i + (2 ^ (W - 1) : ℤ)).toNat < 2 ^ W := by
      obtain ⟨l, u⟩ := hf i hi; zify; rw [Int.toNat_of_nonneg (by linarith)]; linarith [h2W]
    have lg : (g i + (2 ^ (W - 1) : ℤ)).toNat < 2 ^ W := by
      obtain ⟨l, u⟩ := hg i hi; zify; rw [Int.toNat_of_nonneg (by linarith)]; linarith [h2W]
    have hl := congrArg (lane W i) henc
    rw [encZ, encZ, lane_word W n _ (fun j hj => by
      obtain ⟨l, u⟩ := hf j hj; zify; rw [Int.toNat_of_nonneg (by linarith)]; linarith [h2W]) hi,
      lane_word W n _ (fun j hj => by
      obtain ⟨l, u⟩ := hg j hj; zify; rw [Int.toNat_of_nonneg (by linarith)]; linarith [h2W]) hi] at hl
    obtain ⟨l1, _⟩ := hf i hi
    obtain ⟨l2, _⟩ := hg i hi
    have e1 := Int.toNat_of_nonneg (show 0 ≤ f i + 2 ^ (W - 1) by linarith)
    have e2 := Int.toNat_of_nonneg (show 0 ≤ g i + 2 ^ (W - 1) by linarith)
    zify at hl; linarith
  intro i hi
  linarith [hpos i hi]

def addZ (b x y : ℕ) : ℕ := x + y - b
def subZ (b x y : ℕ) : ℕ := x + b - y
def ediv2Z (hb x : ℕ) : ℕ := (x >>> 1) + hb

theorem addZ_eq {W n : ℕ} (hW : 2 ≤ W) {f g : ℕ → ℤ}
    (hf : InBounds W n f) (hg : InBounds W n g)
    (hsum : InBounds W n (fun i => f i + g i)) :
    addZ (bias W n) (encZ W n f) (encZ W n g) = encZ W n (fun i => f i + g i) := by
  have ef : evalZ W n f + evalZ W n g = evalZ W n (fun i => f i + g i) := by
    simp only [evalZ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have c1 := encZ_cast (by omega : 1 ≤ W) hf
  have c2 := encZ_cast (by omega : 1 ≤ W) hg
  have c3 := encZ_cast (by omega : 1 ≤ W) hsum
  unfold addZ
  zify [show bias W n ≤ encZ W n f + encZ W n g by omega]
  linarith

theorem subZ_eq {W n : ℕ} (hW : 2 ≤ W) {f g : ℕ → ℤ}
    (hf : InBounds W n f) (hg : InBounds W n g)
    (hsub : InBounds W n (fun i => f i - g i)) :
    subZ (bias W n) (encZ W n f) (encZ W n g) = encZ W n (fun i => f i - g i) := by
  have ef : evalZ W n f - evalZ W n g = evalZ W n (fun i => f i - g i) := by
    simp only [evalZ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have c1 := encZ_cast (by omega : 1 ≤ W) hf
  have c2 := encZ_cast (by omega : 1 ≤ W) hg
  have c3 := encZ_cast (by omega : 1 ≤ W) hsub
  unfold subZ
  zify [show encZ W n g ≤ encZ W n f + bias W n by omega]
  linarith

theorem ediv2Z_eq {W n : ℕ} (hW : 2 ≤ W) {f : ℕ → ℤ}
    (hf : InBounds W n f) (heven : ∀ i < n, (2 : ℤ) ∣ f i) :
    ediv2Z (halfBias W n) (encZ W n f) = encZ W n (fun i => f i / 2) := by
  have hdiv : InBounds W n (fun i => f i / 2) := fun i hi => by
    obtain ⟨hl, hu⟩ := hf i hi
    obtain ⟨q, hq⟩ := heven i hi
    change -2 ^ (W - 1) ≤ f i / 2 ∧ f i / 2 < 2 ^ (W - 1)
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
    have hp : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by decide)
    omega
  have ef : evalZ W n f = 2 * evalZ W n (fun i => f i / 2) := by
    simp only [evalZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨q, hq⟩ := heven i (Finset.mem_range.mp hi)
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
    ring
  have c1 := encZ_cast (by omega : 1 ≤ W) hf
  have c2 := encZ_cast (by omega : 1 ≤ W) hdiv
  have h2hb := two_mul_halfBias W n hW
  have hbias_even : (2 : ℤ) ∣ (bias W n : ℤ) := ⟨(halfBias W n : ℤ), by exact_mod_cast h2hb.symm⟩
  have henc_even : (2 : ℤ) ∣ (encZ W n f : ℤ) := by
    rw [c1, ef]; exact dvd_add (dvd_mul_right _ _) hbias_even
  have hshr : ((encZ W n f >>> 1 : ℕ) : ℤ) = (encZ W n f : ℤ) / 2 := by
    rw [Nat.shiftRight_eq_div_pow, pow_one, Int.natCast_ediv]; norm_cast
  have hediv : 2 * ((encZ W n f : ℤ) / 2) = (encZ W n f : ℤ) := Int.mul_ediv_cancel' henc_even
  have hcast : ((ediv2Z (halfBias W n) (encZ W n f) : ℕ) : ℤ) =
      (encZ W n f : ℤ) / 2 + (halfBias W n : ℤ) := by
    simp only [ediv2Z, Nat.cast_add, hshr]
  zify
  rw [hcast]
  linarith [show (2 : ℤ) * (halfBias W n : ℤ) = (bias W n : ℤ) by exact_mod_cast h2hb]

def convZ (K : ℕ) (f g : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ range (min K (m + 1)), if m - i < K then f i * g (m - i) else 0

theorem bias_lt_two_pow {W n : ℕ} (hW : 1 ≤ W) : bias W n < 2 ^ (W * n) := by
  rw [bias_eq W n hW]
  exact packed_lt W n _ fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)

theorem evalZ_sum {W n : ℕ} {α : Type*} (s : Finset α) (F : α → ℕ → ℤ) :
    (∑ a ∈ s, evalZ W n (F a)) = evalZ W n (fun i => ∑ a ∈ s, F a i) := by
  simp only [evalZ, Finset.sum_mul]
  exact Finset.sum_comm

theorem evalZ_mul (W K : ℕ) (f g : ℕ → ℤ) :
    evalZ W K f * evalZ W K g = evalZ W (2 * K) (convZ K f g) := by
  let B : ℤ := (2 : ℤ) ^ W
  change (∑ i ∈ range K, f i * B ^ i) * (∑ j ∈ range K, g j * B ^ j) =
    ∑ m ∈ range (2 * K), convZ K f g m * B ^ m
  rw [Finset.sum_mul]
  have step1 : (∑ i ∈ range K, f i * B ^ i * ∑ j ∈ range K, g j * B ^ j) =
      ∑ i ∈ range K, ∑ j ∈ range K, (f i * g j) * B ^ (i + j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [step1]
  have step2 : ∀ m ∈ range (2 * K), convZ K f g m * B ^ m =
      ∑ i ∈ range K, ∑ j ∈ range K, if i + j = m then (f i * g j) * B ^ (i + j) else 0 := by
    intro m hm
    unfold convZ
    rw [Finset.sum_mul]
    have hsplit : (∑ i ∈ range K, if i < min K (m + 1) then
        (if m - i < K then f i * g (m - i) * B ^ m else 0) else 0) =
        ∑ i ∈ range (min K (m + 1)), (if m - i < K then f i * g (m - i) else 0) * B ^ m := by
      have hmin : min K (m + 1) ≤ K := min_le_left _ _
      rw [← Finset.sum_filter]
      have hf1 : (range K).filter (fun i => i < min K (m + 1)) = range (min K (m + 1)) := by
        ext i; simp only [mem_filter, mem_range]; omega
      rw [hf1]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [← hsplit]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiK : i < K := mem_range.mp hi
    by_cases him : i ≤ m
    · have hmin : i < min K (m + 1) := lt_min hiK (by omega)
      rw [if_pos hmin]
      by_cases hmj : m - i < K
      · rw [if_pos hmj]
        symm
        rw [Finset.sum_eq_single (m - i)]
        · rw [if_pos (by omega), show i + (m - i) = m by omega]
        · intro j _ hne; rw [if_neg (by omega)]
        · intro hnot; exfalso; exact hnot (mem_range.mpr hmj)
      · rw [if_neg hmj]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        have hjK := mem_range.mp hj
        rw [if_neg (by omega)]
    · have hmin : ¬ i < min K (m + 1) := by omega
      rw [if_neg hmin]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl step2]
  symm
  calc ∑ m ∈ range (2 * K), ∑ i ∈ range K, ∑ j ∈ range K,
        (if i + j = m then (f i * g j) * B ^ (i + j) else 0)
      = ∑ i ∈ range K, ∑ m ∈ range (2 * K), ∑ j ∈ range K,
          (if i + j = m then (f i * g j) * B ^ (i + j) else 0) := Finset.sum_comm
    _ = ∑ i ∈ range K, ∑ j ∈ range K, ∑ m ∈ range (2 * K),
          (if i + j = m then (f i * g j) * B ^ (i + j) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ range K, ∑ j ∈ range K, (f i * g j) * B ^ (i + j) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hiK := mem_range.mp hi
        have hjK := mem_range.mp hj
        rw [Finset.sum_eq_single (i + j)]
        · simp
        · intro m _ hne; simp [Ne.symm hne]
        · intro hnot; exfalso; exact hnot (mem_range.mpr (by omega))

def mulZ (biasK bias2K x y : ℕ) : ℕ :=
  let nx := Nat.blt x biasK
  let mx := if nx then biasK - x else x - biasK
  let ny := Nat.blt y biasK
  let my := if ny then biasK - y else y - biasK
  let prod := mx * my
  if nx == ny then bias2K + prod else bias2K - prod

theorem mulZ_eq {W K : ℕ} (hW : 2 ≤ W) {f g : ℕ → ℤ}
    (hf : InBounds W K f) (hg : InBounds W K g)
    (hprod : InBounds W (2 * K) (convZ K f g)) :
    mulZ (bias W K) (bias W (2 * K)) (encZ W K f) (encZ W K g) =
      encZ W (2 * K) (convZ K f g) := by
  have cf := encZ_cast (by omega : 1 ≤ W) hf
  have cg := encZ_cast (by omega : 1 ≤ W) hg
  have cp := encZ_cast (by omega : 1 ≤ W) hprod
  have hmul := evalZ_mul W K f g
  have htf : (true == false) = false := rfl
  have hft : (false == true) = false := rfl
  have htt : (true == true) = true := rfl
  have hff : (false == false) = true := rfl
  unfold mulZ
  dsimp only
  by_cases h1 : encZ W K f < bias W K <;> by_cases h2 : encZ W K g < bias W K
  · have hb1 : Nat.blt (encZ W K f) (bias W K) = true := Nat.blt_eq.mpr h1
    have hb2 : Nat.blt (encZ W K g) (bias W K) = true := Nat.blt_eq.mpr h2
    simp only [hb1, hb2, ↓reduceIte, htt]
    have hZ : (bias W K - encZ W K f : ℤ) * (bias W K - encZ W K g : ℤ) = evalZ W K f * evalZ W K g := by
      nlinarith [cf, cg]
    have hZ' : (((bias W K - encZ W K f) * (bias W K - encZ W K g) : ℕ) : ℤ) = evalZ W K f * evalZ W K g := by
      rw [Nat.cast_mul, Int.ofNat_sub h1.le, Int.ofNat_sub h2.le]; exact hZ
    zify; rw [Nat.cast_mul] at hZ'; linarith
  · have hb1 : Nat.blt (encZ W K f) (bias W K) = true := Nat.blt_eq.mpr h1
    have hb2 : Nat.blt (encZ W K g) (bias W K) = false := by
      cases hc : Nat.blt (encZ W K g) (bias W K); rfl; exfalso; exact h2 (Nat.blt_eq.mp hc)
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, htf]
    have hZ : (((bias W K - encZ W K f) * (encZ W K g - bias W K) : ℕ) : ℤ) = -(evalZ W K f * evalZ W K g) := by
      rw [Nat.cast_mul, Int.ofNat_sub h1.le, Int.ofNat_sub (Nat.le_of_not_lt h2)]; nlinarith [cf, cg]
    have hle : (bias W K - encZ W K f) * (encZ W K g - bias W K) ≤ bias W (2 * K) := by
      have hp0 : (0 : ℤ) ≤ encZ W (2 * K) (convZ K f g) := Int.natCast_nonneg _
      omega
    zify [hle]; rw [Nat.cast_mul] at hZ; linarith
  · have hb1 : Nat.blt (encZ W K f) (bias W K) = false := by
      cases hc : Nat.blt (encZ W K f) (bias W K); rfl; exfalso; exact h1 (Nat.blt_eq.mp hc)
    have hb2 : Nat.blt (encZ W K g) (bias W K) = true := Nat.blt_eq.mpr h2
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, hft]
    have hZ : (((encZ W K f - bias W K) * (bias W K - encZ W K g) : ℕ) : ℤ) = -(evalZ W K f * evalZ W K g) := by
      rw [Nat.cast_mul, Int.ofNat_sub (Nat.le_of_not_lt h1), Int.ofNat_sub h2.le]; nlinarith [cf, cg]
    have hle : (encZ W K f - bias W K) * (bias W K - encZ W K g) ≤ bias W (2 * K) := by
      have hp0 : (0 : ℤ) ≤ encZ W (2 * K) (convZ K f g) := Int.natCast_nonneg _
      omega
    zify [hle]; rw [Nat.cast_mul] at hZ; linarith
  · have hb1 : Nat.blt (encZ W K f) (bias W K) = false := by
      cases hc : Nat.blt (encZ W K f) (bias W K); rfl; exfalso; exact h1 (Nat.blt_eq.mp hc)
    have hb2 : Nat.blt (encZ W K g) (bias W K) = false := by
      cases hc : Nat.blt (encZ W K g) (bias W K); rfl; exfalso; exact h2 (Nat.blt_eq.mp hc)
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, hff]
    have hZ : (((encZ W K f - bias W K) * (encZ W K g - bias W K) : ℕ) : ℤ) = evalZ W K f * evalZ W K g := by
      rw [Nat.cast_mul, Int.ofNat_sub (Nat.le_of_not_lt h1), Int.ofNat_sub (Nat.le_of_not_lt h2)]; nlinarith [cf, cg]
    zify; rw [Nat.cast_mul] at hZ; linarith

def splitChunkZ (W K z : ℕ) : ℕ × ℕ :=
  let hi := z >>> (W * K)
  (z - (hi <<< (W * K)), hi)

theorem splitChunkZ_eq {W K : ℕ} (hW : 2 ≤ W) {f : ℕ → ℤ} (hf : InBounds W (2 * K) f) :
    splitChunkZ W K (encZ W (2 * K) f) = (encZ W K f, encZ W K (fun j => f (K + j))) := by
  have f1 : InBounds W K f := fun i hi => hf i (by omega)
  have f2 : InBounds W K (fun j => f (K + j)) := fun j hj => hf (K + j) (by omega)
  have hsp := Ap2PowWords.split (2 ^ W) K K (fun i => (f i + (2 ^ (W - 1) : ℤ)).toNat)
  have hlow : word (2 ^ W) K (fun i => (f i + (2 ^ (W - 1) : ℤ)).toNat) < 2 ^ (W * K) :=
    encZ_lt hW f1
  have hlow2 : word (2 ^ W) K (fun i => (f i + (2 ^ (W - 1) : ℤ)).toNat) < (2 ^ W) ^ K := by
    rw [← pow_mul]; exact hlow
  have hK2 : K + K = 2 * K := by omega
  have hhi : (encZ W (2 * K) f) >>> (W * K) = encZ W K (fun j => f (K + j)) := by
    rw [Nat.shiftRight_eq_div_pow, encZ, encZ, ← hK2, packed, hsp, pow_mul,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos W)),
      Nat.div_eq_of_lt hlow2, Nat.zero_add]
  have hlo : encZ W (2 * K) f - ((encZ W (2 * K) f >>> (W * K)) <<< (W * K)) = encZ W K f := by
    rw [hhi, Nat.shiftLeft_eq]
    unfold encZ packed
    rw [← hK2, hsp, pow_mul, Nat.mul_comm _ ((2 ^ W) ^ K)]
    dsimp only
    exact Nat.add_sub_cancel _ _
  exact Prod.ext hlo hhi

end Ap2PowIntPoly
end
