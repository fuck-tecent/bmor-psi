import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseToom1

namespace Cyclo43
namespace MomentLaw
open Finset Words
def total (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range n, f j
def cumulative (f : ℕ → ℕ) (i : ℕ) : ℕ := total f (i + 1)
theorem word_mod (w n : ℕ) (f : ℕ → ℕ) : packed w n f ≡ total f n [MOD 2 ^ w - 1] := by
  have b : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := by
    rcases Nat.eq_zero_or_pos (2 ^ w - 1) with h | h
    · rw [h]; exact Nat.modEq_zero_iff.mpr (by have := Nat.two_pow_pos w; omega)
    · exact ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (dvd_refl _)).symm
  induction n with
  | zero => simp only [packed, word, total, Finset.range_zero, Finset.sum_empty]; rfl
  | succ n ih =>
    simp only [packed, word, total, sum_range_succ] at ih ⊢
    have e := (b.pow n).mul_left (f n)
    simpa only [one_pow, mul_one] using ih.add e
theorem telescope (w n : ℕ) (f : ℕ → ℕ) :
    packed w n (cumulative f) * (2 ^ w - 1) + packed w n f = (2 ^ w) ^ n * total f n := by
  induction n with
  | zero => simp [packed, word, total]
  | succ n ih =>
    have hb : 2 ^ w = (2 ^ w - 1) + 1 := by have := Nat.two_pow_pos w; omega
    have hz : cumulative f n = total f n + f n := by simp [cumulative, total, sum_range_succ]
    simp only [packed, word, sum_range_succ, Nat.add_mul] at ih ⊢
    change _ = (2 ^ w) ^ (n + 1) * cumulative f n
    rw [pow_succ]
    calc
      _ = (∑ j ∈ range n, cumulative f j * (2 ^ w) ^ j) * (2 ^ w - 1) +
          (∑ j ∈ range n, f j * (2 ^ w) ^ j) + cumulative f n * (2 ^ w) ^ n * (2 ^ w - 1) +
          f n * (2 ^ w) ^ n := by ring
      _ = (2 ^ w) ^ n * cumulative f n + cumulative f n * (2 ^ w) ^ n * (2 ^ w - 1) := by
        rw [ih, hz]; ring
      _ = (2 ^ w) ^ n * 2 ^ w * cumulative f n := by
        obtain ⟨m, hm⟩ : ∃ m, 2 ^ w = m + 1 := ⟨2 ^ w - 1, hb⟩
        rw [hm, Nat.add_sub_cancel]; ring
def prefixW (w n x : ℕ) : ℕ :=
  (((x % ((1 <<< w) - 1)) <<< (w * n)) - x) / ((1 <<< w) - 1)
theorem prefix_eq {w : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (n : ℕ) (small : total f n < 2 ^ w - 1) :
    prefixW w n (packed w n f) = packed w n (cumulative f) := by
  have mod := word_mod w n f
  change _ % _ = _ % _ at mod
  rw [Nat.mod_eq_of_lt small] at mod
  have pos : 0 < 2 ^ w - 1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  rw [prefixW, Nat.one_shiftLeft, mod, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm (total f n),
    ← telescope, Nat.add_sub_cancel, Nat.mul_div_cancel _ pos]
theorem total_cap {f : ℕ → ℕ} {n L : ℕ} (h : ∀ i < n, f i ≤ L) : total f n ≤ n * L :=
  (sum_le_sum (g := fun _ => L) fun i hi => h i (mem_range.mp hi)).trans_eq (by simp)
def weighted : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, w, x => 2 * weighted d (2 * w) x + ((slice (2 * w) (1 <<< d) w w x) <<< w)
theorem weighted_ok (d w : ℕ) (hw : 0 < w) (f : ℕ → ℕ) (hf : Fits w (2 ^ d) f) :
    weighted d w (packed w (2 ^ d) f) = packed w (2 ^ d) (fun i => i * f i) := by
  induction d generalizing w f with
  | zero => simp [weighted, packed, word]
  | succ d ih =>
    let n := 2 ^ d
    let g := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
    have sz : 2 ^ (d + 1) = 2 * n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2 * i) < 2 ^ w := hf _ (sz ▸ (by omega : 2 * i < 2 * n))
    have up (i : ℕ) (hi : i < n) : f (2 * i + 1) < 2 ^ w := hf _ (sz ▸ (by omega : 2 * i + 1 < 2 * n))
    have hfit : Fits (2 * w) n g := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
    have high (i : ℕ) (hi : i < n) : (g i >>> w) % (2 ^ w) = f (2 * i + 1) :=
      (read_pair le_rfl (lo i hi) (up i hi)).2
    rw [sz, pairs w n f, weighted, Nat.one_shiftLeft]
    change 2 * weighted d (2 * w) (packed (2 * w) n g) +
      (slice (2 * w) n w w (packed (2 * w) n g) <<< w) = _
    rw [ih (2 * w) (by omega) g hfit, slice_eq (by omega) _ _ g hfit (by omega)]
    rw [Nat.mul_comm 2, Nat.shiftLeft_eq, pack_scale, pack_scale, pack_add, pairs]
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [high i (mem_range.mp hi)]
    dsimp only [g]
    ring
def repetitions (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
    let h := repetitions w d
    h + (h <<< (w * (1 <<< d)))
theorem repetitions_ok (w d : ℕ) (hw : 0 < w) : repetitions w d = ones w (2 ^ d) := by
  rw [ones_eq w _ hw]
  induction d with
  | zero => simp [repetitions, packed, word]
  | succ d ih =>
    rw [repetitions, Nat.one_shiftLeft, Nat.shiftLeft_eq, ih,
      show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; omega]
    unfold packed
    rw [Words.split (2 ^ w) (2 ^ d) (2 ^ d) (fun _ => 1)]
    simp only [← pow_mul, Nat.mul_comm]
def upperDigits (d w x : ℕ) : ℕ :=
  let stripe := repetitions (2 * w) d
  ((x >>> w) &&& ((stripe <<< w) - stripe)) <<< w
theorem upperDigits_ok (d w x : ℕ) (hw : 0 < w) :
    upperDigits d w x = (Words.slice (2 * w) (1 <<< d) w w x) <<< w := by
  rw [upperDigits, repetitions_ok _ d (by omega), Words.slice, mask, Nat.one_shiftLeft,
    Nat.one_shiftLeft, Nat.mul_sub, Nat.mul_one]
  simp only [Nat.shiftLeft_eq]
def fast : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, w, x => 2 * fast d (2 * w) x + upperDigits d w x
theorem fast_eq (d w x : ℕ) (hw : 0 < w) : fast d w x = weighted d w x := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => rw [fast, weighted, ih _ (by omega), upperDigits_ok _ _ _ hw]
theorem fast_ok {d w n : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ d) (f : ℕ → ℕ) (h : Fits w n f) :
    fast d w (packed w n f) = packed w n (fun i => i * f i) := by
  let g := fun i => if i < n then f i else 0
  have pad := padded w n (2 ^ d) f hn
  have fit : Fits w (2 ^ d) g := by
    intro i hi; dsimp only [g]; split
    · exact h i (by assumption)
    · exact Nat.two_pow_pos _
  rw [← pad, fast_eq _ _ _ hw, weighted_ok _ _ hw _ fit]
  have z : (fun i => i * g i) = (fun i => if i < n then i * f i else 0) := by
    funext i; dsimp only [g]; split <;> simp_all
  rw [z, padded _ _ _ _ hn]
def cnt8 (g : ℕ → ℕ) (b : ℕ) : ℕ :=
  g (8 * b) + g (8 * b + 1) + g (8 * b + 2) + g (8 * b + 3) +
  g (8 * b + 4) + g (8 * b + 5) + g (8 * b + 6) + g (8 * b + 7)
def delta8 (g : ℕ → ℕ) (b : ℕ) : ℕ :=
  g (8 * b + 1) + 2 * g (8 * b + 2) + 3 * g (8 * b + 3) + 4 * g (8 * b + 4) +
  5 * g (8 * b + 5) + 6 * g (8 * b + 6) + 7 * g (8 * b + 7)
def fold (w nb z : ℕ) : ℕ × ℕ :=
  let o1 := odds w (2 * (2 * nb)) z
  let y1 := evens w (2 * (2 * nb)) z + o1
  let h2 := odds (2 * w) (2 * nb) y1
  let y2 := evens (2 * w) (2 * nb) y1 + h2
  let d2 := evens (2 * w) (2 * nb) o1 + odds (2 * w) (2 * nb) o1 + 2 * h2
  let h3 := odds (4 * w) nb y2
  (evens (4 * w) nb y2 + h3, evens (4 * w) nb d2 + odds (4 * w) nb d2 + 4 * h3)
theorem fold_eq {w : ℕ} (hw : 3 ≤ w) (nb : ℕ) (g : ℕ → ℕ) (fit : Fits w (2 * (2 * (2 * nb))) g) :
    fold w nb (packed w (2 * (2 * (2 * nb))) g) =
      (packed (8 * w) nb (cnt8 g), packed (8 * w) nb (delta8 g)) := by
  have wp : 0 < w := by omega
  have h2w : 2 * 2 ^ w ≤ 2 ^ (2 * w) := by
    rw [show 2 * 2 ^ w = 2 ^ (w + 1) by rw [pow_succ'];]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h4w : 12 * 2 ^ w ≤ 2 ^ (4 * w) := by
    have h1 : 12 * 2 ^ w ≤ 16 * 2 ^ w := Nat.mul_le_mul_right _ (by decide)
    have h2 : 16 * 2 ^ w = 2 ^ (w + 4) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    exact h1.trans (h2 ▸ Nat.pow_le_pow_right (by decide) (by omega))
  have e1 : odds w (2 * (2 * nb)) (packed w (2 * (2 * (2 * nb))) g) =
      packed (2 * w) (2 * (2 * nb)) (fun i => g (2 * i + 1)) := odds_eq wp g fit
  have e0 : evens w (2 * (2 * nb)) (packed w (2 * (2 * (2 * nb))) g) =
      packed (2 * w) (2 * (2 * nb)) (fun i => g (2 * i)) := evens_eq wp g fit
  have fo1 : Fits (2 * w) (2 * (2 * nb)) (fun i => g (2 * i + 1)) := fun i hi =>
    (fit (2 * i + 1) (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have fy1 : Fits (2 * w) (2 * (2 * nb)) (fun i => g (2 * i) + g (2 * i + 1)) := fun i hi => by
    dsimp only; have a := fit (2 * i) (by omega); have b := fit (2 * i + 1) (by omega); omega
  have y1 : evens w (2 * (2 * nb)) (packed w (2 * (2 * (2 * nb))) g) +
      odds w (2 * (2 * nb)) (packed w (2 * (2 * (2 * nb))) g) =
      packed (2 * w) (2 * (2 * nb)) (fun i => g (2 * i) + g (2 * i + 1)) := by rw [e0, e1, pack_add]
  have h2 : odds (2 * w) (2 * nb) (packed (2 * w) (2 * (2 * nb)) (fun i => g (2 * i) + g (2 * i + 1))) =
      packed (4 * w) (2 * nb) (fun j => g (2 * (2 * j + 1)) + g (2 * (2 * j + 1) + 1)) := by
    simpa [show 2 * (2 * w) = 4 * w by ring] using odds_eq (by omega : 0 < 2 * w) _ fy1
  have l2 : evens (2 * w) (2 * nb) (packed (2 * w) (2 * (2 * nb)) (fun i => g (2 * i) + g (2 * i + 1))) =
      packed (4 * w) (2 * nb) (fun j => g (2 * (2 * j)) + g (2 * (2 * j) + 1)) := by
    simpa [show 2 * (2 * w) = 4 * w by ring] using evens_eq (by omega : 0 < 2 * w) _ fy1
  have o2 : odds (2 * w) (2 * nb) (packed (2 * w) (2 * (2 * nb)) (fun i => g (2 * i + 1))) =
      packed (4 * w) (2 * nb) (fun j => g (2 * (2 * j + 1) + 1)) := by
    simpa [show 2 * (2 * w) = 4 * w by ring] using odds_eq (by omega : 0 < 2 * w) _ fo1
  have p2 : evens (2 * w) (2 * nb) (packed (2 * w) (2 * (2 * nb)) (fun i => g (2 * i + 1))) =
      packed (4 * w) (2 * nb) (fun j => g (2 * (2 * j) + 1)) := by
    simpa [show 2 * (2 * w) = 4 * w by ring] using evens_eq (by omega : 0 < 2 * w) _ fo1
  let y2f := fun j => g (2 * (2 * j)) + g (2 * (2 * j) + 1) + (g (2 * (2 * j + 1)) + g (2 * (2 * j + 1) + 1))
  let d2f := fun j => g (2 * (2 * j) + 1) + g (2 * (2 * j + 1) + 1) +
    2 * (g (2 * (2 * j + 1)) + g (2 * (2 * j + 1) + 1))
  have fy2 : Fits (4 * w) (2 * nb) y2f := fun j hj => by
    have a := fit (2 * (2 * j)) (by omega); have b := fit (2 * (2 * j) + 1) (by omega)
    have c := fit (2 * (2 * j + 1)) (by omega); have d := fit (2 * (2 * j + 1) + 1) (by omega)
    dsimp only [y2f]; omega
  have fd2 : Fits (4 * w) (2 * nb) d2f := fun j hj => by
    have a := fit (2 * (2 * j)) (by omega); have b := fit (2 * (2 * j) + 1) (by omega)
    have c := fit (2 * (2 * j + 1)) (by omega); have d := fit (2 * (2 * j + 1) + 1) (by omega)
    dsimp only [d2f]; omega
  have y2 : packed (4 * w) (2 * nb) (fun j => g (2 * (2 * j)) + g (2 * (2 * j) + 1)) +
      packed (4 * w) (2 * nb) (fun j => g (2 * (2 * j + 1)) + g (2 * (2 * j + 1) + 1)) =
      packed (4 * w) (2 * nb) y2f := pack_add ..
  have d2 : packed (4 * w) (2 * nb) (fun j => g (2 * (2 * j) + 1)) +
      packed (4 * w) (2 * nb) (fun j => g (2 * (2 * j + 1) + 1)) +
      2 * packed (4 * w) (2 * nb) (fun j => g (2 * (2 * j + 1)) + g (2 * (2 * j + 1) + 1)) =
      packed (4 * w) (2 * nb) d2f := by rw [scale_pack, pack_add, pack_add]
  have h3 : odds (4 * w) nb (packed (4 * w) (2 * nb) y2f) = packed (8 * w) nb (fun b => y2f (2 * b + 1)) := by
    simpa [show 2 * (4 * w) = 8 * w by ring] using odds_eq (by omega : 0 < 4 * w) _ fy2
  have l3 : evens (4 * w) nb (packed (4 * w) (2 * nb) y2f) = packed (8 * w) nb (fun b => y2f (2 * b)) := by
    simpa [show 2 * (4 * w) = 8 * w by ring] using evens_eq (by omega : 0 < 4 * w) _ fy2
  have o3 : odds (4 * w) nb (packed (4 * w) (2 * nb) d2f) = packed (8 * w) nb (fun b => d2f (2 * b + 1)) := by
    simpa [show 2 * (4 * w) = 8 * w by ring] using odds_eq (by omega : 0 < 4 * w) _ fd2
  have p3 : evens (4 * w) nb (packed (4 * w) (2 * nb) d2f) = packed (8 * w) nb (fun b => d2f (2 * b)) := by
    simpa [show 2 * (4 * w) = 8 * w by ring] using evens_eq (by omega : 0 < 4 * w) _ fd2
  simp only [fold]
  rw [y1, e1, h2, l2, o2, p2, y2, d2, h3, l3, o3, p3, pack_add, scale_pack, pack_add, pack_add]
  congr 1
  · exact pack_congr _ _ fun b _ => by simp only [y2f, cnt8]; ring_nf
  · exact pack_congr _ _ fun b _ => by simp only [y2f, d2f, delta8]; ring_nf
theorem cnt8_lt {w : ℕ} {g : ℕ → ℕ} (h : ∀ p, g p < 2 ^ w) (b : ℕ) : cnt8 g b < 2 ^ (w + 3) := by
  have e : 2 ^ (w + 3) = 8 * 2 ^ w := by rw [pow_add]; ring
  have := h (8 * b); have := h (8 * b + 1); have := h (8 * b + 2); have := h (8 * b + 3)
  have := h (8 * b + 4); have := h (8 * b + 5); have := h (8 * b + 6); have := h (8 * b + 7)
  simp only [cnt8]; omega
theorem delta8_lt {w : ℕ} {g : ℕ → ℕ} (h : ∀ p, g p < 2 ^ w) (b : ℕ) : delta8 g b < 2 ^ (w + 5) := by
  have e : 2 ^ (w + 5) = 32 * 2 ^ w := by rw [pow_add]; ring
  have := h (8 * b + 1); have := h (8 * b + 2); have := h (8 * b + 3); have := h (8 * b + 4)
  have := h (8 * b + 5); have := h (8 * b + 6); have := h (8 * b + 7)
  simp only [delta8]; omega
theorem block_moment (W : ℕ) (g : ℕ → ℕ) (β : ℕ) :
    ∑ p ∈ range (8 * β), (W + p) * g p =
      total (fun b => W * cnt8 g b + delta8 g b + 8 * (b * cnt8 g b)) β := by
  induction β with
  | zero => simp [total]
  | succ β ih =>
    rw [show 8 * (β + 1) = 8 * β + 8 by ring, Finset.sum_range_add, ih]
    simp only [total, Finset.sum_range_succ, Finset.sum_range_zero, cnt8, delta8]
    ring
theorem shr_one (w n : ℕ) (h : ℕ → ℕ) (fit : Fits w (n + 1) h) :
    packed w (n + 1) h >>> w = packed w n (fun i => h (i + 1)) := by
  have sp := Words.split (2 ^ w) 1 n h
  rw [Nat.add_comm 1 n] at sp
  have h0 : word (2 ^ w) 1 h < 2 ^ w := by
    simp only [word, Finset.sum_range_one, pow_zero, Nat.mul_one]; exact fit 0 (by omega)
  change word (2 ^ w) (n + 1) h >>> w = word (2 ^ w) n _
  rw [sp, Nat.shiftRight_eq_div_pow, pow_one, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt h0, Nat.zero_add]
  exact pack_congr _ _ fun i _ => by rw [Nat.add_comm 1 i]
def combine (w N D low Y C : ℕ) : ℕ :=
  let nw := 8 * w
  low * ones nw N + (prefixW nw (N + 1) (Y + 8 * fast D nw C) >>> nw)
theorem combine_eq {w : ℕ} (hw : 0 < w) (N D low : ℕ) (yv cv : ℕ → ℕ) (hD : N + 1 ≤ 2 ^ D)
    (fy : Fits (8 * w) (N + 1) yv) (fc : Fits (8 * w) (N + 1) cv)
    (small : total (fun b => yv b + 8 * (b * cv b)) (N + 1) < 2 ^ (8 * w) - 1) :
    combine w N D low (packed (8 * w) (N + 1) yv) (packed (8 * w) (N + 1) cv) =
      packed (8 * w) N (fun i => low + total (fun b => yv b + 8 * (b * cv b)) (i + 2)) := by
  have hnw : 0 < 8 * w := by omega
  rw [combine, fast_ok hnw hD cv fc, scale_pack, pack_add, prefix_eq hnw _ _ small,
    shr_one, Nat.mul_comm low, constant_eq _ _ _ hnw, pack_add]
  · rfl
  · intro i hi
    have := (Finset.sum_le_sum_of_subset (f := fun b => yv b + 8 * (b * cv b))
      (Finset.range_mono (show i + 1 ≤ N + 1 by omega)))
    exact this.trans_lt (small.trans (Nat.sub_lt (Nat.two_pow_pos _) (by decide)))
theorem lane_sub (w k m r x : ℕ) (hr : r < k) :
    (lane (k * w) m x >>> (w * r)) % 2 ^ w = lane w (k * m + r) x := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < w
  · have h1 : w * r + j < k * w := by
      have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hr); rw [Nat.mul_succ] at this
      rw [Nat.mul_comm k w]; omega
    have h2 : k * w * m + (w * r + j) = w * (k * m + r) + j := by ring
    simp [hj, h1, h2]
  · simp [hj]
theorem residue_word {w : ℕ} (hw : 0 < w) (L r x : ℕ) (hr : r < 3) :
    ((x >>> (w * r)) &&& mask (3 * w) L w) = packed (3 * w) L (fun m => lane w (3 * m + r) x) := by
  have h3w : 0 < 3 * w := by omega
  have hpow : 2 ^ w ≤ 2 ^ (3 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  have ml : ∀ i < L, 2 ^ w - 1 < 2 ^ (3 * w) := fun _ _ => by have := Nat.two_pow_pos w; omega
  apply extWord h3w
  · exact Nat.lt_of_le_of_lt Nat.and_le_right
      (by rw [mask_eq _ _ _ h3w]; exact word_bound _ _ _ (Nat.two_pow_pos _) ml)
  · exact fun i _ => (Nat.mod_lt _ (Nat.two_pow_pos w)).trans_le hpow
  · intro i hi
    rw [lane_shift_mask (k := w) (s := w * r) (by
        have := Nat.mul_le_mul_left w (show r + 1 ≤ 3 by omega); rw [Nat.mul_succ] at this; omega)
      (by rw [mask_eq _ _ _ h3w]; exact lane_word (3 * w) L _ ml hi)]
    exact lane_sub w 3 i r x hr
theorem pow_expand (u m : ℕ) : ∃ c, (u + 1) ^ m = 1 + m * u + u * u * c := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨m + c * u + c, by rw [pow_succ, hc]; ring⟩
theorem mod_square (w L : ℕ) (h : ℕ → ℕ)
    (small : total h L + (2 ^ w - 1) * total (fun m => m * h m) L < (2 ^ w - 1) * (2 ^ w - 1)) :
    packed w L h % ((2 ^ w - 1) * (2 ^ w - 1)) = total h L + (2 ^ w - 1) * total (fun m => m * h m) L := by
  have e : 2 ^ w = (2 ^ w - 1) + 1 := by have := Nat.two_pow_pos w; omega
  choose c hc using pow_expand (2 ^ w - 1)
  have eq : packed w L h = total h L + (2 ^ w - 1) * total (fun m => m * h m) L +
      (2 ^ w - 1) * (2 ^ w - 1) * (∑ m ∈ range L, h m * c m) := by
    simp only [packed, word, total, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro m _
    rw [e, Nat.add_sub_cancel, hc m]; ring
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
theorem regroup3 (F : ℕ → ℕ) (L : ℕ) :
    ∑ t ∈ range (3 * L), F t = ∑ m ∈ range L, (F (3 * m) + F (3 * m + 1) + F (3 * m + 2)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 3 * (L + 1) = 3 * L + 3 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ (n := L)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero]
theorem sum_cut (F : ℕ → ℕ) {c l : ℕ} (hc : c ≤ l) :
    ∑ t ∈ range l, (if t < c then F t else 0) = ∑ t ∈ range c, F t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Finset.sum_range_add]
  have z : ∑ t ∈ range d, (if c + t < c then F (c + t) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by simp
  rw [z, Nat.add_zero]
  exact sum_congr rfl fun t ht => by simp [mem_range.mp ht]
def lowSums (w L cut x : ℕ) : ℕ × ℕ :=
  let xl := x % (1 <<< (w * cut))
  let u := (1 <<< (3 * w)) - 1
  let a0 := ((xl >>> (w * 0)) &&& mask (3 * w) L w) % (u * u)
  let a1 := ((xl >>> (w * 1)) &&& mask (3 * w) L w) % (u * u)
  let a2 := ((xl >>> (w * 2)) &&& mask (3 * w) L w) % (u * u)
  (a0 % u + a1 % u + a2 % u, 3 * (a0 / u + a1 / u + a2 / u) + a1 % u + 2 * (a2 % u))
theorem lowSums_eq {w : ℕ} (hw : 30 ≤ w) (L cut x : ℕ) (hc : cut ≤ 3 * L) (hL : L ≤ 2 ^ 25) :
    lowSums w L cut x = (∑ t ∈ range cut, lane w t x, ∑ t ∈ range cut, t * lane w t x) := by
  have wp : 0 < w := by omega
  have u_eq : (1 <<< (3 * w)) - 1 = 2 ^ (3 * w) - 1 := by rw [Nat.one_shiftLeft]
  have h25 : (2 : ℕ) ^ 25 * 2 ^ 25 = 2 ^ 50 := by rw [← pow_add]
  have h50 : 2 ^ 50 * 2 ^ w + 2 ^ 25 * 2 ^ w + 1 < 2 ^ (3 * w) := by
    have h1 : 2 ^ 50 * 2 ^ w = 2 ^ (50 + w) := (pow_add 2 50 w).symm
    have h2 : 2 ^ 25 * 2 ^ w ≤ 2 ^ 50 * 2 ^ w := Nat.mul_le_mul_right _ (by decide)
    have h3 : 2 ^ (52 + w) ≤ 2 ^ (3 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (52 + w) = 4 * 2 ^ (50 + w) := by
      rw [show 52 + w = 2 + (50 + w) by omega, pow_add]; norm_num
    have hpos : 0 < 2 ^ (50 + w) := Nat.two_pow_pos _
    omega
  have hxl : ∀ t, lane w t (x % (1 <<< (w * cut))) = if t < cut then lane w t x else 0 := by
    intro t
    rw [low_lanes w cut x wp,
      lane_packed w cut (fun t => lane w t x) (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))]
  have hb : ∀ t, lane w t (x % (1 <<< (w * cut))) < 2 ^ w := fun t => Nat.mod_lt _ (Nat.two_pow_pos _)
  have q1 : L * 2 ^ w ≤ 2 ^ 25 * 2 ^ w := Nat.mul_le_mul_right _ hL
  have q2 : L * (L * 2 ^ w) ≤ 2 ^ 50 * 2 ^ w := by
    rw [← Nat.mul_assoc, ← h25]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hL)
  have lt0 (r : ℕ) : total (fun m => lane w (3 * m + r) (x % (1 <<< (w * cut)))) L < 2 ^ (3 * w) - 1 := by
    have t0 := total_cap (n := L) (f := fun m => lane w (3 * m + r) (x % (1 <<< (w * cut))))
      fun m _ => (hb _).le
    omega
  have key (r : ℕ) (hr : r < 3) :
      (((x % (1 <<< (w * cut))) >>> (w * r)) &&& mask (3 * w) L w) %
        ((2 ^ (3 * w) - 1) * (2 ^ (3 * w) - 1)) =
        total (fun m => lane w (3 * m + r) (x % (1 <<< (w * cut)))) L +
          (2 ^ (3 * w) - 1) * total (fun m => m * lane w (3 * m + r) (x % (1 <<< (w * cut)))) L := by
    rw [residue_word wp L r _ hr]
    apply mod_square
    have t0 := lt0 r
    have t1 := total_cap (n := L) (f := fun m => m * lane w (3 * m + r) (x % (1 <<< (w * cut))))
      (L := L * 2 ^ w) fun m hm => Nat.mul_le_mul hm.le (hb _).le
    have h1 : total (fun m => m * lane w (3 * m + r) (x % (1 <<< (w * cut)))) L + 1 ≤ 2 ^ (3 * w) - 1 := by
      have := t1.trans q2; omega
    have hu_pos : 0 < 2 ^ (3 * w) - 1 := by have := Nat.two_pow_pos (3 * w); omega
    have hmul : (2 ^ (3 * w) - 1) * (total (fun m => m * lane w (3 * m + r) (x % (1 <<< (w * cut)))) L + 1) ≤
        (2 ^ (3 * w) - 1) * (2 ^ (3 * w) - 1) := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have splitU (S0 S1 : ℕ) (hs : S0 < 2 ^ (3 * w) - 1) :
      (S0 + (2 ^ (3 * w) - 1) * S1) % (2 ^ (3 * w) - 1) = S0 ∧
      (S0 + (2 ^ (3 * w) - 1) * S1) / (2 ^ (3 * w) - 1) = S1 := by
    have pos : 0 < 2 ^ (3 * w) - 1 := by
      have : 2 ≤ 2 ^ (3 * w) := Nat.le_self_pow (by omega) 2; omega
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs],
      by rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hs, Nat.zero_add]⟩
  simp only [lowSums]
  rw [u_eq, key 0 (by decide), key 1 (by decide), key 2 (by decide)]
  obtain ⟨m0, d0⟩ := splitU _ _ (lt0 0)
  obtain ⟨m1, d1⟩ := splitU _ _ (lt0 1)
  obtain ⟨m2, d2⟩ := splitU _ _ (lt0 2)
  rw [m0, d0, m1, d1, m2, d2]
  have full : ∀ G : ℕ → ℕ, ∑ t ∈ range cut, G t * lane w t x =
      ∑ t ∈ range (3 * L), G t * lane w t (x % (1 <<< (w * cut))) := by
    intro G
    rw [← sum_cut (fun t => G t * lane w t x) hc]
    exact sum_congr rfl fun t _ => by rw [hxl]; split <;> simp
  have f1 := full (fun _ => 1)
  have f2 := full (fun t => t)
  simp only [one_mul] at f1
  rw [f1, f2, regroup3, regroup3]
  refine Prod.ext ?_ ?_
  · simp only [total, ← Finset.sum_add_distrib, Nat.add_zero]
  · simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.add_zero]
    exact sum_congr rfl fun m _ => by ring
def zl (w cut a x p : ℕ) : ℕ := if a ≤ p then lane w (p - a + cut) x else 0
theorem zl_lt (w cut a x : ℕ) : ∀ p, zl w cut a x p < 2 ^ w := by
  intro p; unfold zl; split
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _
def streamZ (w nb cut a x : ℕ) : ℕ :=
  ((x >>> (w * cut)) <<< (w * a)) % (1 <<< (w * (2 * (2 * (2 * nb)))))
theorem streamZ_eq {w : ℕ} (hw : 0 < w) (nb cut a x : ℕ) :
    streamZ w nb cut a x = packed w (2 * (2 * (2 * nb))) (zl w cut a x) := by
  rw [streamZ, low_lanes w _ _ hw]
  exact pack_congr _ _ fun p _ => by rw [lane_shl _ _ _ _ hw, zl]; split <;> simp [lane_shr]
def part (w nb W cut a x : ℕ) : ℕ × ℕ :=
  let p := fold w nb (streamZ w nb cut a x)
  (W * p.1 + p.2, p.1)
theorem part_eq {w : ℕ} (hw : 3 ≤ w) (nb W cut a x : ℕ) :
    part w nb W cut a x =
      (packed (8 * w) nb (fun b => W * cnt8 (zl w cut a x) b + delta8 (zl w cut a x) b),
       packed (8 * w) nb (cnt8 (zl w cut a x))) := by
  simp only [part]
  rw [streamZ_eq (by omega), fold_eq hw _ _ (fun p _ => zl_lt w cut a x p), scale_pack, pack_add]
def Fx (w base x b : ℕ) : ℕ := if base ≤ b then lane w (b - base) x else 0
def lowOf (w L base cut e x : ℕ) : ℕ :=
  let l := lowSums w L cut x
  (base + e) * l.1 + l.2
theorem stream_sum (w Q base s e x β : ℕ) (hs : s ≤ 8 * β) (hsQ : s ≤ Q) :
    (∑ t ∈ range (Q - base), (base + e + t) * lane w t x) +
      ∑ p ∈ range (8 * β), (Q - s + e + p) * zl w (Q - base) (base - Q + s) x p =
    ∑ b ∈ range (Q + 8 * β - s), (b + e) * Fx w base x b := by
  rw [show Q + 8 * β - s = Q + (8 * β - s) by omega, Finset.sum_range_add]
  congr 1
  · by_cases hb : base ≤ Q
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hb
      rw [hc, Finset.sum_range_add, show base + c - base = c by omega]
      have z : ∑ b ∈ range base, (b + e) * Fx w base x b = 0 :=
        Finset.sum_eq_zero fun b hb' => by simp [Fx, show ¬ base ≤ b by simp at hb'; omega]
      rw [z, Nat.zero_add]
      exact sum_congr rfl fun t _ => by
        simp only [Fx, show base ≤ base + t by omega, ite_true, show base + t - base = t by omega]; ring
    · rw [show Q - base = 0 by omega]
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (Finset.sum_eq_zero fun b hb' => by simp [Fx, show ¬ base ≤ b by simp at hb'; omega]).symm
  · rw [show 8 * β = s + (8 * β - s) by omega, Finset.sum_range_add]
    have z : ∑ p ∈ range s, (Q - s + e + p) * zl w (Q - base) (base - Q + s) x p = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [zl, show ¬ base - Q + s ≤ p by simp at hp; omega]
    rw [z, Nat.zero_add, show s + (8 * β - s) - s = 8 * β - s by omega]
    refine sum_congr rfl fun j _ => ?_
    simp only [zl, Fx]
    by_cases hj : base ≤ Q + j
    · rw [ite_eq_left (by omega), ite_eq_left hj, show s + j - (base - Q + s) + (Q - base) = Q + j - base by omega]
      congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right hj]; simp
def yv (w Q base s e x b : ℕ) : ℕ :=
  (Q - s + e) * cnt8 (zl w (Q - base) (base - Q + s) x) b +
    delta8 (zl w (Q - base) (base - Q + s) x) b
def cv (w Q base s x b : ℕ) : ℕ := cnt8 (zl w (Q - base) (base - Q + s) x) b
theorem yv_lt {w : ℕ} (Q base s e x b : ℕ) (hQ : Q + e ≤ 2 ^ 60) : yv w Q base s e x b < 2 ^ (w + 64) := by
  have c := cnt8_lt (zl_lt w (Q - base) (base - Q + s) x) b
  have d := delta8_lt (zl_lt w (Q - base) (base - Q + s) x) b
  have m : (Q - s + e) * cnt8 (zl w (Q - base) (base - Q + s) x) b ≤ 2 ^ 60 * 2 ^ (w + 3) :=
    Nat.mul_le_mul (by omega) c.le
  have e1 : 2 ^ 60 * 2 ^ (w + 3) = 2 ^ (w + 63) := by rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (w + 5) ≤ 2 ^ (w + 63) := Nat.pow_le_pow_right (by decide) (by omega)
  have e3 : 2 ^ (w + 64) = 2 ^ (w + 63) + 2 ^ (w + 63) := by rw [pow_succ, Nat.mul_two]
  unfold yv
  omega
theorem cv_lt {w : ℕ} (Q base s x b : ℕ) : cv w Q base s x b < 2 ^ (w + 3) :=
  cnt8_lt (zl_lt w _ _ x) b
theorem pipe_value {w : ℕ} (hw : 30 ≤ w) (L Q base s e x i : ℕ) (hL : Q - base ≤ 3 * L)
    (hL2 : L ≤ 2 ^ 25) (hs : s ≤ 16) (hsQ : s ≤ Q) :
    lowOf w L base (Q - base) e x + total (fun b => yv w Q base s e x b + 8 * (b * cv w Q base s x b)) (i + 2) =
      ∑ b ∈ range (Q + 8 * (i + 2) - s), (b + e) * Fx w base x b := by
  rw [← stream_sum w Q base s e x (i + 2) (by omega) hsQ, lowOf, lowSums_eq hw L _ x hL hL2]
  dsimp only
  rw [block_moment]
  have hlow : ∑ t ∈ range (Q - base), (base + e + t) * lane w t x =
      (base + e) * ∑ t ∈ range (Q - base), lane w t x + ∑ t ∈ range (Q - base), t * lane w t x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [hlow]; rfl
def allLe (nodeW n a b : ℕ) : Bool :=
  let o := ones nodeW n
  slice nodeW n (nodeW - 1) 1 (o * 2 ^ (nodeW - 1) + b - a) == o
theorem of_allLe {nodeW n : ℕ} (hw : 2 ≤ nodeW) {f g : ℕ → ℕ}
    (fsmall : ∀ i < n, f i < 2 ^ (nodeW - 1)) (gsmall : ∀ i < n, g i < 2 ^ (nodeW - 1))
    (h : allLe nodeW n (packed nodeW n f) (packed nodeW n g) = true)
    {i : ℕ} (hi : i < n) : f i ≤ g i := by
  have wp : 0 < nodeW := by omega
  let values := fun j => 2 ^ (nodeW - 1) + g j - f j
  have large (j : ℕ) (hj : j < n) : f j ≤ 2 ^ (nodeW - 1) + g j :=
    (fsmall j hj).le.trans (Nat.le_add_right ..)
  have two : 2 ^ nodeW = 2 ^ (nodeW - 1) + 2 ^ (nodeW - 1) := by
    conv_lhs => rw [show nodeW = (nodeW - 1) + 1 by omega, pow_succ, Nat.mul_two]
  have fit : Fits nodeW n values := by
    intro j hj; have v := gsmall j hj; dsimp only [values]; omega
  change (slice nodeW n (nodeW - 1) 1 (ones nodeW n * 2 ^ (nodeW - 1) + packed nodeW n g -
    packed nodeW n f) == ones nodeW n) = true at h
  have z := beq_iff_eq.mp h
  rw [constant_eq nodeW n _ wp, pack_add, pack_sub nodeW n _ _ large] at z
  change slice nodeW n (nodeW - 1) 1 (packed nodeW n values) = ones nodeW n at z
  rw [slice_eq wp (nodeW - 1) 1 values fit (by omega), ones_eq nodeW n wp] at z
  have e := congrArg (lane nodeW i) z
  have onefit : Fits nodeW n (fun _ => 1) := fun _ _ => Nat.one_lt_two_pow_iff.mpr wp.ne'
  rw [lane_word nodeW n _ (fun j _ =>
      (Nat.mod_lt _ (by decide : 0 < 2 ^ 1)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hi,
    lane_word nodeW n _ onefit hi] at e
  by_contra! bad
  have short : values i < 2 ^ (nodeW - 1) := by dsimp only [values]; have := fsmall i hi; omega
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt short, Nat.zero_mod, Nat.zero_ne_one] at e
def pipe (w N Q base s e x : ℕ) : ℕ × ℕ :=
  part w (N + 1) (Q - s + e) (Q - base) (base - Q + s) x
theorem pipe_eq {w : ℕ} (hw : 3 ≤ w) (N Q base s e x : ℕ) :
    pipe w N Q base s e x =
      (packed (8 * w) (N + 1) (yv w Q base s e x), packed (8 * w) (N + 1) (cv w Q base s x)) :=
  part_eq hw ..
def hm (y c : ℕ → ℕ) (i : ℕ) : ℕ := total (fun b => y b + 8 * (b * c b)) (i + 2)
def comb4 (w N D low a1 a2 a3 a4 : ℕ) (p1 p2 p3 p4 : ℕ × ℕ) : ℕ :=
  combine w N D low (a1 * p1.1 + a2 * p2.1 + a3 * p3.1 + a4 * p4.1)
    (a1 * p1.2 + a2 * p2.2 + a3 * p3.2 + a4 * p4.2)
def comb3 (w N D low a1 a2 a3 : ℕ) (p1 p2 p3 : ℕ × ℕ) : ℕ :=
  combine w N D low (a1 * p1.1 + a2 * p2.1 + a3 * p3.1)
    (a1 * p1.2 + a2 * p2.2 + a3 * p3.2)
theorem comb4_eq {w : ℕ} (hw : 30 ≤ w) (N D low a1 a2 a3 a4 : ℕ)
    (y1 y2 y3 y4 c1 c2 c3 c4 : ℕ → ℕ) (hD : N + 1 ≤ 2 ^ D) (hN : N ≤ 2 ^ 60)
    (ha : a1 ≤ 1024 ∧ a2 ≤ 1024 ∧ a3 ≤ 1024 ∧ a4 ≤ 1024)
    (hy : ∀ b, y1 b < 2 ^ (w + 64) ∧ y2 b < 2 ^ (w + 64) ∧ y3 b < 2 ^ (w + 64) ∧ y4 b < 2 ^ (w + 64))
    (hc : ∀ b, c1 b < 2 ^ (w + 3) ∧ c2 b < 2 ^ (w + 3) ∧ c3 b < 2 ^ (w + 3) ∧ c4 b < 2 ^ (w + 3)) :
    comb4 w N D low a1 a2 a3 a4
      (packed (8 * w) (N + 1) y1, packed (8 * w) (N + 1) c1)
      (packed (8 * w) (N + 1) y2, packed (8 * w) (N + 1) c2)
      (packed (8 * w) (N + 1) y3, packed (8 * w) (N + 1) c3)
      (packed (8 * w) (N + 1) y4, packed (8 * w) (N + 1) c4) =
    packed (8 * w) N (fun i => low + (a1 * hm y1 c1 i + a2 * hm y2 c2 i +
      a3 * hm y3 c3 i + a4 * hm y4 c4 i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  let Y := fun b => a1 * y1 b + a2 * y2 b + a3 * y3 b + a4 * y4 b
  let C := fun b => a1 * c1 b + a2 * c2 b + a3 * c3 b + a4 * c4 b
  have bY (b : ℕ) : Y b ≤ 2 ^ (w + 76) := by
    obtain ⟨q1, q2, q3, q4⟩ := hy b
    have := Nat.mul_le_mul h1 q1.le; have := Nat.mul_le_mul h2 q2.le
    have := Nat.mul_le_mul h3 q3.le; have := Nat.mul_le_mul h4 q4.le
    have e : 4 * (1024 * 2 ^ (w + 64)) = 2 ^ (w + 76) := by
      rw [← Nat.mul_assoc, show (4 : ℕ) * 1024 = 2 ^ 12 by decide, ← pow_add]; congr 1; omega
    dsimp only [Y]; omega
  have bC (b : ℕ) : C b ≤ 2 ^ (w + 15) := by
    obtain ⟨q1, q2, q3, q4⟩ := hc b
    have := Nat.mul_le_mul h1 q1.le; have := Nat.mul_le_mul h2 q2.le
    have := Nat.mul_le_mul h3 q3.le; have := Nat.mul_le_mul h4 q4.le
    have e : 4 * (1024 * 2 ^ (w + 3)) = 2 ^ (w + 15) := by
      rw [← Nat.mul_assoc, show (4 : ℕ) * 1024 = 2 ^ 12 by decide, ← pow_add]; congr 1; omega
    dsimp only [C]; omega
  have fy : Fits (8 * w) (N + 1) Y := fun b _ =>
    (bY b).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have fc : Fits (8 * w) (N + 1) C := fun b _ =>
    (bC b).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have sm : total (fun b => Y b + 8 * (b * C b)) (N + 1) < 2 ^ (8 * w) - 1 := by
    have t : ∀ b < N + 1, Y b + 8 * (b * C b) ≤ 2 ^ (w + 79) := fun b hb => by
      have m1 : b * C b ≤ 2 ^ 60 * 2 ^ (w + 15) := Nat.mul_le_mul (by omega) (bC b)
      have e1 : 8 * (2 ^ 60 * 2 ^ (w + 15)) = 2 ^ (w + 78) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← Nat.mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have e2 : 2 ^ (w + 76) ≤ 2 ^ (w + 78) := Nat.pow_le_pow_right (by decide) (by omega)
      have e3 : 2 ^ (w + 79) = 2 ^ (w + 78) + 2 ^ (w + 78) := by rw [pow_succ, Nat.mul_two]
      have := bY b; omega
    have tc := total_cap t
    have h60 : 2 ^ 60 + 1 ≤ 2 ^ 61 := by decide
    have hnb : (N + 1) * 2 ^ (w + 79) ≤ 2 ^ 61 * 2 ^ (w + 79) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpow : 2 ^ 61 * 2 ^ (w + 79) = 2 ^ (w + 140) := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hnb
    have hlt : 2 ^ (w + 140) < 2 ^ (8 * w) - 1 := by
      have h1' : 2 ^ (w + 140) * 2 ≤ 2 ^ (8 * w) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 2 ≤ 2 ^ (w + 140) := Nat.le_self_pow (by omega) 2
      omega
    exact (tc.trans hnb).trans_lt hlt
  have eY : a1 * packed (8 * w) (N + 1) y1 + a2 * packed (8 * w) (N + 1) y2 +
      a3 * packed (8 * w) (N + 1) y3 + a4 * packed (8 * w) (N + 1) y4 =
      packed (8 * w) (N + 1) Y := by simp only [scale_pack, pack_add]; rfl
  have eC : a1 * packed (8 * w) (N + 1) c1 + a2 * packed (8 * w) (N + 1) c2 +
      a3 * packed (8 * w) (N + 1) c3 + a4 * packed (8 * w) (N + 1) c4 =
      packed (8 * w) (N + 1) C := by simp only [scale_pack, pack_add]; rfl
  simp only [comb4]
  rw [eY, eC, combine_eq (by omega) N D low Y C hD fy fc sm]
  refine pack_congr _ _ fun i _ => ?_
  congr 1
  simp only [hm, total, Y, C, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun b _ => by ring
theorem comb3_eq {w : ℕ} (hw : 30 ≤ w) (N D low a1 a2 a3 : ℕ)
    (y1 y2 y3 c1 c2 c3 : ℕ → ℕ) (hD : N + 1 ≤ 2 ^ D) (hN : N ≤ 2 ^ 60)
    (ha : a1 ≤ 1024 ∧ a2 ≤ 1024 ∧ a3 ≤ 1024)
    (hy : ∀ b, y1 b < 2 ^ (w + 64) ∧ y2 b < 2 ^ (w + 64) ∧ y3 b < 2 ^ (w + 64))
    (hc : ∀ b, c1 b < 2 ^ (w + 3) ∧ c2 b < 2 ^ (w + 3) ∧ c3 b < 2 ^ (w + 3)) :
    comb3 w N D low a1 a2 a3
      (packed (8 * w) (N + 1) y1, packed (8 * w) (N + 1) c1)
      (packed (8 * w) (N + 1) y2, packed (8 * w) (N + 1) c2)
      (packed (8 * w) (N + 1) y3, packed (8 * w) (N + 1) c3) =
    packed (8 * w) N (fun i => low + (a1 * hm y1 c1 i + a2 * hm y2 c2 i + a3 * hm y3 c3 i)) := by
  have h := comb4_eq hw N D low a1 a2 a3 0 y1 y2 y3 (fun _ => 0) c1 c2 c3 (fun _ => 0) hD hN
    ⟨ha.1, ha.2.1, ha.2.2, by omega⟩
    (fun b => ⟨(hy b).1, (hy b).2.1, (hy b).2.2, Nat.two_pow_pos _⟩)
    (fun b => ⟨(hc b).1, (hc b).2.1, (hc b).2.2, Nat.two_pow_pos _⟩)
  simpa only [comb3, comb4, zero_mul, add_zero] using h
def M (w Q o : ℕ) (lv : ℕ → ℕ) (k s e i : ℕ) : ℕ :=
  ∑ b ∈ range (Q + 8 * (i + 2) - s), (b + e) * Fx w (k * o) (lv k) b
theorem M_lt (w Q o : ℕ) (lv : ℕ → ℕ) (k s e i : ℕ) (hQ : Q + 8 * (i + 2) + e ≤ 2 ^ 62) :
    M w Q o lv k s e i < 2 ^ (w + 125) := by
  have t : ∀ b < Q + 8 * (i + 2) - s, (b + e) * Fx w (k * o) (lv k) b ≤ 2 ^ 62 * 2 ^ w := fun b hb => by
    refine Nat.mul_le_mul (by omega) ?_
    unfold Fx; split
    · exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le
    · exact Nat.zero_le _
  have tc := total_cap t
  have h1 : (Q + 8 * (i + 2) - s) * (2 ^ 62 * 2 ^ w) ≤ 2 ^ 62 * (2 ^ 62 * 2 ^ w) :=
    Nat.mul_le_mul_right _ (by omega)
  have e1 : 2 ^ 62 * (2 ^ 62 * 2 ^ w) = 2 ^ (w + 124) := by
    rw [← Nat.mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
  rw [e1] at h1
  have h2 : 2 ^ (w + 124) < 2 ^ (w + 125) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact (tc.trans h1).trans_lt h2
theorem comb4_M {w N D L Q o : ℕ} {lv : ℕ → ℕ} (hw : 30 ≤ w) (hD : N + 1 ≤ 2 ^ D) (hN : N ≤ 2 ^ 60)
    (hQ : Q + 8 ≤ 2 ^ 60) (hs : ∀ k, 1 ≤ k → k ≤ 8 → Q - k * o ≤ 3 * L) (hL2 : L ≤ 2 ^ 25)
    (hQ16 : 16 ≤ Q)
    (a1 a2 a3 a4 k1 k2 k3 k4 s1 s2 s3 s4 e1 e2 e3 e4 l1 l2 l3 l4 : ℕ)
    (ha : a1 ≤ 1024 ∧ a2 ≤ 1024 ∧ a3 ≤ 1024 ∧ a4 ≤ 1024)
    (he : e1 ≤ 8 ∧ e2 ≤ 8 ∧ e3 ≤ 8 ∧ e4 ≤ 8) (hss : s1 ≤ 8 ∧ s2 ≤ 8 ∧ s3 ≤ 8 ∧ s4 ≤ 8)
    (hk : (1 ≤ k1 ∧ k1 ≤ 8) ∧ (1 ≤ k2 ∧ k2 ≤ 8) ∧ (1 ≤ k3 ∧ k3 ≤ 8) ∧ (1 ≤ k4 ∧ k4 ≤ 8))
    (hl1 : l1 = lowOf w L (k1 * o) (Q - k1 * o) e1 (lv k1))
    (hl2 : l2 = lowOf w L (k2 * o) (Q - k2 * o) e2 (lv k2))
    (hl3 : l3 = lowOf w L (k3 * o) (Q - k3 * o) e3 (lv k3))
    (hl4 : l4 = lowOf w L (k4 * o) (Q - k4 * o) e4 (lv k4)) :
    comb4 w N D (a1 * l1 + a2 * l2 + a3 * l3 + a4 * l4) a1 a2 a3 a4
      (pipe w N Q (k1 * o) s1 e1 (lv k1)) (pipe w N Q (k2 * o) s2 e2 (lv k2))
      (pipe w N Q (k3 * o) s3 e3 (lv k3)) (pipe w N Q (k4 * o) s4 e4 (lv k4)) =
    packed (8 * w) N (fun i => a1 * M w Q o lv k1 s1 e1 i + a2 * M w Q o lv k2 s2 e2 i +
      a3 * M w Q o lv k3 s3 e3 i + a4 * M w Q o lv k4 s4 e4 i) := by
  obtain ⟨he1, he2, he3, he4⟩ := he
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hss
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
  simp only [pipe_eq (by omega : 3 ≤ w)]
  rw [comb4_eq hw N D _ a1 a2 a3 a4 _ _ _ _ _ _ _ _ hD hN ha
    (fun b => ⟨yv_lt _ _ _ _ _ b (by omega), yv_lt _ _ _ _ _ b (by omega),
      yv_lt _ _ _ _ _ b (by omega), yv_lt _ _ _ _ _ b (by omega)⟩)
    (fun b => ⟨cv_lt _ _ _ _ b, cv_lt _ _ _ _ b, cv_lt _ _ _ _ b, cv_lt _ _ _ _ b⟩)]
  refine pack_congr _ _ fun i _ => ?_
  have v (k s e l : ℕ) (h1 : 1 ≤ k ∧ k ≤ 8) (hs' : s ≤ 8) (hl : l = lowOf w L (k * o) (Q - k * o) e (lv k)) :
      l + hm (yv w Q (k * o) s e (lv k)) (cv w Q (k * o) s (lv k)) i = M w Q o lv k s e i := by
    rw [hl, hm, M]
    exact pipe_value hw L Q (k * o) s e (lv k) i (hs k h1.1 h1.2) hL2 (by omega) (by omega)
  rw [← v k1 s1 e1 l1 hk1 hs1 hl1, ← v k2 s2 e2 l2 hk2 hs2 hl2,
    ← v k3 s3 e3 l3 hk3 hs3 hl3, ← v k4 s4 e4 l4 hk4 hs4 hl4]
  ring
theorem comb3_M {w N D L Q o : ℕ} {lv : ℕ → ℕ} (hw : 30 ≤ w) (hD : N + 1 ≤ 2 ^ D) (hN : N ≤ 2 ^ 60)
    (hQ : Q + 8 ≤ 2 ^ 60) (hs : ∀ k, 1 ≤ k → k ≤ 8 → Q - k * o ≤ 3 * L) (hL2 : L ≤ 2 ^ 25)
    (hQ16 : 16 ≤ Q)
    (a1 a2 a3 k1 k2 k3 s1 s2 s3 e1 e2 e3 l1 l2 l3 : ℕ)
    (ha : a1 ≤ 1024 ∧ a2 ≤ 1024 ∧ a3 ≤ 1024)
    (he : e1 ≤ 8 ∧ e2 ≤ 8 ∧ e3 ≤ 8) (hss : s1 ≤ 8 ∧ s2 ≤ 8 ∧ s3 ≤ 8)
    (hk : (1 ≤ k1 ∧ k1 ≤ 8) ∧ (1 ≤ k2 ∧ k2 ≤ 8) ∧ (1 ≤ k3 ∧ k3 ≤ 8))
    (hl1 : l1 = lowOf w L (k1 * o) (Q - k1 * o) e1 (lv k1))
    (hl2 : l2 = lowOf w L (k2 * o) (Q - k2 * o) e2 (lv k2))
    (hl3 : l3 = lowOf w L (k3 * o) (Q - k3 * o) e3 (lv k3)) :
    comb3 w N D (a1 * l1 + a2 * l2 + a3 * l3) a1 a2 a3
      (pipe w N Q (k1 * o) s1 e1 (lv k1)) (pipe w N Q (k2 * o) s2 e2 (lv k2))
      (pipe w N Q (k3 * o) s3 e3 (lv k3)) =
    packed (8 * w) N (fun i => a1 * M w Q o lv k1 s1 e1 i + a2 * M w Q o lv k2 s2 e2 i +
      a3 * M w Q o lv k3 s3 e3 i) := by
  have h := comb4_M (w := w) (lv := lv) hw hD hN hQ hs hL2 hQ16
    a1 a2 a3 0 k1 k2 k3 1 s1 s2 s3 0 e1 e2 e3 0 l1 l2 l3 (lowOf w L (1 * o) (Q - 1 * o) 0 (lv 1))
    ⟨ha.1, ha.2.1, ha.2.2, by omega⟩ ⟨he.1, he.2.1, he.2.2, by omega⟩
    ⟨hss.1, hss.2.1, hss.2.2, by omega⟩ ⟨hk.1, hk.2.1, hk.2.2, by omega⟩ hl1 hl2 hl3 rfl
  simpa only [comb3, comb4, zero_mul, add_zero] using h
theorem biasDecode (w L : ℕ) (hw : 0 < w) (e : ℕ → ℤ)
    (he : ∀ b < L, -(2 : ℤ) ^ (w - 1) ≤ e b ∧ e b < 2 ^ (w - 1)) (y : ℕ)
    (hy : (y : ℤ) ≡ ∑ b ∈ range L, e b * 2 ^ (w * b) [ZMOD 2 ^ (w * L)]) :
    ∀ b < L, ((lane w b ((y + 2 ^ (w - 1) * ones w L) % 2 ^ (w * L)) : ℕ) : ℤ) = e b + 2 ^ (w - 1) := by
  set g : ℕ → ℕ := fun b => (e b + 2 ^ (w - 1)).toNat with hg
  have hw2 : (2 : ℤ) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, pow_succ]; simp; ring
  have gval : ∀ b < L, ((g b : ℕ) : ℤ) = e b + 2 ^ (w - 1) := fun b hb => by
    simp only [hg]; rw [Int.toNat_of_nonneg (by linarith [(he b hb).1])]
  have fit : Fits w L g := fun b hb => by
    have := gval b hb; have h2 := (he b hb).2
    have : ((g b : ℕ) : ℤ) < 2 ^ w := by rw [this, hw2]; linarith
    exact_mod_cast this
  have hones : ones w L = packed w L (fun _ => 1) := ones_eq w L hw
  have hpk : ((packed w L g : ℕ) : ℤ) =
      ∑ b ∈ range L, e b * 2 ^ (w * b) + 2 ^ (w - 1) * ((ones w L : ℕ) : ℤ) := by
    rw [hones]
    simp only [packed, word]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [gval b (Finset.mem_range.mp hb), ← pow_mul]; ring
  have hmod : ((y + 2 ^ (w - 1) * ones w L : ℕ) : ℤ) ≡ ((packed w L g : ℕ) : ℤ) [ZMOD 2 ^ (w * L)] := by
    rw [hpk]; push_cast
    exact Int.ModEq.add_right _ hy
  have key : (y + 2 ^ (w - 1) * ones w L) % 2 ^ (w * L) = packed w L g := by
    have hp := packed_lt w L g fit
    have e1 : (y + 2 ^ (w - 1) * ones w L) % 2 ^ (w * L) = (packed w L g) % 2 ^ (w * L) := by
      have h := hmod
      unfold Int.ModEq at h
      exact_mod_cast h
    rw [e1, Nat.mod_eq_of_lt hp]
  intro b hb
  rw [key, lane_packed w L g fit]
  simp only [hb, ↓reduceIte]
  exact gval b hb
theorem biasMoment (M e0 base β : ℕ) (F : ℕ → ℕ) (E : ℕ → ℤ)
    (hF : ∀ b < M, (F b : ℤ) = E b + (if base ≤ b then (β : ℤ) else 0)) :
    ((∑ b ∈ range M, (b + e0) * F b : ℕ) : ℤ) =
      ∑ b ∈ range M, ((b + e0 : ℕ) : ℤ) * E b +
        (β : ℤ) * ∑ b ∈ range M, (if base ≤ b then ((b + e0 : ℕ) : ℤ) else 0) := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hF b (Finset.mem_range.mp hb)]
  split_ifs <;> ring
def packWord (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + (packWord w n (fun j => f (j + 1)) <<< w)
theorem packWord_eq (w n : ℕ) (f : ℕ → ℕ) : packWord w n f = packed w n f := by
  induction n generalizing f with
  | zero => simp [packWord, packed, word]
  | succ n ih =>
    rw [packWord, ih, Nat.shiftLeft_eq]
    show _ = word (2 ^ w) (n + 1) f
    rw [Nat.add_comm n 1, Words.split]
    simp only [word, Finset.sum_range_one, pow_zero, Nat.mul_one, pow_one]
    rw [Nat.mul_comm (2 ^ w)]
    exact congrArg _ (congrArg (· * 2 ^ w) (sum_congr rfl fun j _ => by rw [Nat.add_comm 1 j]))
def repeatSlots : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d + 1, w, v => repeatSlots d (2 * w) (v + (v <<< w))
theorem repeat_ok (d w v : ℕ) : repeatSlots d w v = packed w (2 ^ d) (fun _ => v) := by
  induction d generalizing w v with
  | zero => simp [repeatSlots, packed, word]
  | succ d ih =>
    rw [repeatSlots, ih, pow_succ', pairs]
    simp only [Nat.shiftLeft_eq]
def blockMask (d w k : ℕ) : ℕ := repeatSlots d w ((1 <<< k) - 1)
theorem blockMask_ok {w : ℕ} (wp : 0 < w) (d k : ℕ) : blockMask d w k = mask w (2 ^ d) k := by
  rw [blockMask, repeat_ok, mask_eq _ _ _ wp, Nat.one_shiftLeft]
def expand : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, h, x =>
    let r := expand d (2 * w) (2 * h) x
    let m := blockMask d (2 * h) w
    (r &&& m) + (((r >>> w) &&& m) <<< h)
theorem expand_eq (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2 ^ d) f) :
    expand d w h (packed w (2 ^ d) f) = packed h (2 ^ d) f := by
  induction d generalizing w h f with
  | zero => simp [expand, packed, word]
  | succ d ih =>
    let n := 2 ^ d
    let pair := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
    have sz : 2 ^ (d + 1) = 2 * n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2 * i) < 2 ^ w := fit _ (sz ▸ (by omega : 2 * i < 2 * n))
    have up (i : ℕ) (hi : i < n) : f (2 * i + 1) < 2 ^ w := fit _ (sz ▸ (by omega : 2 * i + 1 < 2 * n))
    have pairsFit : Fits (2 * w) n pair := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
    have inH : Fits (2 * h) n pair := fun i hi =>
      (pairsFit i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [sz, pairs w n f, expand, ih (2 * w) (2 * h) (by omega) (by omega) pair pairsFit,
      blockMask_ok (by omega : 0 < 2 * h)]
    have h0 := slice_eq (w := 2 * h) (n := n) (by omega) 0 w pair inH (by omega)
    have h1 := slice_eq (w := 2 * h) (n := n) (by omega) w w pair inH (by omega)
    simp only [Words.slice, Nat.shiftRight_zero] at h0 h1
    change (packed (2 * h) n pair &&& mask (2 * h) n w) +
      ((packed (2 * h) n pair >>> w) &&& mask (2 * h) n w) <<< h = packed h (2 * n) f
    rw [h0, h1, Nat.shiftLeft_eq, pack_scale, pack_add, pairs h n f]
    apply sum_congr rfl
    intro i hi
    have lp := read_pair le_rfl (lo i (mem_range.mp hi)) (up i (mem_range.mp hi))
    simp only [Nat.shiftRight_zero] at lp
    dsimp only
    rw [lp.1, lp.2]
theorem fits_pad {w n l : ℕ} {f : ℕ → ℕ} (fit : Fits w n f) :
    Fits w l (fun i => if i < n then f i else 0) := by
  intro i _; dsimp only; split
  · exact fit i (by assumption)
  · exact Nat.two_pow_pos _
theorem expand_n {d w h n : ℕ} (hp : 0 < h) (hw : w ≤ h) (hn : n ≤ 2 ^ d) (f : ℕ → ℕ) (fit : Fits w n f) :
    expand d w h (packed w n f) = packed h n f := by
  rw [← padded w n (2 ^ d) f hn, expand_eq d w h hp hw _ (fits_pad fit), padded h n _ f hn]
end MomentLaw
namespace PrimEnvelope
open Finset Words MomentLaw
structure FourierSpec (ι : Type*) where
  phiQ : ℕ
  phiQ_pos : 0 < phiQ
  coords : List ι
  fwd : ι → ℕ → ℤ
  inv : ℕ → ι → ℤ
  inv_spec : ∀ c < phiQ, ∀ d < phiQ,
    (1 : ℤ) + (coords.map (fun κ => inv c κ * fwd κ d)).sum = if c = d then (phiQ : ℤ) else 0
def D0 {ι : Type*} (F : FourierSpec ι) (v : ℕ → ℤ) : ℤ :=
  ∑ d ∈ range F.phiQ, v d
def D {ι : Type*} (F : FourierSpec ι) (v : ℕ → ℤ) (κ : ι) : ℤ :=
  ∑ d ∈ range F.phiQ, F.fwd κ d * v d
private theorem list_sum_finset_sum {ι α : Type*} (l : List ι) (s : Finset α) (f : ι → α → ℤ) :
    (l.map (fun κ => ∑ d ∈ s, f κ d)).sum = ∑ d ∈ s, (l.map (fun κ => f κ d)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
private theorem list_abs_sum_le {ι : Type*} (l : List ι) (f : ι → ℤ) :
    |(l.map f).sum| ≤ (l.map (fun κ => |f κ|)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
private theorem list_sum_le_sum {ι : Type*} (l : List ι) (f g : ι → ℤ)
    (h : ∀ κ ∈ l, f κ ≤ g κ) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun κ hκ => h κ (List.mem_cons_of_mem _ hκ))
private theorem list_mul_sum {ι : Type*} (c : ℤ) (l : List ι) (f : ι → ℤ) :
    c * (l.map f).sum = (l.map (fun κ => c * f κ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
private theorem list_sum_mul {ι : Type*} (l : List ι) (f : ι → ℤ) (c : ℤ) :
    (l.map f).sum * c = (l.map (fun κ => f κ * c)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
private theorem list_sum_natCast {ι : Type*} (l : List ι) (f : ι → ℕ) :
    (((l.map f).sum : ℕ) : ℤ) = (l.map (fun κ => (f κ : ℤ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
theorem inv_class {ι : Type*} (F : FourierSpec ι) (v : ℕ → ℤ) {c : ℕ} (hc : c < F.phiQ) :
    (F.phiQ : ℤ) * v c = D0 F v + (F.coords.map (fun κ => F.inv c κ * D F v κ)).sum := by
  have hterm : (F.coords.map (fun κ => F.inv c κ * D F v κ)).sum =
      ∑ d ∈ range F.phiQ, (F.coords.map (fun κ => F.inv c κ * F.fwd κ d)).sum * v d := by
    have h1 : F.coords.map (fun κ => F.inv c κ * D F v κ) =
        F.coords.map (fun κ => ∑ d ∈ range F.phiQ, F.inv c κ * F.fwd κ d * v d) := by
      refine List.map_congr_left fun κ _ => ?_
      unfold D
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [h1, list_sum_finset_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [list_sum_mul]
  rw [hterm]
  unfold D0
  rw [← Finset.sum_add_distrib]
  have hcomb : ∑ d ∈ range F.phiQ,
      (v d + (F.coords.map (fun κ => F.inv c κ * F.fwd κ d)).sum * v d) =
      ∑ d ∈ range F.phiQ, (if c = d then (F.phiQ : ℤ) else 0) * v d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← F.inv_spec c hc d (mem_range.mp hd)]
    ring
  rw [hcomb, Finset.sum_eq_single c]
  · simp
  · intro d _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (mem_range.mpr hc) h
private theorem rest_bound {ι : Type*} (F : FourierSpec ι) (S rhoT : ℕ) (thetaT : ι → ℕ)
    (v : ℕ → ℤ) (W : ℤ) (hW : 0 ≤ W)
    (hBudget : ∀ c < F.phiQ, (F.coords.map (fun κ => (F.inv c κ).natAbs * thetaT κ)).sum ≤ rhoT)
    (hCoord : ∀ κ ∈ F.coords, (S : ℤ) * |D F v κ| ≤ (thetaT κ : ℤ) * W)
    {c : ℕ} (hc : c < F.phiQ) :
    |(S : ℤ) * (F.coords.map (fun κ => F.inv c κ * D F v κ)).sum| ≤ (rhoT : ℤ) * W := by
  have hS0 : (0 : ℤ) ≤ S := Nat.cast_nonneg S
  rw [abs_mul, abs_of_nonneg hS0]
  calc
    (S : ℤ) * |(F.coords.map (fun κ => F.inv c κ * D F v κ)).sum|
      ≤ (S : ℤ) * (F.coords.map (fun κ => |F.inv c κ * D F v κ|)).sum :=
        mul_le_mul_of_nonneg_left (list_abs_sum_le _ _) hS0
    _ = (F.coords.map (fun κ => |F.inv c κ| * ((S : ℤ) * |D F v κ|))).sum := by
        rw [list_mul_sum]
        congr 1
        refine List.map_congr_left fun κ _ => ?_
        rw [abs_mul]; ring
    _ ≤ (F.coords.map (fun κ => |F.inv c κ| * ((thetaT κ : ℤ) * W))).sum := by
        refine list_sum_le_sum _ _ _ fun κ hκ =>
          mul_le_mul_of_nonneg_left (hCoord κ hκ) (abs_nonneg _)
    _ = (((F.coords.map (fun κ => (F.inv c κ).natAbs * thetaT κ)).sum : ℕ) : ℤ) * W := by
        rw [list_sum_natCast, list_sum_mul]
        congr 1
        refine List.map_congr_left fun κ _ => ?_
        rw [Nat.cast_mul, Int.natCast_natAbs]; ring
    _ ≤ (rhoT : ℤ) * W := by
        apply mul_le_mul_of_nonneg_right _ hW
        exact_mod_cast hBudget c hc
theorem env_lower {ι : Type*} (F : FourierSpec ι) (S rhoT : ℕ) (hS : 0 < S) (thetaT : ι → ℕ)
    (v : ℕ → ℤ) (T W : ℤ) (hW : 0 ≤ W)
    (hBudget : ∀ c < F.phiQ, (F.coords.map (fun κ => (F.inv c κ).natAbs * thetaT κ)).sum ≤ rhoT)
    (h0 : (S : ℤ) * ((F.phiQ : ℤ) * T) + (rhoT : ℤ) * W ≤ (S : ℤ) * D0 F v)
    (hCoord : ∀ κ ∈ F.coords, (S : ℤ) * |D F v κ| ≤ (thetaT κ : ℤ) * W) :
    ∀ c < F.phiQ, T ≤ v c := by
  intro c hc
  have hinv := inv_class F v hc
  have hr := neg_abs_le ((S : ℤ) * (F.coords.map (fun κ => F.inv c κ * D F v κ)).sum)
  have hb := rest_bound F S rhoT thetaT v W hW hBudget hCoord hc
  have hSphi : (0 : ℤ) < (S : ℤ) * (F.phiQ : ℤ) :=
    mul_pos (Nat.cast_pos.mpr hS) (Nat.cast_pos.mpr F.phiQ_pos)
  have hmul : (S : ℤ) * (F.phiQ : ℤ) * T ≤ (S : ℤ) * (F.phiQ : ℤ) * v c := by
    have h1 : (S : ℤ) * ((F.phiQ : ℤ) * v c) =
        (S : ℤ) * D0 F v + (S : ℤ) * (F.coords.map (fun κ => F.inv c κ * D F v κ)).sum := by
      rw [hinv, mul_add]
    linarith only [h0, hr, hb, h1]
  exact le_of_mul_le_mul_left hmul hSphi
theorem env_upper {ι : Type*} (F : FourierSpec ι) (S rhoT : ℕ) (hS : 0 < S) (thetaT : ι → ℕ)
    (v : ℕ → ℤ) (T W : ℤ) (hW : 0 ≤ W)
    (hBudget : ∀ c < F.phiQ, (F.coords.map (fun κ => (F.inv c κ).natAbs * thetaT κ)).sum ≤ rhoT)
    (h0 : (S : ℤ) * D0 F v + (rhoT : ℤ) * W ≤ (S : ℤ) * ((F.phiQ : ℤ) * T))
    (hCoord : ∀ κ ∈ F.coords, (S : ℤ) * |D F v κ| ≤ (thetaT κ : ℤ) * W) :
    ∀ c < F.phiQ, v c ≤ T := by
  intro c hc
  have hinv := inv_class F v hc
  have hr := le_abs_self ((S : ℤ) * (F.coords.map (fun κ => F.inv c κ * D F v κ)).sum)
  have hb := rest_bound F S rhoT thetaT v W hW hBudget hCoord hc
  have hSphi : (0 : ℤ) < (S : ℤ) * (F.phiQ : ℤ) :=
    mul_pos (Nat.cast_pos.mpr hS) (Nat.cast_pos.mpr F.phiQ_pos)
  have hmul : (S : ℤ) * (F.phiQ : ℤ) * v c ≤ (S : ℤ) * (F.phiQ : ℤ) * T := by
    have h1 : (S : ℤ) * ((F.phiQ : ℤ) * v c) =
        (S : ℤ) * D0 F v + (S : ℤ) * (F.coords.map (fun κ => F.inv c κ * D F v κ)).sum := by
      rw [hinv, mul_add]
    linarith only [h0, hr, hb, h1]
  exact le_of_mul_le_mul_left hmul hSphi
def EnvFacts0 {ι : Type*} (F : FourierSpec ι) (S rhoT : ℕ)
    (refLo refHi : ℕ → ℤ) (shortLo shortHi : ℕ → ℕ → ℤ) (i : ℕ) : Prop :=
  let W := refHi i - refLo i
  (S : ℤ) * ((F.phiQ : ℤ) * refLo i) + (rhoT : ℤ) * W ≤ (S : ℤ) * D0 F (fun c => shortLo c i) ∧
  (S : ℤ) * D0 F (fun c => shortHi c i) + (rhoT : ℤ) * W ≤ (S : ℤ) * ((F.phiQ : ℤ) * refHi i)
def EnvFactsCoord {ι : Type*} (F : FourierSpec ι) (S : ℕ) (thetaT : ι → ℕ)
    (refLo refHi : ℕ → ℤ) (shortLo shortHi : ℕ → ℕ → ℤ) (κ : ι) (i : ℕ) : Prop :=
  let W := refHi i - refLo i
  (S : ℤ) * |D F (fun c => shortLo c i) κ| ≤ (thetaT κ : ℤ) * W ∧
  (S : ℤ) * |D F (fun c => shortHi c i) κ| ≤ (thetaT κ : ℤ) * W
theorem boxes_of_env {ι : Type*} (F : FourierSpec ι) (S rhoT : ℕ) (hS : 0 < S) (thetaT : ι → ℕ)
    (nodeCount : ℕ) (refLo refHi : ℕ → ℤ) (shortLo shortHi : ℕ → ℕ → ℤ)
    (hW : ∀ i < nodeCount, refLo i ≤ refHi i)
    (hBudget : ∀ c < F.phiQ, (F.coords.map (fun κ => (F.inv c κ).natAbs * thetaT κ)).sum ≤ rhoT)
    (h0 : ∀ i < nodeCount, EnvFacts0 F S rhoT refLo refHi shortLo shortHi i)
    (hC : ∀ κ ∈ F.coords, ∀ i < nodeCount, EnvFactsCoord F S thetaT refLo refHi shortLo shortHi κ i) :
    ∀ c < F.phiQ, ∀ i < nodeCount, refLo i ≤ shortLo c i ∧ shortHi c i ≤ refHi i := by
  intro c hc i hi
  have hWi : 0 ≤ refHi i - refLo i := sub_nonneg.mpr (hW i hi)
  obtain ⟨h0l, h0u⟩ := h0 i hi
  refine ⟨env_lower F S rhoT hS thetaT (fun c => shortLo c i) (refLo i) (refHi i - refLo i) hWi
      hBudget h0l (fun κ hκ => (hC κ hκ i hi).1) c hc,
    env_upper F S rhoT hS thetaT (fun c => shortHi c i) (refHi i) (refHi i - refLo i) hWi
      hBudget h0u (fun κ hκ => (hC κ hκ i hi).2) c hc⟩
theorem cells_of_env {ι : Type*} {q : ℕ} (F : FourierSpec ι) (res : ℕ → ℕ)
    (hres : ∀ a < q, a.Coprime q → ∃ c < F.phiQ, res c = a)
    (S rhoT : ℕ) (hS : 0 < S) (thetaT : ι → ℕ)
    (cellCount : ℕ) (refLo refHi : ℕ → ℤ) (shortLo shortHi : ℕ → ℕ → ℤ)
    (CellBound : ℕ → ℕ → Prop)
    (hW : ∀ i < cellCount + 1, refLo i ≤ refHi i)
    (hBudget : ∀ c < F.phiQ, (F.coords.map (fun κ => (F.inv c κ).natAbs * thetaT κ)).sum ≤ rhoT)
    (h0 : ∀ i < cellCount + 1, EnvFacts0 F S rhoT refLo refHi shortLo shortHi i)
    (hC : ∀ κ ∈ F.coords, ∀ i < cellCount + 1, EnvFactsCoord F S thetaT refLo refHi shortLo shortHi κ i)
    (hBridge : ∀ c < F.phiQ, ∀ i < cellCount,
      refLo i ≤ shortLo c i → shortHi c (i + 1) ≤ refHi (i + 1) → CellBound (res c) i) :
    ∀ a < q, a.Coprime q → ∀ i < cellCount, CellBound a i := by
  have hboxes := boxes_of_env F S rhoT hS thetaT (cellCount + 1) refLo refHi shortLo shortHi
    hW hBudget h0 hC
  intro a ha hcop i hi
  obtain ⟨c, hc, rfl⟩ := hres a ha hcop
  exact hBridge c hc i hi (hboxes c hc i (by omega)).1 (hboxes c hc (i + 1) (by omega)).2
theorem swar_ar0lo {S phiQ bias pl nl bp bn tl th r : ℕ} {lo hi Dval : ℤ}
    (htl : (tl : ℤ) = (bias : ℤ) + lo) (hth : (th : ℤ) = (bias : ℤ) + hi)
    (hD : (pl : ℤ) - nl - ((bp : ℤ) - bn) = Dval)
    (h : (S * phiQ) * tl + r * th + S * (nl + bp) ≤ S * (pl + bn) + (S * phiQ) * bias + r * tl) :
    (S : ℤ) * ((phiQ : ℤ) * lo) + (r : ℤ) * (hi - lo) ≤ (S : ℤ) * Dval := by
  have h' := (Nat.cast_le (α := ℤ)).mpr h
  push_cast at h'
  rw [htl, hth] at h'
  rw [← hD]
  ring_nf at h' ⊢
  linarith
theorem swar_ar0hi {S phiQ bias ph nh bp bn tl th r : ℕ} {lo hi Dval : ℤ}
    (htl : (tl : ℤ) = (bias : ℤ) + lo) (hth : (th : ℤ) = (bias : ℤ) + hi)
    (hD : (ph : ℤ) - nh - ((bp : ℤ) - bn) = Dval)
    (h : S * (ph + bn) + r * th + (S * phiQ) * bias ≤ S * (nh + bp) + r * tl + (S * phiQ) * th) :
    (S : ℤ) * Dval + (r : ℤ) * (hi - lo) ≤ (S : ℤ) * ((phiQ : ℤ) * hi) := by
  have h' := (Nat.cast_le (α := ℤ)).mpr h
  push_cast at h'
  rw [htl, hth] at h'
  rw [← hD]
  ring_nf at h' ⊢
  linarith
theorem swar_arAbs {S bias pl nl bp bn tl th t : ℕ} {lo hi Dval : ℤ}
    (htl : (tl : ℤ) = (bias : ℤ) + lo) (hth : (th : ℤ) = (bias : ℤ) + hi)
    (hD : (pl : ℤ) - nl - ((bp : ℤ) - bn) = Dval)
    (h1 : S * (pl + bn) + t * tl ≤ S * (nl + bp) + t * th)
    (h2 : S * (nl + bp) + t * tl ≤ S * (pl + bn) + t * th) :
    (S : ℤ) * |Dval| ≤ (t : ℤ) * (hi - lo) := by
  have h1' := (Nat.cast_le (α := ℤ)).mpr h1
  have h2' := (Nat.cast_le (α := ℤ)).mpr h2
  push_cast at h1' h2'
  rw [htl, hth] at h1' h2'
  have hS0 : (0 : ℤ) ≤ S := Nat.cast_nonneg S
  rw [show (S : ℤ) * |Dval| = |(S : ℤ) * Dval| by rw [abs_mul, abs_of_nonneg hS0], ← hD]
  apply abs_le.mpr
  constructor <;> (ring_nf at h1' h2' ⊢; linarith)
end PrimEnvelope
end Cyclo43
