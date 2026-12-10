import Mathlib

noncomputable section
namespace Ap2PowWords
open Finset

def word (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * b ^ i

theorem split (b l h : ℕ) (f : ℕ → ℕ) : word b (l + h) f =
    word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b ^ n) b]
    omega

private theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b) (val : ∀ i < n, f i < b) {i : ℕ} (hi : i < n) :
    (word b n f / b ^ i) % b = f i := by
  let k := n - (i + 1)
  have eq : n = i + (1 + k) := by dsimp [k]; omega
  have low := word_bound b i f hb (fun j hj => val j (by omega))
  have v := val i hi
  have bp : 0 < b ^ i := Nat.pow_pos hb
  rw [eq, split, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt low, zero_add, split]
  simp only [word, Finset.range_one, Finset.sum_singleton, Nat.add_zero, pow_zero, Nat.mul_one, pow_one,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v]

def lane (w i x : ℕ) := (x >>> (w * i)) % (2 ^ w)

theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    lane w i (word (2 ^ w) n f) = f i := by
  rw [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  exact digit_word _ _ _ (Nat.two_pow_pos _) val hi

theorem lane_shift_mask {w k s i x mask : ℕ} (hs : k + s ≤ w)
    (hm : lane w i mask = 2 ^ k - 1) :
    lane w i ((x >>> s) &&& mask) = ((lane w i x) >>> s) % (2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have bit := congrArg (fun z : ℕ => z.testBit j) hm
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at bit
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hj : j < k
  · have jw : j < w := by omega
    have jsw : s + j < w := by omega
    simp [hj, jw, jsw] at bit ⊢
    rw [bit]
    simp [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
  · by_cases jw : j < w
    · simp [hj, jw] at bit ⊢
      simp [bit]
    · simp [hj, jw]

theorem affine (w n x s : ℕ) (f : ℕ → ℕ) :
    word (2 ^ w) n f * x + word (2 ^ w) n (fun _ => s) =
      word (2 ^ w) n (fun i => x * f i + s) := by
  simp only [word, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

theorem rounded_digit {w n k shift x i : ℕ} (f : ℕ → ℕ) (hi : i < n) (layout : k + shift ≤ w)
    (cap : ∀ r < n, x * f r + (2 ^ shift - 1) < 2 ^ w)
    (small : (x * f i + (2 ^ shift - 1)) / 2 ^ shift < 2 ^ k) (_hk : 0 < k) :
    lane w i (((word (2 ^ w) n f * x + word (2 ^ w) n (fun _ => 2 ^ shift - 1)) >>> shift) &&&
      word (2 ^ w) n (fun _ => 2 ^ k - 1)) = (x * f i + (2 ^ shift - 1)) / 2 ^ shift := by
  have lm : ∀ r < n, 2 ^ k - 1 < 2 ^ w := by
    intro r _
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ w)
    have pos := Nat.two_pow_pos k
    omega
  rw [lane_shift_mask layout (lane_word _ _ _ lm hi), affine, lane_word _ _ _ cap hi,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt small]

end Ap2PowWords

namespace Ap2PowMomentLaw
open Finset Ap2PowWords

abbrev packed (w n : ℕ) (f : ℕ → ℕ) := word (2 ^ w) n f
abbrev Fits (w n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < 2 ^ w
def ones (w n : ℕ) := ((1 <<< (w * n)) - 1) / ((1 <<< w) - 1)
def mask (w n k : ℕ) := ones w n * ((1 <<< k) - 1)
def slice (w n s k x : ℕ) := (x >>> s) &&& mask w n k

theorem pack_scale (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    packed w n f * a = packed w n (fun i => f i * a) := by
  simp only [packed, word, Finset.sum_mul, mul_right_comm (f _) _ a]

theorem scale_pack (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    a * packed w n f = packed w n (fun i => a * f i) := by
  rw [Nat.mul_comm, pack_scale]; simp only [Nat.mul_comm]

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    packed w n f + packed w n g = packed w n (fun i => f i + g i) := by
  simp [packed, word, add_mul, Finset.sum_add_distrib]

theorem pack_sub (w n : ℕ) (f g : ℕ → ℕ) (le : ∀ i < n, g i ≤ f i) :
    packed w n f - packed w n g = packed w n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (le i (mem_range.mp hi))]

theorem pack_congr (w n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : packed w n f = packed w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem ones_eq (w n : ℕ) (wp : 0 < w) : ones w n = packed w n (fun _ => 1) := by
  have pos : 0 < 2 ^ w - 1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  have step (j : ℕ) : packed w j (fun _ => 1) * (2 ^ w - 1) = (2 ^ w) ^ j - 1 := by
    induction j with
    | zero => simp [packed, word]
    | succ j ih =>
      change (∑ i ∈ range (j + 1), 1 * (2 ^ w) ^ i) * (2 ^ w - 1) = _
      rw [sum_range_succ, Nat.add_mul, one_mul]
      change packed w j (fun _ => 1) * (2 ^ w - 1) + _ = _
      rw [ih, pow_succ, Nat.mul_sub, Nat.mul_one]
      have h : 0 < (2 ^ w) ^ j := Nat.pow_pos (Nat.two_pow_pos w)
      have b := Nat.le_mul_of_pos_right ((2 ^ w) ^ j) (Nat.two_pow_pos w)
      omega
  rw [ones, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ← step, Nat.mul_div_cancel _ pos]

theorem constant_eq (w n v : ℕ) (wp : 0 < w) : ones w n * v = packed w n (fun _ => v) := by
  rw [ones_eq w n wp, pack_scale]; simp only [one_mul]

theorem mask_eq (w n k : ℕ) (wp : 0 < w) : mask w n k = packed w n (fun _ => 2 ^ k - 1) := by
  rw [mask, Nat.one_shiftLeft, constant_eq _ _ _ wp]

theorem packed_lt (w n : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) : packed w n f < 2 ^ (w * n) := by
  rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fit

theorem extWord {w n x : ℕ} {f : ℕ → ℕ} (wp : 0 < w) (whole : x < (2 ^ w) ^ n)
    (fit : Fits w n f) (he : ∀ i < n, lane w i x = f i) : x = packed w n f := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases live : j / w < n
  · have bit := congrArg (fun z : ℕ => z.testBit (j % w)) ((he _ live).trans (lane_word w n f fit live).symm)
    have hb : j % w < w := Nat.mod_lt _ wp
    simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb, decide_true, Bool.true_and,
      Nat.div_add_mod] using bit
  · have jb : w * n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (Nat.le_of_not_lt live)
    have cap : (2 ^ w) ^ n ≤ 2 ^ j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) jb
    rw [Nat.testBit_lt_two_pow (whole.trans_le cap), Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le cap)]

theorem slice_eq {w n : ℕ} (wp : 0 < w) (s k : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) (hks : k + s ≤ w) :
    slice w n s k (packed w n f) = packed w n (fun i => ((f i) >>> s) % (2 ^ k)) := by
  have subrad : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have mf (i : ℕ) (_ : i < n) : 2 ^ k - 1 < 2 ^ w := by have := Nat.two_pow_pos k; omega
  apply extWord wp
  · unfold slice
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [mask_eq _ _ _ wp]; exact word_bound _ _ _ (Nat.two_pow_pos w) mf)
  · intro i _; exact (Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le subrad
  · intro i hi
    rw [slice, lane_shift_mask hks (by rw [mask_eq _ _ _ wp]; exact lane_word w n _ mf hi), lane_word w n _ fit hi]

theorem low_lanes (w m x : ℕ) (wp : 0 < w) :
    x % (1 <<< (w * m)) = packed w m (fun t => lane w t x) := by
  apply extWord wp
  · rw [Nat.one_shiftLeft, ← pow_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact fun i _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro i hi
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.one_shiftLeft]
    by_cases hj : j < w
    · have hb : w * i + j < w * m := by
        have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at this; omega
      simp [hj, hb]
    · simp [hj]

theorem lane_shr (w t c x : ℕ) : lane w t (x >>> (w * c)) = lane w (t + c) x := by
  simp only [lane, ← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm]

theorem lane_shl (w a j value : ℕ) (_hw : 0 < w) :
    lane w j (value <<< (w * a)) = if a ≤ j then lane w (j - a) value else 0 := by
  split <;> rename_i h
  · have addr : w * j = w * a + w * (j - a) := by rw [← Nat.mul_add, Nat.add_sub_of_le h]
    simp only [lane, addr, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]
  · apply Nat.eq_of_testBit_eq
    intro b
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases live : b < w
    · have hstep := Nat.mul_le_mul_left w (Nat.lt_of_not_ge h)
      have below : ¬ w * a ≤ w * j + b := by rw [Nat.mul_succ] at hstep; omega
      simp [live, below]
    · simp [live]

theorem lane_packed (w n : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) (t : ℕ) :
    lane w t (packed w n f) = if t < n then f t else 0 := by
  split <;> rename_i h
  · exact lane_word w n f fit h
  · have big : packed w n f < 2 ^ (w * t) :=
      (packed_lt w n f fit).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (by omega)))
    simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt big, Nat.zero_mod]

theorem padded (w n l : ℕ) (f : ℕ → ℕ) (hn : n ≤ l) :
    packed w l (fun i => if i < n then f i else 0) = packed w n f := by
  let z := fun i => if i < n then f i else 0
  have low : packed w n z = packed w n f := by
    apply sum_congr rfl; intro i hi; simp only [z, mem_range.mp hi, ite_true]
  have high : packed w (l - n) (fun j => z (n + j)) = 0 := by
    apply sum_eq_zero; intro j _; simp only [z, show ¬ n + j < n by omega, ite_false, zero_mul]
  change word (2 ^ w) n z = _ at low
  change word (2 ^ w) (l - n) (fun j => z (n + j)) = 0 at high
  calc
    packed w l z = packed w (n + (l - n)) z := congrArg (fun k => packed w k z) (by omega)
    _ = _ := (Ap2PowWords.split _ _ _ _).trans (by rw [low, high, Nat.mul_zero, Nat.add_zero])

theorem pairs (w m : ℕ) (f : ℕ → ℕ) : packed w (2 * m) f =
    packed (2 * w) m (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w) := by
  induction m with
  | zero => simp [packed, word]
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [packed, word, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    have sq : (2 ^ w) ^ (2 * m) = (2 ^ (2 * w)) ^ m := by simp only [← pow_mul]; congr 1; ring
    rw [pow_succ, sq]; ring

theorem pair_bound {h w : ℕ} (hw : h ≤ w) {x y : ℕ} (hx : x < 2 ^ h) (hy : y < 2 ^ h) :
    x + y * 2 ^ w < 2 ^ (2 * w) := by
  have he : 2 ^ h ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have low := hx.trans_le he
  have high := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (hy.trans_le he))
  rw [Nat.succ_mul] at high
  rw [two_mul, pow_add]; omega

theorem read_pair {h w x y : ℕ} (hw : h ≤ w) (hx : x < 2 ^ h) (hy : y < 2 ^ h) :
    ((x + y * 2 ^ w) >>> 0) % (2 ^ h) = x ∧ ((x + y * 2 ^ w) >>> w) % (2 ^ h) = y := by
  have hi : x < 2 ^ w := hx.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have dvd := pow_dvd_pow (2 : ℕ) hw
  have m : (x + y * 2 ^ w) % (2 ^ h) = x := by
    calc
      _ = ((x + y * 2 ^ w) % (2 ^ w)) % (2 ^ h) := (Nat.mod_mod_of_dvd _ dvd).symm
      _ = x := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hx]
  simp only [Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt hi, Nat.zero_add, Nat.mod_eq_of_lt hy, m, true_and]

def evens (w m x : ℕ) := x &&& mask (2 * w) m w
def odds (w m x : ℕ) := (x >>> w) &&& mask (2 * w) m w

theorem evens_eq {w m : ℕ} (_wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2 * m) f) :
    evens w m (packed w (2 * m) f) = packed (2 * w) m (fun i => f (2 * i)) := by
  let g := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
  have lo (i : ℕ) (hi : i < m) := fit (2 * i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2 * i + 1) (by omega)
  have cap : Fits (2 * w) m g := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
  have e := slice_eq (w := 2 * w) (n := m) (by omega) 0 w g cap (by omega)
  rw [slice, Nat.shiftRight_zero] at e
  rw [evens, pairs, e]
  exact pack_congr _ _ fun i hi => (read_pair le_rfl (lo i hi) (up i hi)).1

theorem odds_eq {w m : ℕ} (_wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2 * m) f) :
    odds w m (packed w (2 * m) f) = packed (2 * w) m (fun i => f (2 * i + 1)) := by
  let g := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
  have lo (i : ℕ) (hi : i < m) := fit (2 * i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2 * i + 1) (by omega)
  have cap : Fits (2 * w) m g := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
  have e := slice_eq (w := 2 * w) (n := m) (by omega) w w g cap (by omega)
  rw [odds, pairs]
  exact e.trans (pack_congr _ _ fun i hi => (read_pair le_rfl (lo i hi) (up i hi)).2)

def total (f : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, f j
def cumulative (f : ℕ → ℕ) (i : ℕ) := total f (i + 1)

theorem word_mod (w n : ℕ) (f : ℕ → ℕ) :
    packed w n f ≡ total f n [MOD 2 ^ w - 1] := by
  have b : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := by
    rcases Nat.eq_zero_or_pos (2 ^ w - 1) with h | h
    · rw [h]; exact Nat.modEq_zero_iff.mpr (by have := Nat.two_pow_pos w; omega)
    · exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr (dvd_refl _) |>.symm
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
          (∑ j ∈ range n, f j * (2 ^ w) ^ j) + cumulative f n * (2 ^ w) ^ n * (2 ^ w - 1) + f n * (2 ^ w) ^ n := by ring
      _ = (2 ^ w) ^ n * cumulative f n + cumulative f n * (2 ^ w) ^ n * (2 ^ w - 1) := by rw [ih, hz]; ring
      _ = (2 ^ w) ^ n * 2 ^ w * cumulative f n := by
        obtain ⟨m, hm⟩ : ∃ m, 2 ^ w = m + 1 := ⟨2 ^ w - 1, hb⟩
        rw [hm, Nat.add_sub_cancel]; ring

def prefixW (w n x : ℕ) :=
  (((x % ((1 <<< w) - 1)) <<< (w * n)) - x) / ((1 <<< w) - 1)

theorem prefix_eq {w : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (n : ℕ) (small : total f n < 2 ^ w - 1) :
    prefixW w n (packed w n f) = packed w n (cumulative f) := by
  have mod := word_mod w n f
  change _ % _ = _ % _ at mod
  rw [Nat.mod_eq_of_lt small] at mod
  have pos : 0 < 2 ^ w - 1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  rw [prefixW, Nat.one_shiftLeft, mod, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm (total f n), ← telescope,
    Nat.add_sub_cancel, Nat.mul_div_cancel _ pos]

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
    have high (i : ℕ) (hi : i < n) : (g i >>> w) % (2 ^ w) = f (2 * i + 1) := (read_pair le_rfl (lo i hi) (up i hi)).2
    rw [sz, pairs w n f, weighted, Nat.one_shiftLeft]
    change 2 * weighted d (2 * w) (packed (2 * w) n g) + (slice (2 * w) n w w (packed (2 * w) n g) <<< w) = _
    rw [ih (2 * w) (by omega) g hfit, slice_eq (by omega) _ _ g hfit (by omega)]
    rw [Nat.mul_comm 2, Nat.shiftLeft_eq, pack_scale, pack_scale, pack_add, pairs]
    apply sum_congr rfl; intro i hi; dsimp only; rw [high i (mem_range.mp hi)]; dsimp only [g]; ring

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
    rw [repetitions, Nat.one_shiftLeft, Nat.shiftLeft_eq, ih, show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; omega]
    unfold packed
    rw [Ap2PowWords.split (2 ^ w) (2 ^ d) (2 ^ d) (fun _ => 1)]
    simp only [← pow_mul, Nat.mul_comm]

def upperDigits (d w x : ℕ) :=
  let stripe := repetitions (2 * w) d
  ((x >>> w) &&& ((stripe <<< w) - stripe)) <<< w

theorem upperDigits_ok (d w x : ℕ) (hw : 0 < w) :
    upperDigits d w x = (slice (2 * w) (1 <<< d) w w x) <<< w := by
  rw [upperDigits, repetitions_ok _ d (by omega), slice, mask, Nat.one_shiftLeft,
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
  have fit : Fits w (2 ^ d) g := fun i _ => by dsimp only [g]; split; exact h i (by assumption); exact Nat.two_pow_pos _
  rw [← pad, fast_eq _ _ _ hw, weighted_ok _ _ hw _ fit]
  have z : (fun i => i * g i) = (fun i => if i < n then i * f i else 0) := by
    funext i; dsimp only [g]; split <;> simp_all
  rw [z, padded _ _ _ _ hn]

def cnt8 (g : ℕ → ℕ) (b : ℕ) := g (8 * b) + g (8 * b + 1) + g (8 * b + 2) + g (8 * b + 3) +
  g (8 * b + 4) + g (8 * b + 5) + g (8 * b + 6) + g (8 * b + 7)
def delta8 (g : ℕ → ℕ) (b : ℕ) := g (8 * b + 1) + 2 * g (8 * b + 2) + 3 * g (8 * b + 3) +
  4 * g (8 * b + 4) + 5 * g (8 * b + 5) + 6 * g (8 * b + 6) + 7 * g (8 * b + 7)

def fold (nb z : ℕ) : ℕ × ℕ :=
  let o1 := odds 30 (2 * (2 * nb)) z
  let y1 := evens 30 (2 * (2 * nb)) z + o1
  let h2 := odds 60 (2 * nb) y1
  let y2 := evens 60 (2 * nb) y1 + h2
  let d2 := evens 60 (2 * nb) o1 + odds 60 (2 * nb) o1 + 2 * h2
  let h3 := odds 120 nb y2
  (evens 120 nb y2 + h3, evens 120 nb d2 + odds 120 nb d2 + 4 * h3)

theorem fold_eq (nb : ℕ) (g : ℕ → ℕ) (fit : Fits 30 (2 * (2 * (2 * nb))) g) :
    fold nb (packed 30 (2 * (2 * (2 * nb))) g) = (packed 240 nb (cnt8 g), packed 240 nb (delta8 g)) := by
  have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have c60 : (2 : ℕ) ^ 60 = 1152921504606846976 := by norm_num
  have e1 := odds_eq (by decide) g fit
  have e0 := evens_eq (by decide) g fit
  have fo1 : Fits 60 (2 * (2 * nb)) (fun i => g (2 * i + 1)) := fun i hi => by
    have := fit (2 * i + 1) (by omega); dsimp only; rw [c60]; rw [c30] at this; omega
  have fy1 : Fits 60 (2 * (2 * nb)) (fun i => g (2 * i) + g (2 * i + 1)) := fun i hi => by
    have := fit (2 * i + 1) (by omega); have := fit (2 * i) (by omega); dsimp only; rw [c60]; rw [c30] at *; omega
  have y1 : evens 30 (2 * (2 * nb)) (packed 30 (2 * (2 * (2 * nb))) g) +
      odds 30 (2 * (2 * nb)) (packed 30 (2 * (2 * (2 * nb))) g) =
      packed 60 (2 * (2 * nb)) (fun i => g (2 * i) + g (2 * i + 1)) := by rw [e0, e1, pack_add]
  have h2 := odds_eq (by decide) _ fy1
  have l2 := evens_eq (by decide) _ fy1
  have o2 := odds_eq (by decide) _ fo1
  have p2 := evens_eq (by decide) _ fo1
  let y2f := fun j => g (2 * (2 * j)) + g (2 * (2 * j) + 1) + (g (2 * (2 * j + 1)) + g (2 * (2 * j + 1) + 1))
  let d2f := fun j => g (2 * (2 * j) + 1) + g (2 * (2 * j + 1) + 1) +
    2 * (g (2 * (2 * j + 1)) + g (2 * (2 * j + 1) + 1))
  have fy2 : Fits 120 (2 * nb) y2f := fun j hj => by
    have := fit (2 * (2 * j)) (by omega); have := fit (2 * (2 * j) + 1) (by omega)
    have := fit (2 * (2 * j + 1)) (by omega); have := fit (2 * (2 * j + 1) + 1) (by omega)
    have c120 : (2 : ℕ) ^ 120 = 1329227995784915872903807060280344576 := by norm_num
    simp only [y2f]; rw [c120]; rw [c30] at *; omega
  have fd2 : Fits 120 (2 * nb) d2f := fun j hj => by
    have := fit (2 * (2 * j)) (by omega); have := fit (2 * (2 * j) + 1) (by omega)
    have := fit (2 * (2 * j + 1)) (by omega); have := fit (2 * (2 * j + 1) + 1) (by omega)
    have c120 : (2 : ℕ) ^ 120 = 1329227995784915872903807060280344576 := by norm_num
    simp only [d2f]; rw [c120]; rw [c30] at *; omega
  have y2 : packed 120 (2 * nb) (fun j => g (2 * (2 * j)) + g (2 * (2 * j) + 1)) +
      packed 120 (2 * nb) (fun j => g (2 * (2 * j + 1)) + g (2 * (2 * j + 1) + 1)) = packed 120 (2 * nb) y2f := pack_add ..
  have d2 : packed 120 (2 * nb) (fun j => g (2 * (2 * j) + 1)) +
      packed 120 (2 * nb) (fun j => g (2 * (2 * j + 1) + 1)) +
      2 * packed 120 (2 * nb) (fun j => g (2 * (2 * j + 1)) + g (2 * (2 * j + 1) + 1)) =
      packed 120 (2 * nb) d2f := by rw [scale_pack, pack_add, pack_add]
  have h3 := odds_eq (by decide) _ fy2
  have l3 := evens_eq (by decide) _ fy2
  have o3 := odds_eq (by decide) _ fd2
  have p3 := evens_eq (by decide) _ fd2
  simp only [fold]
  rw [y1, e1, h2, l2, o2, p2, y2, d2, h3, l3, o3, p3, pack_add, scale_pack, pack_add, pack_add]
  congr 1
  · exact pack_congr _ _ fun b _ => by simp only [y2f, cnt8]; ring_nf
  · exact pack_congr _ _ fun b _ => by simp only [y2f, d2f, delta8]; ring_nf

theorem cnt8_lt {g : ℕ → ℕ} (h : ∀ p, g p < 2 ^ 30) (b : ℕ) : cnt8 g b < 2 ^ 33 := by
  have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have c33 : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
  have := h (8 * b); have := h (8 * b + 1); have := h (8 * b + 2); have := h (8 * b + 3)
  have := h (8 * b + 4); have := h (8 * b + 5); have := h (8 * b + 6); have := h (8 * b + 7)
  simp only [cnt8]; rw [c33]; rw [c30] at *; omega

theorem delta8_lt {g : ℕ → ℕ} (h : ∀ p, g p < 2 ^ 30) (b : ℕ) : delta8 g b < 2 ^ 35 := by
  have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have c35 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have := h (8 * b); have := h (8 * b + 1); have := h (8 * b + 2); have := h (8 * b + 3)
  have := h (8 * b + 4); have := h (8 * b + 5); have := h (8 * b + 6); have := h (8 * b + 7)
  simp only [delta8]; rw [c35]; rw [c30] at *; omega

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
  have sp := Ap2PowWords.split (2 ^ w) 1 n h
  rw [Nat.add_comm 1 n] at sp
  have h0 : word (2 ^ w) 1 h < 2 ^ w := by
    simp only [word, Finset.sum_range_one, pow_zero, Nat.mul_one]; exact fit 0 (by omega)
  change word (2 ^ w) (n + 1) h >>> w = word (2 ^ w) n _
  rw [sp, Nat.shiftRight_eq_div_pow, pow_one, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt h0, Nat.zero_add]
  exact pack_congr _ _ fun i _ => by rw [Nat.add_comm 1 i]

def combine (N D low Y C : ℕ) :=
  low * ones 240 N + (prefixW 240 (N + 1) (Y + 8 * fast D 240 C) >>> 240)

theorem combine_eq (N D low : ℕ) (yv cv : ℕ → ℕ) (hD : N + 1 ≤ 2 ^ D) (fy : Fits 240 (N + 1) yv)
    (fc : Fits 240 (N + 1) cv) (small : total (fun b => yv b + 8 * (b * cv b)) (N + 1) < 2 ^ 240 - 1) :
    combine N D low (packed 240 (N + 1) yv) (packed 240 (N + 1) cv) =
      packed 240 N (fun i => low + total (fun b => yv b + 8 * (b * cv b)) (i + 2)) := by
  rw [combine, fast_ok (by decide) hD cv fc, scale_pack, pack_add, prefix_eq (by decide) _ _ small,
    shr_one, Nat.mul_comm low, constant_eq _ _ _ (by decide), pack_add]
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

theorem residue_word (L r x : ℕ) (hr : r < 3) :
    ((x >>> (30 * r)) &&& mask 90 L 30) = packed 90 L (fun m => lane 30 (3 * m + r) x) := by
  have ml : ∀ i < L, (2 : ℕ) ^ 30 - 1 < 2 ^ 90 := fun _ _ => by norm_num
  apply extWord (by decide)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [mask_eq _ _ _ (by decide)]; exact word_bound _ _ _ (Nat.two_pow_pos 90) ml)
  · exact fun i _ => (Nat.mod_lt _ (Nat.two_pow_pos 30)).trans (by norm_num)
  · intro i hi
    rw [lane_shift_mask (k := 30) (s := 30 * r) (by omega) (by rw [mask_eq _ _ _ (by decide)]; exact lane_word 90 L _ ml hi)]
    exact lane_sub 30 3 i r x hr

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
    apply sum_congr rfl; intro m _; rw [e, Nat.add_sub_cancel, hc m]; ring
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

def lowSums (L cut x : ℕ) : ℕ × ℕ :=
  let xl := x % (1 <<< (30 * cut))
  let u := (1 <<< 90) - 1
  let a0 := ((xl >>> (30 * 0)) &&& mask 90 L 30) % (u * u)
  let a1 := ((xl >>> (30 * 1)) &&& mask 90 L 30) % (u * u)
  let a2 := ((xl >>> (30 * 2)) &&& mask 90 L 30) % (u * u)
  (a0 % u + a1 % u + a2 % u, 3 * (a0 / u + a1 / u + a2 / u) + a1 % u + 2 * (a2 % u))

theorem lowSums_eq (L cut x : ℕ) (hc : cut ≤ 3 * L) (hL : L ≤ 2 ^ 25) :
    lowSums L cut x = (∑ t ∈ range cut, lane 30 t x, ∑ t ∈ range cut, t * lane 30 t x) := by
  have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have c25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have cu : (2 : ℕ) ^ 90 - 1 = 1237940039285380274899124223 := by norm_num
  have u_eq : (1 <<< 90) - 1 = 2 ^ 90 - 1 := by rw [Nat.one_shiftLeft]
  have hxl : ∀ t, lane 30 t (x % (1 <<< (30 * cut))) = if t < cut then lane 30 t x else 0 := fun t => by
    rw [low_lanes 30 cut x (by decide),
      lane_packed 30 cut (fun t => lane 30 t x) (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))]
  have hb : ∀ t, lane 30 t (x % (1 <<< (30 * cut))) < 2 ^ 30 := fun t => Nat.mod_lt _ (Nat.two_pow_pos _)
  have q2 : L * (L * 1073741824) ≤ 33554432 * (33554432 * 1073741824) :=
    Nat.mul_le_mul (c25 ▸ hL) (Nat.mul_le_mul_right _ (c25 ▸ hL))
  have lt0 (r : ℕ) : total (fun m => lane 30 (3 * m + r) (x % (1 <<< (30 * cut)))) L < 2 ^ 90 - 1 := by
    have t0 := total_cap (n := L) (f := fun m => lane 30 (3 * m + r) (x % (1 <<< (30 * cut)))) fun m _ => (hb _).le
    rw [cu]; rw [c30] at t0; omega
  have key (r : ℕ) (hr : r < 3) :
      (((x % (1 <<< (30 * cut))) >>> (30 * r)) &&& mask 90 L 30) % ((2 ^ 90 - 1) * (2 ^ 90 - 1)) =
        total (fun m => lane 30 (3 * m + r) (x % (1 <<< (30 * cut)))) L +
          (2 ^ 90 - 1) * total (fun m => m * lane 30 (3 * m + r) (x % (1 <<< (30 * cut)))) L := by
    rw [residue_word L r _ hr]
    apply mod_square
    have t0 := lt0 r
    have t1 := total_cap (n := L) (f := fun m => m * lane 30 (3 * m + r) (x % (1 <<< (30 * cut))))
      (L := L * 2 ^ 30) fun m hm => Nat.mul_le_mul hm.le (hb _).le
    rw [cu] at t0 ⊢; rw [c30] at t1
    have : (1237940039285380274899124223 : ℕ) * total (fun m => m * lane 30 (3 * m + r) (x % (1 <<< (30 * cut)))) L
        ≤ 1237940039285380274899124223 * (33554432 * (33554432 * 1073741824)) :=
      Nat.mul_le_mul_left _ (t1.trans q2)
    omega
  have split (S0 S1 : ℕ) (hs : S0 < 2 ^ 90 - 1) :
      (S0 + (2 ^ 90 - 1) * S1) % (2 ^ 90 - 1) = S0 ∧ (S0 + (2 ^ 90 - 1) * S1) / (2 ^ 90 - 1) = S1 := by
    have pos : 0 < 2 ^ 90 - 1 := by norm_num
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs],
      by rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hs, Nat.zero_add]⟩
  simp only [lowSums]
  rw [u_eq, key 0 (by decide), key 1 (by decide), key 2 (by decide)]
  obtain ⟨m0, d0⟩ := split _ _ (lt0 0)
  obtain ⟨m1, d1⟩ := split _ _ (lt0 1)
  obtain ⟨m2, d2⟩ := split _ _ (lt0 2)
  rw [m0, d0, m1, d1, m2, d2]
  have full : ∀ G : ℕ → ℕ, ∑ t ∈ range cut, G t * lane 30 t x =
      ∑ t ∈ range (3 * L), G t * lane 30 t (x % (1 <<< (30 * cut))) := by
    intro G
    rw [← sum_cut (fun t => G t * lane 30 t x) hc]
    exact sum_congr rfl fun t _ => by rw [hxl]; split <;> simp
  have f1 := full (fun _ => 1)
  have f2 := full (fun t => t)
  simp only [one_mul] at f1
  rw [f1, f2, regroup3, regroup3]
  refine Prod.ext ?_ ?_
  · simp only [total, ← Finset.sum_add_distrib, Nat.add_zero]
  · simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.add_zero]
    exact sum_congr rfl fun m _ => by ring

def zl (cut a x p : ℕ) := if a ≤ p then lane 30 (p - a + cut) x else 0

theorem zl_lt (cut a x : ℕ) : ∀ p, zl cut a x p < 2 ^ 30 := fun p => by
  unfold zl; split; exact Nat.mod_lt _ (Nat.two_pow_pos _); exact Nat.two_pow_pos _

def streamZ (nb cut a x : ℕ) := ((x >>> (30 * cut)) <<< (30 * a)) % (1 <<< (30 * (2 * (2 * (2 * nb)))))

theorem streamZ_eq (nb cut a x : ℕ) :
    streamZ nb cut a x = packed 30 (2 * (2 * (2 * nb))) (zl cut a x) := by
  rw [streamZ, low_lanes 30 _ _ (by decide)]
  exact pack_congr _ _ fun p _ => by rw [lane_shl _ _ _ _ (by decide), zl]; split <;> simp [lane_shr]

def part (nb W cut a x : ℕ) : ℕ × ℕ :=
  let p := fold nb (streamZ nb cut a x)
  (W * p.1 + p.2, p.1)

theorem part_eq (nb W cut a x : ℕ) :
    part nb W cut a x = (packed 240 nb (fun b => W * cnt8 (zl cut a x) b + delta8 (zl cut a x) b),
      packed 240 nb (cnt8 (zl cut a x))) := by
  simp only [part]
  rw [streamZ_eq, fold_eq _ _ (fun p _ => zl_lt cut a x p), scale_pack, pack_add]

def one (w h m x : ℕ) := slice (2 * w) m 0 h x + slice (2 * w) m w h x * (1 <<< h)

theorem one_eq {w h m : ℕ} (_wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2 * m) f) :
    one w h m (packed w (2 * m) f) = packed (2 * w) m (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ h) := by
  let paired := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
  have lo (i : ℕ) (hi : i < m) := fit (2 * i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2 * i + 1) (by omega)
  have cap : Fits (2 * w) m paired := fun i hi => pair_bound hw (lo i hi) (up i hi)
  rw [one, pairs w m f, Nat.one_shiftLeft]
  rw [slice_eq (by omega) 0 h paired cap (by omega), slice_eq (by omega) w h paired cap (by omega), pack_scale, pack_add]
  apply sum_congr rfl; intro i hi
  obtain ⟨a, b⟩ := read_pair hw (lo i (mem_range.mp hi)) (up i (mem_range.mp hi))
  simp only [paired, a, b]

def compact : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, h, x => compact d (2 * w) (2 * h) (one w h (2 ^ d) x)

theorem compact_eq (d w h : ℕ) (wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2 ^ d) f) :
    compact d w h (packed w (2 ^ d) f) = packed h (2 ^ d) f := by
  induction d generalizing w h f with
  | zero => simp [compact, packed, word]
  | succ d ih =>
    rw [pow_succ'] at fit ⊢
    rw [compact, one_eq wp hw f fit, pairs h (2 ^ d) f]
    apply ih (2 * w) (2 * h) (by omega) (by omega)
    intro i hi
    exact pair_bound (le_rfl (a := h)) (fit (2 * i) (by omega)) (fit (2 * i + 1) (by omega))

def spread : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, h, x =>
    let m := 1 <<< d
    let r := spread d (2 * w) (2 * h) x
    slice (2 * h) m 0 w r + ((slice (2 * h) m w w r) <<< h)

theorem widen (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2 ^ d) f) :
    spread d w h (packed w (2 ^ d) f) = packed h (2 ^ d) f := by
  induction d generalizing w h f with
  | zero => simp [spread, packed, word]
  | succ d ih =>
    let n := 2 ^ d
    let pair := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
    have sz : 2 ^ (d + 1) = 2 * n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2 * i) < 2 ^ w := fit _ (sz ▸ (by omega : 2 * i < 2 * n))
    have up (i : ℕ) (hi : i < n) : f (2 * i + 1) < 2 ^ w := fit _ (sz ▸ (by omega : 2 * i + 1 < 2 * n))
    have pairsFit : Fits (2 * w) n pair := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
    have inH : Fits (2 * h) n pair := fun i hi =>
      (pairsFit i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have lowest (i : ℕ) (hi : i < n) : (pair i >>> 0) % 2 ^ w = f (2 * i) := (read_pair le_rfl (lo i hi) (up i hi)).1
    have highest (i : ℕ) (hi : i < n) : (pair i >>> w) % 2 ^ w = f (2 * i + 1) := (read_pair le_rfl (lo i hi) (up i hi)).2
    rw [sz, pairs w n f, spread, Nat.one_shiftLeft]
    rw [ih (2 * w) (2 * h) (by omega) (by omega) pair pairsFit]
    rw [slice_eq (by omega) _ _ pair inH (by omega), slice_eq (by omega) _ _ pair inH (by omega)]
    rw [Nat.shiftLeft_eq, pack_scale, pack_add, pairs h n f]
    apply sum_congr rfl; intro i hi; dsimp only
    rw [lowest i (mem_range.mp hi), highest i (mem_range.mp hi)]

theorem fits_pad {w n l : ℕ} {f : ℕ → ℕ} (fit : Fits w n f) : Fits w l (fun i => if i < n then f i else 0) := by
  intro i _; dsimp only; split; exact fit i (by assumption); exact Nat.two_pow_pos _

theorem compact_n {d w h n : ℕ} (wp : 0 < w) (hw : h ≤ w) (hn : n ≤ 2 ^ d) (f : ℕ → ℕ) (fit : Fits h n f) :
    compact d w h (packed w n f) = packed h n f := by
  rw [← padded w n (2 ^ d) f hn, compact_eq d w h wp hw _ (fits_pad fit), padded h n _ f hn]

theorem spread_n {d w h n : ℕ} (hp : 0 < h) (hw : w ≤ h) (hn : n ≤ 2 ^ d) (f : ℕ → ℕ) (fit : Fits w n f) :
    spread d w h (packed w n f) = packed h n f := by
  rw [← padded w n (2 ^ d) f hn, widen d w h hp hw _ (fits_pad fit), padded h n _ f hn]

def repeatSlots : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d + 1, w, v => repeatSlots d (2 * w) (v + (v <<< w))

theorem repeat_ok (d w v : ℕ) : repeatSlots d w v = packed w (2 ^ d) (fun _ => v) := by
  induction d generalizing w v with
  | zero => simp [repeatSlots, packed, word]
  | succ d ih =>
    rw [repeatSlots, ih, pow_succ', pairs]; simp only [Nat.shiftLeft_eq]

def blockMask (d w k : ℕ) := repeatSlots d w ((1 <<< k) - 1)

theorem blockMask_ok {w : ℕ} (wp : 0 < w) (d k : ℕ) : blockMask d w k = mask w (2 ^ d) k := by
  rw [blockMask, repeat_ok, mask_eq _ _ _ wp, Nat.one_shiftLeft]

def expand : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, h, x =>
    let r := expand d (2 * w) (2 * h) x
    let m := blockMask d (2 * h) w
    (r &&& m) + (((r >>> w) &&& m) <<< h)

theorem expand_agrees (d w h x : ℕ) (hp : 0 < h) : expand d w h x = spread d w h x := by
  induction d generalizing w h x with
  | zero => rfl
  | succ d ih =>
    rw [expand, spread, ih _ _ _ (by omega), blockMask_ok (by omega : 0 < 2 * h)]
    simp only [slice, Nat.shiftRight_zero, Nat.one_shiftLeft]

theorem expand_n {d w h n : ℕ} (hp : 0 < h) (hw : w ≤ h) (hn : n ≤ 2 ^ d) (f : ℕ → ℕ) (fit : Fits w n f) :
    expand d w h (packed w n f) = packed h n f := by
  rw [expand_agrees _ _ _ _ hp, spread_n hp hw hn f fit]

def Fx (base x b : ℕ) := if base ≤ b then lane 30 (b - base) x else 0

def lowOf (L base cut e x : ℕ) : ℕ :=
  let l := lowSums L cut x
  (base + e) * l.1 + l.2

theorem stream_sum (Q base s e x β : ℕ) (hs : s ≤ 8 * β) (hsQ : s ≤ Q) :
    (∑ t ∈ range (Q - base), (base + e + t) * lane 30 t x) +
      ∑ p ∈ range (8 * β), (Q - s + e + p) * zl (Q - base) (base - Q + s) x p =
    ∑ b ∈ range (Q + 8 * β - s), (b + e) * Fx base x b := by
  rw [show Q + 8 * β - s = Q + (8 * β - s) by omega, Finset.sum_range_add]
  congr 1
  · by_cases hb : base ≤ Q
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hb
      rw [hc, Finset.sum_range_add, show base + c - base = c by omega]
      have z : ∑ b ∈ range base, (b + e) * Fx base x b = 0 :=
        Finset.sum_eq_zero fun b hb' => by simp [Fx, show ¬ base ≤ b by simp at hb'; omega]
      rw [z, Nat.zero_add]
      exact sum_congr rfl fun t _ => by simp only [Fx, show base ≤ base + t by omega, ite_true,
        show base + t - base = t by omega]; ring
    · rw [show Q - base = 0 by omega]
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (Finset.sum_eq_zero fun b hb' => by simp [Fx, show ¬ base ≤ b by simp at hb'; omega]).symm
  · rw [show 8 * β = s + (8 * β - s) by omega, Finset.sum_range_add]
    have z : ∑ p ∈ range s, (Q - s + e + p) * zl (Q - base) (base - Q + s) x p = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [zl, show ¬ base - Q + s ≤ p by simp at hp; omega]
    rw [z, Nat.zero_add, show s + (8 * β - s) - s = 8 * β - s by omega]
    refine sum_congr rfl fun j _ => ?_
    simp only [zl, Fx]
    by_cases hj : base ≤ Q + j
    · rw [if_pos (by omega), if_pos hj, show s + j - (base - Q + s) + (Q - base) = Q + j - base by omega]
      congr 1; omega
    · rw [if_neg (by omega), if_neg hj]; simp

theorem part_bounds (N W : ℕ) (g : ℕ → ℕ) (hg : ∀ p, g p < 2 ^ 30) (hW : W ≤ 2 ^ 60) (hN : N ≤ 2 ^ 60) :
    Fits 240 (N + 1) (fun b => W * cnt8 g b + delta8 g b) ∧ Fits 240 (N + 1) (cnt8 g) ∧
    total (fun b => (W * cnt8 g b + delta8 g b) + 8 * (b * cnt8 g b)) (N + 1) < 2 ^ 240 - 1 := by
  have c33 (b : ℕ) := cnt8_lt hg b
  have c35 (b : ℕ) := delta8_lt hg b
  have m1 (b : ℕ) : W * cnt8 g b ≤ 2 ^ 60 * 2 ^ 33 := Nat.mul_le_mul hW (c33 b).le
  have t (b : ℕ) (hb : b < N + 1) : (W * cnt8 g b + delta8 g b) + 8 * (b * cnt8 g b) ≤ 2 ^ 60 * 2 ^ 33 + 2 ^ 35 + 8 * (2 ^ 60 * 2 ^ 33) := by
    have m2 : b * cnt8 g b ≤ 2 ^ 60 * 2 ^ 33 := Nat.mul_le_mul (by omega) (c33 b).le
    have := c35 b; have := m1 b; omega
  refine ⟨fun b _ => ?_, fun b _ => (c33 b).trans (by norm_num), ?_⟩
  · have := m1 b; have := c35 b
    calc W * cnt8 g b + delta8 g b < 2 ^ 60 * 2 ^ 33 + 2 ^ 35 := by omega
      _ < 2 ^ 240 := by norm_num
  · have tc := total_cap t
    have nb : (N + 1) * (2 ^ 60 * 2 ^ 33 + 2 ^ 35 + 8 * (2 ^ 60 * 2 ^ 33)) ≤
        (2 ^ 60 + 1) * (2 ^ 60 * 2 ^ 33 + 2 ^ 35 + 8 * (2 ^ 60 * 2 ^ 33)) := Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ _ := tc
      _ ≤ _ := nb
      _ < 2 ^ 240 - 1 := by norm_num

def yv (Q base s e x b : ℕ) :=
  (Q - s + e) * cnt8 (zl (Q - base) (base - Q + s) x) b + delta8 (zl (Q - base) (base - Q + s) x) b
def cv (Q base s x b : ℕ) := cnt8 (zl (Q - base) (base - Q + s) x) b

theorem yv_lt (Q base s e x b : ℕ) (hQ : Q + e ≤ 2 ^ 60) : yv Q base s e x b < 2 ^ 94 := by
  have c := cnt8_lt (zl_lt (Q - base) (base - Q + s) x) b
  have d := delta8_lt (zl_lt (Q - base) (base - Q + s) x) b
  have m : (Q - s + e) * cnt8 (zl (Q - base) (base - Q + s) x) b ≤ 2 ^ 60 * 2 ^ 33 := Nat.mul_le_mul (by omega) c.le
  unfold yv
  calc _ < 2 ^ 60 * 2 ^ 33 + 2 ^ 35 := by omega
    _ ≤ 2 ^ 94 := by norm_num

theorem cv_lt (Q base s x b : ℕ) : cv Q base s x b < 2 ^ 33 := cnt8_lt (zl_lt _ _ x) b

theorem pipe_value (L Q base s e x i : ℕ) (hL : Q - base ≤ 3 * L) (hL2 : L ≤ 2 ^ 25) (hs : s ≤ 16)
    (hsQ : s ≤ Q) :
    lowOf L base (Q - base) e x + total (fun b => yv Q base s e x b + 8 * (b * cv Q base s x b)) (i + 2) =
      ∑ b ∈ range (Q + 8 * (i + 2) - s), (b + e) * Fx base x b := by
  rw [← stream_sum Q base s e x (i + 2) (by omega) hsQ, lowOf, lowSums_eq L _ x hL hL2]
  dsimp only
  rw [block_moment]
  have hlow : ∑ t ∈ range (Q - base), (base + e + t) * lane 30 t x =
      (base + e) * ∑ t ∈ range (Q - base), lane 30 t x + ∑ t ∈ range (Q - base), t * lane 30 t x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [hlow]; rfl

def cnt16 (g : ℕ → ℕ) (b : ℕ) : ℕ := cnt8 g (2 * b) + cnt8 g (2 * b + 1)
def delta16 (g : ℕ → ℕ) (b : ℕ) : ℕ := delta8 g (2 * b) + delta8 g (2 * b + 1) + 8 * cnt8 g (2 * b + 1)

def fold16 (d nb z : ℕ) : ℕ × ℕ :=
  let f8 := fold (2 * nb) z
  let c_lo := evens 240 nb f8.1
  let c_hi := odds 240 nb f8.1
  let d_lo := evens 240 nb f8.2
  let d_hi := odds 240 nb f8.2
  (compact d 480 240 (c_lo + c_hi), compact d 480 240 (d_lo + d_hi + 8 * c_hi))

theorem fold16_eq (d nb : ℕ) (hd : nb ≤ 2 ^ d) (g : ℕ → ℕ) (fit : Fits 30 (2 * (2 * (2 * (2 * nb)))) g) :
    fold16 d nb (packed 30 (2 * (2 * (2 * (2 * nb)))) g) =
      (packed 240 nb (cnt16 g), packed 240 nb (delta16 g)) := by
  have fit' : Fits 30 (2 * (2 * (2 * (2 * nb)))) g := fit
  have hf := fold_eq (2 * nb) g fit'
  have hc8' : Fits 240 (2 * nb) (cnt8 g) := fun b hb => by
    have h0 := fit (8 * b) (by omega); have h1 := fit (8 * b + 1) (by omega)
    have h2 := fit (8 * b + 2) (by omega); have h3 := fit (8 * b + 3) (by omega)
    have h4 := fit (8 * b + 4) (by omega); have h5 := fit (8 * b + 5) (by omega)
    have h6 := fit (8 * b + 6) (by omega); have h7 := fit (8 * b + 7) (by omega)
    have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
    have c240 : (2 : ℕ) ^ 240 = 1766847064778384329583297500742918515827483896875618958121606201292619776 := by norm_num
    simp only [cnt8]; rw [c240]; rw [c30] at *; omega
  have hd8' : Fits 240 (2 * nb) (delta8 g) := fun b hb => by
    have h0 := fit (8 * b) (by omega); have h1 := fit (8 * b + 1) (by omega)
    have h2 := fit (8 * b + 2) (by omega); have h3 := fit (8 * b + 3) (by omega)
    have h4 := fit (8 * b + 4) (by omega); have h5 := fit (8 * b + 5) (by omega)
    have h6 := fit (8 * b + 6) (by omega); have h7 := fit (8 * b + 7) (by omega)
    have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
    have c240 : (2 : ℕ) ^ 240 = 1766847064778384329583297500742918515827483896875618958121606201292619776 := by norm_num
    simp only [delta8]; rw [c240]; rw [c30] at *; omega
  have hec := evens_eq (by decide : 0 < 240) (cnt8 g) hc8'
  have hoc := odds_eq (by decide : 0 < 240) (cnt8 g) hc8'
  have hed := evens_eq (by decide : 0 < 240) (delta8 g) hd8'
  have hod := odds_eq (by decide : 0 < 240) (delta8 g) hd8'
  have hfc : Fits 240 nb (cnt16 g) := fun b hb => by
    have c240 : (2 : ℕ) ^ 240 = 1766847064778384329583297500742918515827483896875618958121606201292619776 := by norm_num
    have lt0 : cnt8 g (2 * b) < 2 ^ 34 := by
      have h0 := fit (8 * (2 * b)) (by omega); have h1 := fit (8 * (2 * b) + 1) (by omega)
      have h2 := fit (8 * (2 * b) + 2) (by omega); have h3 := fit (8 * (2 * b) + 3) (by omega)
      have h4 := fit (8 * (2 * b) + 4) (by omega); have h5 := fit (8 * (2 * b) + 5) (by omega)
      have h6 := fit (8 * (2 * b) + 6) (by omega); have h7 := fit (8 * (2 * b) + 7) (by omega)
      have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      simp only [cnt8]; rw [c30] at *; omega
    have lt1 : cnt8 g (2 * b + 1) < 2 ^ 34 := by
      have h0 := fit (8 * (2 * b + 1)) (by omega); have h1 := fit (8 * (2 * b + 1) + 1) (by omega)
      have h2 := fit (8 * (2 * b + 1) + 2) (by omega); have h3 := fit (8 * (2 * b + 1) + 3) (by omega)
      have h4 := fit (8 * (2 * b + 1) + 4) (by omega); have h5 := fit (8 * (2 * b + 1) + 5) (by omega)
      have h6 := fit (8 * (2 * b + 1) + 6) (by omega); have h7 := fit (8 * (2 * b + 1) + 7) (by omega)
      have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      simp only [cnt8]; rw [c30] at *; omega
    simp only [cnt16]; rw [c240]; omega
  have hfd : Fits 240 nb (delta16 g) := fun b hb => by
    have lt0 : delta8 g (2 * b) < 2 ^ 36 := by
      have h0 := fit (8 * (2 * b)) (by omega); have h1 := fit (8 * (2 * b) + 1) (by omega)
      have h2 := fit (8 * (2 * b) + 2) (by omega); have h3 := fit (8 * (2 * b) + 3) (by omega)
      have h4 := fit (8 * (2 * b) + 4) (by omega); have h5 := fit (8 * (2 * b) + 5) (by omega)
      have h6 := fit (8 * (2 * b) + 6) (by omega); have h7 := fit (8 * (2 * b) + 7) (by omega)
      have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      simp only [delta8]; rw [c30] at *; omega
    have lt1 : delta8 g (2 * b + 1) < 2 ^ 36 := by
      have h0 := fit (8 * (2 * b + 1)) (by omega); have h1 := fit (8 * (2 * b + 1) + 1) (by omega)
      have h2 := fit (8 * (2 * b + 1) + 2) (by omega); have h3 := fit (8 * (2 * b + 1) + 3) (by omega)
      have h4 := fit (8 * (2 * b + 1) + 4) (by omega); have h5 := fit (8 * (2 * b + 1) + 5) (by omega)
      have h6 := fit (8 * (2 * b + 1) + 6) (by omega); have h7 := fit (8 * (2 * b + 1) + 7) (by omega)
      have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      simp only [delta8]; rw [c30] at *; omega
    have ltc : cnt8 g (2 * b + 1) < 2 ^ 34 := by
      have h0 := fit (8 * (2 * b + 1)) (by omega); have h1 := fit (8 * (2 * b + 1) + 1) (by omega)
      have h2 := fit (8 * (2 * b + 1) + 2) (by omega); have h3 := fit (8 * (2 * b + 1) + 3) (by omega)
      have h4 := fit (8 * (2 * b + 1) + 4) (by omega); have h5 := fit (8 * (2 * b + 1) + 5) (by omega)
      have h6 := fit (8 * (2 * b + 1) + 6) (by omega); have h7 := fit (8 * (2 * b + 1) + 7) (by omega)
      have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      simp only [cnt8]; rw [c30] at *; omega
    have c240 : (2 : ℕ) ^ 240 = 1766847064778384329583297500742918515827483896875618958121606201292619776 := by norm_num
    simp only [delta16]; rw [c240]; omega
  simp only [fold16, hf, hec, hoc, hed, hod, scale_pack, pack_add]
  refine Prod.ext ?_ ?_
  · rw [show (fun i => cnt8 g (2 * i) + cnt8 g (2 * i + 1)) = cnt16 g from rfl]
    exact compact_n (by decide) (by decide) hd _ hfc
  · rw [show (fun i => delta8 g (2 * i) + delta8 g (2 * i + 1) + 8 * cnt8 g (2 * i + 1)) = delta16 g from rfl]
    exact compact_n (by decide) (by decide) hd _ hfd

end Ap2PowMomentLaw

namespace Ap2PowCheckLaw
open Finset Ap2PowWords Ap2PowMomentLaw

def allLeW (w n a b : ℕ) : Bool :=
  let o := ones w n
  slice w n (w - 1) 1 (o * 2 ^ (w - 1) + b - a) == o

theorem of_allLeW {w n : ℕ} (hw : 0 < w) {f g : ℕ → ℕ}
    (fsmall : ∀ i < n, f i < 2 ^ (w - 1)) (gsmall : ∀ i < n, g i < 2 ^ (w - 1))
    (h : allLeW w n (packed w n f) (packed w n g) = true)
    {i : ℕ} (hi : i < n) : f i ≤ g i := by
  let values := fun j => 2 ^ (w - 1) + g j - f j
  have large (j : ℕ) (hj : j < n) : f j ≤ 2 ^ (w - 1) + g j :=
    (fsmall j hj).le.trans (Nat.le_add_right ..)
  have fit : Fits w n values := by
    intro j hj
    have v := gsmall j hj
    have two : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
      rw [← Nat.two_mul, ← pow_succ', show w - 1 + 1 = w by omega]
    dsimp only [values]; omega
  change (slice w n (w - 1) 1 (ones w n * 2 ^ (w - 1) + packed w n g - packed w n f) == ones w n) = true at h
  have z := beq_iff_eq.mp h
  rw [constant_eq w n _ hw, pack_add, pack_sub w n _ _ large] at z
  change slice w n (w - 1) 1 (packed w n values) = ones w n at z
  rw [slice_eq hw (w - 1) 1 values fit (by omega), ones_eq w n hw] at z
  have e := congrArg (lane w i) z
  have onefit : Fits w n (fun _ => 1) := fun _ _ => Nat.one_lt_two_pow hw.ne'
  rw [lane_word w n _ (fun j _ => (Nat.mod_lt _ (by decide : 0 < 2 ^ 1)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))) hi,
    lane_word w n _ onefit hi] at e
  by_contra! bad
  have short : values i < 2 ^ (w - 1) := by dsimp only [values]; have := fsmall i hi; omega
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt short, Nat.zero_mod, Nat.zero_ne_one] at e

def allLe (n a b : ℕ) : Bool := allLeW 240 n a b

theorem of_allLe {n : ℕ} {f g : ℕ → ℕ}
    (fsmall : ∀ i < n, f i < 2 ^ 239) (gsmall : ∀ i < n, g i < 2 ^ 239)
    (h : allLe n (packed 240 n f) (packed 240 n g) = true)
    {i : ℕ} (hi : i < n) : f i ≤ g i :=
  of_allLeW (by decide) fsmall gsmall h hi

def pipe (N Q base s e x : ℕ) : ℕ × ℕ := part (N + 1) (Q - s + e) (Q - base) (base - Q + s) x

theorem pipe_eq (N Q base s e x : ℕ) :
    pipe N Q base s e x = (packed 240 (N + 1) (yv Q base s e x), packed 240 (N + 1) (cv Q base s x)) :=
  part_eq ..

def comb4 (N D low a1 a2 a3 a4 : ℕ) (p1 p2 p3 p4 : ℕ × ℕ) : ℕ :=
  combine N D low (a1 * p1.1 + a2 * p2.1 + a3 * p3.1 + a4 * p4.1) (a1 * p1.2 + a2 * p2.2 + a3 * p3.2 + a4 * p4.2)

def hm (y c : ℕ → ℕ) (i : ℕ) := total (fun b => y b + 8 * (b * c b)) (i + 2)

theorem comb4_eq (N D low a1 a2 a3 a4 : ℕ) (y1 y2 y3 y4 c1 c2 c3 c4 : ℕ → ℕ) (hD : N + 1 ≤ 2 ^ D)
    (hN : N ≤ 2 ^ 60) (ha : a1 ≤ 1024 ∧ a2 ≤ 1024 ∧ a3 ≤ 1024 ∧ a4 ≤ 1024)
    (hy : ∀ b, y1 b < 2 ^ 94 ∧ y2 b < 2 ^ 94 ∧ y3 b < 2 ^ 94 ∧ y4 b < 2 ^ 94)
    (hc : ∀ b, c1 b < 2 ^ 33 ∧ c2 b < 2 ^ 33 ∧ c3 b < 2 ^ 33 ∧ c4 b < 2 ^ 33) :
    comb4 N D low a1 a2 a3 a4 (packed 240 (N + 1) y1, packed 240 (N + 1) c1)
      (packed 240 (N + 1) y2, packed 240 (N + 1) c2)
      (packed 240 (N + 1) y3, packed 240 (N + 1) c3)
      (packed 240 (N + 1) y4, packed 240 (N + 1) c4) =
    packed 240 N (fun i => low + (a1 * hm y1 c1 i + a2 * hm y2 c2 i + a3 * hm y3 c3 i + a4 * hm y4 c4 i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  let Y := fun b => a1 * y1 b + a2 * y2 b + a3 * y3 b + a4 * y4 b
  let C := fun b => a1 * c1 b + a2 * c2 b + a3 * c3 b + a4 * c4 b
  have bY (b : ℕ) : Y b ≤ 4 * (1024 * 2 ^ 94) := by
    obtain ⟨q1, q2, q3, q4⟩ := hy b
    have := Nat.mul_le_mul h1 q1.le; have := Nat.mul_le_mul h2 q2.le
    have := Nat.mul_le_mul h3 q3.le; have := Nat.mul_le_mul h4 q4.le
    dsimp only [Y]; omega
  have bC (b : ℕ) : C b ≤ 4 * (1024 * 2 ^ 33) := by
    obtain ⟨q1, q2, q3, q4⟩ := hc b
    have := Nat.mul_le_mul h1 q1.le; have := Nat.mul_le_mul h2 q2.le
    have := Nat.mul_le_mul h3 q3.le; have := Nat.mul_le_mul h4 q4.le
    dsimp only [C]; omega
  have fy : Fits 240 (N + 1) Y := fun b _ => (bY b).trans_lt (by norm_num)
  have fc : Fits 240 (N + 1) C := fun b _ => (bC b).trans_lt (by norm_num)
  have sm : total (fun b => Y b + 8 * (b * C b)) (N + 1) < 2 ^ 240 - 1 := by
    have t : ∀ b < N + 1, Y b + 8 * (b * C b) ≤ 4 * (1024 * 2 ^ 94) + 8 * (2 ^ 60 * (4 * (1024 * 2 ^ 33))) := fun b hb => by
      have := Nat.mul_le_mul (show b ≤ 2 ^ 60 by omega) (bC b); have := bY b; omega
    have tc := total_cap t
    have : (N + 1) * (4 * (1024 * 2 ^ 94) + 8 * (2 ^ 60 * (4 * (1024 * 2 ^ 33)))) ≤
        (2 ^ 60 + 1) * (4 * (1024 * 2 ^ 94) + 8 * (2 ^ 60 * (4 * (1024 * 2 ^ 33)))) := Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ _ := tc
      _ ≤ _ := this
      _ < 2 ^ 240 - 1 := by norm_num
  have eY : a1 * packed 240 (N + 1) y1 + a2 * packed 240 (N + 1) y2 + a3 * packed 240 (N + 1) y3 +
      a4 * packed 240 (N + 1) y4 = packed 240 (N + 1) Y := by simp only [scale_pack, pack_add]; rfl
  have eC : a1 * packed 240 (N + 1) c1 + a2 * packed 240 (N + 1) c2 + a3 * packed 240 (N + 1) c3 +
      a4 * packed 240 (N + 1) c4 = packed 240 (N + 1) C := by simp only [scale_pack, pack_add]; rfl
  simp only [comb4]
  rw [eY, eC, combine_eq N D low Y C hD fy fc sm]
  refine pack_congr _ _ fun i _ => ?_
  congr 1
  simp only [hm, total, Y, C, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun b _ => by ring

end Ap2PowCheckLaw

namespace Ap2PowEdges
open Finset

abbrev Rmax : ℕ := 4194304
abbrev scale : ℕ := 5192296858534827628530496329220096
abbrev unitLo : ℕ := 5192298096475014487875089029485909
def one : ℕ × ℕ := (scale, scale)
def unit : ℕ × ℕ := (unitLo, unitLo + 1)
def mul (p r : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * r.1 / scale, (p.2 * r.2 + scale - 1) / scale)

def Covers (j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1 : ℝ) ≤ scale * Real.exp ((j : ℝ) / 4194304) ∧ scale * Real.exp ((j : ℝ) / 4194304) ≤ p.2

theorem one_covers : Covers 0 one := by norm_num [Covers, one]

theorem unit_covers : Covers 1 unit := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 4194304 by norm_num) 8
  have hi := Real.exp_bound' (n := 8) (show (0 : ℝ) ≤ 1 / 4194304 by norm_num)
    (show (1 : ℝ) / 4194304 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  norm_num only [Covers, unit, unitLo, scale, Nat.cast_one, Nat.cast_ofNat, Nat.cast_add, Prod.fst, Prod.snd]
  constructor <;> linarith only [lo, hi]

theorem mul_covers {a b : ℕ} {p r : ℕ × ℕ} (hp : Covers a p) (hr : Covers b r) :
    Covers (a + b) (mul p r) := by
  have hs : (0 : ℝ) < scale := by norm_num
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul p r).1 : ℝ) * scale ≤ (p.1 : ℝ) * r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1 * r.1) scale
  have u : (p.2 : ℝ) * r.2 ≤ ((mul p r).2 : ℝ) * scale := by
    have h : p.2 * r.2 ≤ ((p.2 * r.2 + scale - 1) / scale) * scale := by dsimp only [scale]; omega
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add, add_div, Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)

def atIndex (j : ℕ) : ℕ × ℕ :=
  if j = 0 then one else
    let t := atIndex (j / 2)
    let s := mul t t
    if j % 2 = 0 then s else mul s unit
termination_by j
decreasing_by omega

theorem atIndex_covers (j : ℕ) : Covers j (atIndex j) := by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst j; exact one_covers
    · have h := prev (j / 2) (by omega)
      have h2 := mul_covers h h
      rwa [show j / 2 + j / 2 = j by omega] at h2
    · have h := prev (j / 2) (by omega)
      have h2 := mul_covers (mul_covers h h) unit_covers
      rwa [show j / 2 + j / 2 + 1 = j by omega] at h2

def up (v : ℕ) := (v + scale - 1) / scale
def exactEdge (p : ℕ × ℕ) : Bool := up p.1 == up p.2

theorem up_le (v n : ℕ) : up v ≤ n ↔ v ≤ n * scale := by
  dsimp only [up, scale]; omega

theorem boundary {j : ℕ} {p : ℕ × ℕ} (h : Covers j p) (eq : exactEdge p = true) (n : ℕ) :
    up p.1 ≤ n ↔ Real.exp ((j : ℝ) / 4194304) ≤ n := by
  have hs : (0 : ℝ) < scale := by norm_num
  have e : up p.1 = up p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n * scale := (up_le _ _).mp (e ▸ le)
    have hu : (p.2 : ℝ) ≤ (n : ℝ) * scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale : ℝ) (n : ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale : ℝ) (n : ℝ)] using hl : (p.1 : ℝ) ≤ (n : ℝ) * scale)

noncomputable def logBin (R n : ℕ) : ℕ := ⌊(R : ℝ) * Real.log (n : ℝ)⌋₊
noncomputable def logBinMax (n : ℕ) : ℕ := logBin 4194304 n

theorem bin_le_log (R : ℕ) (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    (logBin R n : ℝ) / R ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) < ((logBin R n : ℝ) + 1) / R := by
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have nonneg : 0 ≤ (R : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg hRp.le (Real.log_nonneg (by exact_mod_cast hn))
  have h := Nat.floor_le nonneg
  have hi := Nat.lt_floor_add_one ((R : ℝ) * Real.log (n : ℝ))
  unfold logBin
  constructor
  · exact (div_le_iff₀ hRp).mpr (by linarith only [h])
  · exact (lt_div_iff₀ hRp).mpr (by linarith only [hi])

theorem index_le {j n : ℕ} {p : ℕ × ℕ} (hp : Covers j p) (ep : exactEdge p = true) (hn : 0 < n) :
    j ≤ logBinMax n ↔ up p.1 ≤ n := by
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have nonneg : 0 ≤ (4194304 : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  rw [boundary hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ (by norm_num : (0 : ℝ) < 4194304), mul_comm (Real.log _)]
  exact Nat.le_floor_iff nonneg

theorem logBin_div {d n : ℕ} (hd0 : 0 < d) (hd : d ∣ 4194304) :
    logBin (4194304 / d) n = logBinMax n / d := by
  unfold logBin logBinMax
  have hmul : (4194304 / d) * d = 4194304 := Nat.div_mul_cancel hd
  have hR : ((4194304 / d : ℕ) : ℝ) * Real.log (n : ℝ) = ((4194304 : ℝ) * Real.log (n : ℝ)) / (d : ℕ) := by
    have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hmulR : ((4194304 / d : ℕ) : ℝ) * (d : ℝ) = 4194304 := by exact_mod_cast hmul
    rw [eq_div_iff hdr, mul_right_comm, hmulR]
  rw [hR, Nat.floor_div_natCast]
  rfl

end Ap2PowEdges

namespace Ap2PowBoxes
open Ap2PowEdges

structure Box where
  lo : ℤ
  hi : ℤ

def Contains (b : Box) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)
def point (z : ℤ) : Box := ⟨z, z⟩
def add (b c : Box) : Box := ⟨b.lo + c.lo, b.hi + c.hi⟩
def neg (b : Box) : Box := ⟨-b.hi, -b.lo⟩
def sub (b c : Box) := add b (neg c)
def times (z : ℤ) (b : Box) : Box := if 0 ≤ z then ⟨z * b.lo, z * b.hi⟩ else ⟨z * b.hi, z * b.lo⟩
def posProd (b c : Box) : Box := ⟨(times c.lo b).lo, (times c.hi b).hi⟩
def reciprocal (z : ℤ) (d : ℕ) : Box := ⟨z / (d : ℤ), -((-z) / (d : ℤ))⟩
noncomputable def logarithm (n : ℕ) : Box := ⟨logBinMax n, (logBinMax n : ℤ) + 1⟩

theorem point_ok (z : ℤ) : Contains (point z) (z : ℝ) := ⟨le_rfl, le_rfl⟩

theorem add_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (add b c) (x + y) := by
  simpa only [Contains, add, Int.cast_add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)

theorem neg_ok {b : Box} {x : ℝ} (h : Contains b x) : Contains (neg b) (-x) := by
  simpa only [neg, Contains, Int.cast_neg] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem sub_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (sub b c) (x - y) := by simpa only [sub, sub_eq_add_neg] using add_ok h (neg_ok k)

theorem times_ok (z : ℤ) {b : Box} {x : ℝ} (h : Contains b x) : Contains (times z b) ((z : ℝ) * x) := by
  by_cases pos : 0 ≤ z
  · have hz : 0 ≤ (z : ℝ) := by exact_mod_cast pos
    simpa only [times, ite_eq_left pos, Contains, Int.cast_mul] using
      And.intro (mul_le_mul_of_nonneg_left h.1 hz) (mul_le_mul_of_nonneg_left h.2 hz)
  · have hz : (z : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge pos)
    simpa only [times, ite_eq_right pos, Contains, Int.cast_mul] using
      And.intro (mul_le_mul_of_nonpos_left h.2 hz) (mul_le_mul_of_nonpos_left h.1 hz)

theorem mul_ok {b c : Box} {x y : ℝ} (hx : 0 ≤ x) (h : Contains b x) (k : Contains c y) :
    Contains (posProd b c) (x * y) := by
  have low := (times_ok c.lo h).1.trans (mul_le_mul_of_nonneg_right k.1 hx)
  have high := (mul_le_mul_of_nonneg_right k.2 hx).trans (times_ok c.hi h).2
  exact ⟨by simpa only [posProd, mul_comm y x] using low, by simpa only [posProd, mul_comm y x] using high⟩

private theorem div_lower (z : ℤ) {d : ℕ} (hd : 0 < d) : ((z / (d : ℤ) : ℤ) : ℝ) ≤ (z : ℝ) / d := by
  have dr : (0 : ℝ) < d := by exact_mod_cast hd
  have dn : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply (le_div_iff₀ dr).mpr
  exact_mod_cast (Int.ediv_mul_le z dn)

theorem reciprocal_ok (z : ℤ) {d : ℕ} (hd : 0 < d) : Contains (reciprocal z d) ((z : ℝ) / d) := by
  refine ⟨div_lower z hd, ?_⟩
  have h := neg_le_neg (div_lower (-z) hd)
  simpa only [reciprocal, Int.cast_neg, neg_div, neg_neg] using h

theorem log_ok {n : ℕ} (hn : 0 < n) : Contains (logarithm n) (4194304 * Real.log (n : ℝ)) := by
  have h := bin_le_log 4194304 (by decide) hn
  simp only [Contains, logarithm, Int.cast_natCast, Int.cast_add, Int.cast_one]
  have h1 : (logBinMax n : ℝ) ≤ 4194304 * Real.log (n : ℝ) := by
    have := h.1; dsimp [logBinMax] at *; linarith only [this]
  have h2 : 4194304 * Real.log (n : ℝ) ≤ (logBinMax n : ℝ) + 1 := by
    have := h.2; dsimp [logBinMax] at *; linarith only [this]
  exact ⟨h1, h2⟩

def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum, Contains, Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1), Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end Ap2PowBoxes

namespace Ap2PowLogSplit
open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

abbrev AF := ArithmeticFunction ℝ

def D (f : AF) : AF := ⟨fun n => f n * Real.log n, by simp⟩

theorem deriv_one : D (1 : AF) = 0 := by
  ext n; by_cases h : n = 1 <;> simp [D, ArithmeticFunction.one_apply, h]

theorem deriv_sub (f g : AF) : D (f - g) = D f - D g := by
  ext n
  show (f n - g n) * Real.log n = f n * Real.log n - g n * Real.log n
  ring

theorem deriv_mul (f g : AF) : D (f * g) = D f * g + f * D g := by
  ext n
  show (f * g) n * Real.log n = (D f * g) n + (f * D g) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  simp only [D, ArithmeticFunction.coe_mk, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, b⟩ h
  have ⟨eq, hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  have ha : a ≠ 0 := left_ne_zero_of_mul (eq ▸ hn)
  have hb : b ≠ 0 := right_ne_zero_of_mul (eq ▸ hn)
  dsimp at eq ⊢
  rw [← eq, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

def above (f : AF) (cut : ℕ) : Prop := ∀ n < cut, f n = 0

theorem above_mul {f g : AF} {a b : ℕ} (hf : above f a) (hg : above g b) : above (f * g) (a * b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i, j⟩ h
  have eq := (Nat.mem_divisorsAntidiagonal.mp h).1
  dsimp at eq ⊢
  by_cases hi : i < a
  · rw [hf i hi, zero_mul]
  · have hj : j < b := by by_contra! hj; exact (not_le.mpr hn) (eq ▸ Nat.mul_le_mul (Nat.le_of_not_gt hi) hj)
    rw [hg j hj, mul_zero]

theorem above_one (f : AF) : above f 1 := by
  intro n hn
  have h0 : n = 0 := by omega
  rw [h0, f.map_zero]

theorem above_D {f : AF} {a : ℕ} (h : above f a) : above (D f) a := by
  intro n hn; simp [D, ArithmeticFunction.pmul_apply, h _ hn]

def shortFactors (f : AF) (B : ℕ) : AF := ⟨fun n => if n ≤ B then f n else 0, by simp⟩
def largeFactors (f : AF) (B : ℕ) : AF := f - shortFactors f B

private theorem above_large (f : AF) (B : ℕ) : above (largeFactors f B) (B + 1) := by
  intro n hn; have h : n ≤ B := by omega
  change f n - (if n ≤ B then f n else 0) = 0; simp [h]

theorem logarithm_split {F U V : AF} {B : ℕ}
    (hF : F * U = 1) (hS : shortFactors F B * V = 1) {n : ℕ} (hn : n < (B + 1) * (B + 1)) :
    (D F * U) n = (D (shortFactors F B) * V) n + D (U * largeFactors F B) n := by
  let S := shortFactors F B
  let T := largeFactors F B
  let Q := U * T
  have hs : S = F - T := by dsimp [S, T, largeFactors]; abel
  have diff := deriv_mul F U
  rw [hF, deriv_one] at diff
  have cancel : D U * F = -(D F * U) := by linear_combination -diff
  have dQ : D Q * F = D T - (D F * U) * T := by
    calc
      _ = (D U * F) * T + (F * U) * D T := by dsimp [Q]; rw [deriv_mul]; ring
      _ = _ := by rw [cancel, hF]; ring
  have fact : (D F * U - D Q) * S - D S = D Q * T := by
    rw [hs, deriv_sub]
    calc
      _ = (D F) * (F * U) - (D F * U) * T - D Q * F + D Q * T - D F + D T := by ring
      _ = _ := by rw [hF, dQ]; ring
  have identity : D F * U - D Q - D S * V = D Q * T * V := by
    calc
      _ = (D F * U - D Q) * (S * V) - D S * V := by change _ = _ * (shortFactors F B * V) - _; rw [hS]; ring
      _ = ((D F * U - D Q) * S - D S) * V := by ring
      _ = _ := by rw [fact]
  have hT : above T (B + 1) := above_large F B
  have hQ : above Q (B + 1) := by simpa using above_mul (above_one U) hT
  have hzero : above (D Q * T * V) ((B + 1) * (B + 1)) := by
    simpa using above_mul (above_mul (above_D hQ) hT) (above_one V)
  have e := congrArg (fun g : AF => g n) identity
  change (D F * U) n - D Q n - (D S * V) n = (D Q * T * V) n at e
  rw [hzero n hn] at e
  change (D F * U) n = (D S * V) n + D Q n
  linarith only [e]

def rough (W : ℕ) (f : AF) : AF := ⟨fun n => if n.Coprime W then f n else 0, by simp⟩

private theorem rough_mul (W : ℕ) (f g : AF) : rough W (f * g) = rough W f * rough W g := by
  ext n
  change (if n.Coprime W then (f * g) n else 0) = _
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime W
  · rw [if_pos hn]
    apply sum_congr rfl
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp (e.symm ▸ hn : (a * b).Coprime W)
    change f a * g b = (if a.Coprime W then f a else 0) * (if b.Coprime W then g b else 0)
    rw [if_pos ha, if_pos hb]
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    by_cases ha : a.Coprime W
    · have hb : ¬ b.Coprime W := fun hb => hn (e ▸ Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)
      simp [rough, hb]
    · simp [rough, ha]

private theorem rough_one (W : ℕ) : rough W 1 = 1 := by
  ext n; by_cases hn : n = 1 <;> simp [rough, ArithmeticFunction.one_apply, hn]

private theorem rough_zeta_derivative (W : ℕ) : D (rough W ζ) = rough W ArithmeticFunction.log := by
  ext n
  change (if n.Coprime W then ((ζ n : ℕ) : ℝ) else 0) * Real.log n = (if n.Coprime W then Real.log n else 0)
  rw [ArithmeticFunction.zeta_apply]
  by_cases h : n.Coprime W <;> by_cases hn : n = 0 <;> simp [h, hn]

theorem rough_vonMangoldt_split (W B : ℕ) (hB : 1 ≤ B) :
    ∃ V : AF, shortFactors (rough W ζ) B * V = 1 ∧
      ∀ n < (B + 1) * (B + 1), rough W ArithmeticFunction.vonMangoldt n =
        (D (shortFactors (rough W ζ) B) * V) n + D (rough W μ * largeFactors (rough W ζ) B) n := by
  have hF : rough W ζ * rough W μ = 1 := by
    rw [← rough_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius, rough_one]
  have at_one : shortFactors (rough W ζ) B 1 = 1 := by
    simp [shortFactors, rough, hB, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  have unit : IsUnit (shortFactors (rough W ζ) B) := by
    apply ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr
    rw [at_one]
    exact isUnit_one
  obtain ⟨u, hu⟩ := unit
  have inv : shortFactors (rough W ζ) B * (↑u⁻¹ : AF) = 1 := by rw [← hu, Units.mul_inv]
  refine ⟨_, inv, ?_⟩
  intro n hn
  have eq := logarithm_split hF inv hn
  rwa [rough_zeta_derivative, ← rough_mul, ArithmeticFunction.log_mul_moebius_eq_vonMangoldt] at eq

end Ap2PowLogSplit

namespace Ap2PowLogShort
open Ap2PowLogSplit Finset
open scoped ArithmeticFunction.zeta

def wheel : ℕ := 200560490130
def atoms (B : ℕ) : AF := shortFactors (rough wheel ζ) B - 1

theorem atoms_above (B : ℕ) (hB : 1 ≤ B) : above (atoms B) 37 := by
  have small : ∀ k : Fin 37, k.val.Coprime wheel → k.val = 1 := by decide +kernel
  intro n hn
  change (if n ≤ B then (if n.Coprime wheel then (ζ : AF) n else 0) else 0) - (1 : AF) n = 0
  by_cases hc : n.Coprime wheel
  · have eq : n = 1 := small ⟨n, hn⟩ hc
    simp [eq, hB, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B <;> simp [hc, hn1, h, ArithmeticFunction.one_apply]

private theorem above_pow {A : AF} (ha : above A 37) (k : ℕ) : above (A ^ k) (37 ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1 : AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih ha

private theorem power_rule (A : AF) (k : ℕ) : D (A ^ (k + 1)) = (k + 1 : ℕ) • (D A * A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k + 1), deriv_mul, ih, pow_succ A k]
    simp only [nsmul_eq_mul, Nat.cast_succ]
    ring

private theorem coefficient (A : AF) (n k : ℕ) :
    (D A * A ^ k) n = 1 / ((k : ℝ) + 1) * Real.log n * (A ^ (k + 1)) n := by
  have h := congrArg (fun f : AF => f n) (power_rule A k)
  have eval_smul (j : ℕ) (f : AF) : (j • f) n = (j : ℝ) * f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ArithmeticFunction.add_apply, ih, Nat.cast_succ]; ring
  rw [eval_smul] at h
  change (A ^ (k + 1)) n * Real.log n = ((k + 1 : ℕ) : ℝ) * (D A * A ^ k) n at h
  push_cast at h
  field_simp
  linarith only [h]

theorem remainder_identity (A V : AF) (hAV : (1 + A) * V = 1) (K n : ℕ) :
    (D A * V) n = (∑ k ∈ range K, (-1 : ℝ) ^ k * (D A * A ^ k) n) + (-1 : ℝ) ^ K * (D A * A ^ K * V) n := by
  induction K with
  | zero => simp only [range_zero, sum_empty, pow_zero, one_mul, mul_one, zero_add]
  | succ K ih =>
    have hV : V = 1 - A * V := by
      have h : V + A * V = 1 := by rw [← hAV]; ring
      linear_combination h
    have split : D A * A ^ K * V = D A * A ^ K - D A * A ^ (K + 1) * V := by
      calc _ = D A * A ^ K * (1 - A * V) := by rw [← hV]
        _ = _ := by ring
    have e := congrArg (fun f : AF => f n) split
    change (D A * A ^ K * V) n = (D A * A ^ K - D A * A ^ (K + 1) * V) n at e
    rw [sub_apply] at e
    rw [ih, Finset.sum_range_succ, e, pow_succ]
    ring

theorem short_expansion (K B : ℕ) (hB : 1 ≤ B) (V : AF)
    (hV : shortFactors (rough wheel ζ) B * V = 1) (n : ℕ) (hn : n < 37 ^ (K + 1)) :
    (D (shortFactors (rough wheel ζ) B) * V) n =
      ∑ k ∈ range K, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (atoms B ^ (k + 1)) n := by
  let A := atoms B
  have ha : above A 37 := atoms_above B hB
  have hD : D A = D (shortFactors (rough wheel ζ) B) := by dsimp [A, atoms]; rw [deriv_sub, deriv_one, sub_zero]
  have hAV : (1 + A) * V = 1 := by simpa [A, atoms] using hV
  have hz : above (D A * A ^ K * V) (37 ^ (K + 1)) := by
    have h := above_mul (above_mul (above_D ha) (above_pow ha K)) (above_one V)
    rwa [Nat.mul_one, ← pow_succ'] at h
  have point := remainder_identity A V hAV K n
  rw [hz n hn, mul_zero, add_zero] at point
  rw [← hD, point]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coefficient]; dsimp [A]; ring

abbrev terms : ℕ := 8

end Ap2PowLogShort

namespace Ap2PowWheelCertificate
open Ap2PowLogSplit Ap2PowLogShort Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem nonunit_mangoldt_le (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime k q),
      ArithmeticFunction.vonMangoldt k) ≤ (q.primeFactors.card : ℝ) * Real.log n := by
  let K := (Finset.range (n + 1)).filter (fun k => ¬ k.Coprime q)
  let T := K.filter IsPrimePow
  let E (p : ℕ) := Finset.Icc 1 (Nat.log p n)
  have repr {k : ℕ} (hk : k ∈ T) : k.minFac ∈ q.primeFactors ∧ ∃ a ∈ E k.minFac, k.minFac ^ a = k := by
    obtain ⟨hkK, hpp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkN, hbad⟩ := Finset.mem_filter.mp hkK
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff k).1 hpp
    rw [Nat.pow_minFac ha.ne', hp.minFac_eq]
    have hd : p ∣ q := by by_contra h; exact hbad ((hp.coprime_iff_not_dvd.2 h).pow_left a)
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, a, Finset.mem_Icc.mpr ⟨ha, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt (by have := Finset.mem_range.mp hkN; omega)
  have fiber (p : ℕ) (hp : p ∈ q.primeFactors) :
      (∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k) ≤ Real.log n := by
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hsub : T.filter (fun k => k.minFac = p) ⊆ (E p).image (fun a => p ^ a) := by
      intro k hk
      obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
      have hrep := (repr hkT).2
      rw [hbase] at hrep
      exact Finset.mem_image.mpr hrep
    have hc : (T.filter (fun k => k.minFac = p)).card ≤ Nat.log p n := by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      simpa [E, Nat.card_Icc] using this
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpprime.one_le)
    calc
      _ = ∑ _k ∈ T.filter (fun k => k.minFac = p), Real.log (p : ℝ) := by
        apply Finset.sum_congr rfl; intro k hk
        obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left (Finset.mem_filter.mp hkT).2, hbase]
      _ ≤ (Nat.log p n : ℝ) * Real.log p := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog
      _ = Real.log ((p : ℝ) ^ (Nat.log p n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log n := Real.log_le_log (by exact_mod_cast pow_pos hpprime.pos _)
        (by exact_mod_cast Nat.pow_log_le_self p (by omega))
  change (∑ k ∈ K, ArithmeticFunction.vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hout =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (fun h => hout (Finset.mem_filter.mpr ⟨hk, h⟩)))
    _ = ∑ p ∈ q.primeFactors, ∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => (repr hk).1) _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log n := Finset.sum_le_sum fiber
    _ = _ := by simp

def short (B n : ℕ) : ℝ :=
  ∑ k ∈ range terms, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (atoms B ^ (k + 1)) n

def long (B : ℕ) : AF := D (rough wheel μ * largeFactors (rough wheel ζ) B)

def mass (B q a x : ℕ) :=
  ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), (short B n + long B n)

theorem mass_eq (B q a x : ℕ) (hB : 1 ≤ B) (ht : x < (B + 1) * (B + 1)) (hx : x < 37 ^ (terms + 1)) :
    mass B q a x = ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q),
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
  obtain ⟨V, hV, hs⟩ := rough_vonMangoldt_split wheel B hB
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ x := by have := mem_range.mp (mem_filter.mp hn).1; omega
  have h := hs n (lt_of_le_of_lt hn' ht)
  rw [short_expansion terms B hB V hV n (hn'.trans_lt hx)] at h
  exact h.symm

theorem wheel_prime_factors : wheel.primeFactors.card = 11 := by decide +kernel

theorem full_mass_bounds (B q a x : ℕ) (hB : 1 ≤ B) (h1 : 1 ≤ x)
    (ht : x < (B + 1) * (B + 1)) (hx : x < 37 ^ (terms + 1)) :
    let ψ := ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n
    mass B q a x ≤ ψ ∧ ψ ≤ mass B q a x + 11 * Real.log x := by
  intro ψ
  let F := (range (x + 1)).filter (fun n => n % q = a % q)
  let bad := F.filter (fun n => ¬ n.Coprime wheel)
  have split : ψ = mass B q a x + ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬ n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := Finset.sum_filter _ _
    rw [mass_eq B q a x hB ht hx, hbad]
    change _ = (∑ n ∈ F, if n.Coprime wheel then _ else _) + ∑ n ∈ F, _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by by_cases h : n.Coprime wheel <;> simp [h])
  have nonneg : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sub : bad ⊆ (range (x + 1)).filter (fun n => ¬ n.Coprime wheel) := fun n hn => by
    obtain ⟨hf, hc⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hc⟩
  have sup := Finset.sum_le_sum_of_subset_of_nonneg (f := ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h := nonunit_mangoldt_le wheel x (by decide) h1
  rw [wheel_prime_factors] at h
  push_cast at h
  exact ⟨by linarith only [split, nonneg], by linarith only [split, sup, h]⟩

end Ap2PowWheelCertificate

namespace Ap2PowAtomTuples
open Finset Ap2PowLogSplit Ap2PowLogShort
open scoped ArithmeticFunction.zeta

abbrev Atom (B : ℕ) := {a : Fin (B + 1) // 1 < a.val ∧ a.val.Coprime wheel}
def value {B : ℕ} (a : Atom B) : ℕ := a.val.val
theorem value_pos {B : ℕ} (a : Atom B) : 0 < value a := Nat.zero_lt_one.trans a.prop.1
abbrev Tuple (B k : ℕ) := Fin k → Atom B
def product {B k : ℕ} (t : Tuple B k) : ℕ := ∏ i, value (t i)
def index {B k : ℕ} (bin : ℕ → ℕ) (t : Tuple B k) : ℕ := ∑ i, bin (value (t i))

def point (m : ℕ+) : AF := ⟨fun n => if (m : ℕ) = n then 1 else 0, by simp [m.property.ne']⟩

private theorem point_mul (m n : ℕ+) : point (m * n) = point m * point n := by
  ext x
  rw [ArithmeticFunction.mul_apply]
  change (if (m : ℕ) * n = x then (1 : ℝ) else 0) =
    ∑ p ∈ x.divisorsAntidiagonal, (if (m : ℕ) = p.1 then 1 else 0) * (if (n : ℕ) = p.2 then 1 else 0)
  by_cases h : (m : ℕ) * n = x
  · subst x
    have hm : ((m : ℕ), (n : ℕ)) ∈ ((m : ℕ) * n).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero m.property.ne' n.property.ne'⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp
    · rintro ⟨u, v⟩ _ hne
      by_cases hu : (m : ℕ) = u
      · have hv : (n : ℕ) ≠ v := by rintro rfl; exact hne (by simp [hu])
        simp [hv]
      · simp [hu]
  · rw [if_neg h]; symm; apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    have hprod : u * v = x := (Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hu : (m : ℕ) = u
    · have hv : (n : ℕ) ≠ v := fun hv => h (by simpa [hu, hv] using hprod)
      simp [hv]
    · simp [hu]

private def pointHom : ℕ+ →* AF where
  toFun := point
  map_one' := by ext n; simp [point, ArithmeticFunction.one_apply, eq_comm]
  map_mul' := point_mul

private def atomPos {B : ℕ} (a : Atom B) : ℕ+ := ⟨value a, value_pos a⟩

private theorem sum_at {ι : Type*} (S : Finset ι) (f : ι → AF) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi, ArithmeticFunction.add_apply, ih]

private theorem atoms_eq (B : ℕ) (hB : 1 ≤ B) : atoms B = ∑ a : Atom B, pointHom (atomPos a) := by
  classical
  ext n; rw [sum_at]
  change (if n ≤ B then if n.Coprime wheel then (ζ : AF) n else 0 else 0) - (1 : AF) n =
    ∑ a : Atom B, if value a = n then (1 : ℝ) else 0
  by_cases hn : 1 < n ∧ n ≤ B ∧ n.Coprime wheel
  · let a : Atom B := ⟨⟨n, by omega⟩, hn.1, hn.2.2⟩
    rw [Finset.sum_eq_single a]
    · simp [a, value, hn.2.1, hn.2.2, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, show n ≠ 1 by omega, show n ≠ 0 by omega]
    · intro b _ hb; apply if_neg; intro he; exact hb (Subtype.ext (Fin.ext he))
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases h0 : n = 0
      · simp [h0]
      by_cases h1 : n = 1
      · simp [h1, hB, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
      split_ifs <;> simp_all [ArithmeticFunction.one_apply] <;> omega
    · intro a _; apply if_neg; rintro rfl
      exact hn ⟨a.prop.1, by have h := a.val.isLt; unfold value; omega, a.prop.2⟩

theorem power_as_tuples (B k n : ℕ) (hB : 1 ≤ B) :
    (atoms B ^ k) n = ∑ t : Tuple B k, if product t = n then (1 : ℝ) else 0 := by
  rw [atoms_eq B hB, Fintype.sum_pow, sum_at]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← map_prod]
  change (if PNat.coeMonoidHom (∏ i, atomPos (t i)) = n then (1 : ℝ) else 0) = _
  rw [map_prod]; rfl

theorem weighted_power_as_tuples (q B k x c : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % q = c % q),
      Real.log n * (atoms B ^ k) n) =
    ∑ t : Tuple B k, if product t ≤ x ∧ product t % q = c % q then Real.log (product t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

end Ap2PowAtomTuples

namespace Ap2PowBinTransfer
open Finset Ap2PowAtomTuples
open scoped Polynomial

abbrev Lanes (q : ℕ) := MonoidAlgebra ℕ (ZMod q)

def binPoly (q B : ℕ) (bin : ℕ → ℕ) : (Lanes q)[X] :=
  ∑ a : Atom B, Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) * Polynomial.X ^ bin (value a)

def count (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) : ℕ :=
  (((binPoly q B bin ^ k).coeff i).coeff) c

theorem count_tuples (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count q B bin k c i = ∑ t : Tuple B k, if index bin t = i ∧ product t % q = c % q then 1 else 0 := by
  classical
  unfold count binPoly
  have expand := Fintype.sum_pow (fun a : Atom B =>
    (Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) * Polynomial.X ^ bin (value a) : (Lanes q)[X])) k
  rw [expand, Polynomial.finsetSum_coeff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul_X_pow, ← map_prod]
  have heq : (∏ j, (value (t j) : ZMod q)) = (product t : ZMod q) := by simp [product]
  rw [heq]
  by_cases hi : i = index bin t
  · simp only [show i = ∑ j, bin (value (t j)) from hi, if_pos rfl, index, true_and]
    simp [MonoidAlgebra.of_apply, Finsupp.single_apply, ZMod.natCast_eq_natCast_iff, Nat.ModEq, eq_comm]
  · have hn : i ≠ ∑ j, bin (value (t j)) := hi
    simp [hn, Ne.symm hn, index]

theorem weighted_counts (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ S, w i * (count q B bin k c i : ℝ) =
      ∑ t : Tuple B k, if index bin t ∈ S ∧ product t % q = c % q then w (index bin t) else 0 := by
  classical
  simp_rw [count_tuples, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : product t % q = c % q
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]

def binGood (R B : ℕ) (bin : ℕ → ℕ) : Prop :=
  ∀ a : Atom B, (bin (value a) : ℝ) / R ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((bin (value a) : ℝ) + 1) / R

def lowWeight (R _k i : ℕ) : ℝ := (i : ℝ) / R
def highWeight (R k i : ℕ) : ℝ := ((i : ℝ) + k) / R

theorem log_bounds {R B : ℕ} {bin : ℕ → ℕ} (good : binGood R B bin) {k : ℕ} (t : Tuple B k) :
    lowWeight R k (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight R k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s := univ) (fun i _ => (good (t i)).1)
  have hi := Finset.sum_le_sum (s := univ) (fun i _ => (good (t i)).2)
  simp only [← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at lo hi
  rw [hlog]
  simp only [lowWeight, highWeight, index, Nat.cast_sum]
  constructor <;> linarith

theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ => value_pos (t i)

theorem weighted_power_bounds {R q B k c x j : ℕ} (hR : 0 < R) (hB : 1 ≤ B) (hx : 0 < x)
    {bin : ℕ → ℕ} (good : binGood R B bin)
    (lo : (j : ℝ) / R ≤ Real.log x) (hi : Real.log x < ((j : ℝ) + 1) / R) :
    let mass := ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q),
      Real.log n * (Ap2PowLogShort.atoms B ^ k) n
    (∑ i ∈ (range (j + 1)).filter (fun i => i + k ≤ j), lowWeight R k i * (count q B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j + 1), highWeight R k i * (count q B bin k c i : ℝ) := by
  classical
  dsimp only
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  rw [weighted_power_as_tuples q B k x c hB, weighted_counts, weighted_counts]
  have transfer (t : Tuple B k) : (index bin t + k ≤ j → product t ≤ x) ∧ (product t ≤ x → index bin t ≤ j) := by
    have hh := log_bounds good t
    have hp : (0 : ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t : ℝ) + k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        dsimp [highWeight] at hh
        have h1 : ((index bin t : ℝ) + k) / R ≤ (j : ℝ) / R := div_le_div_of_nonneg_right hr hRp.le
        linarith [hh.2, h1, lo]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t : ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j : ℝ) + 1 ≤ index bin t := by exact_mod_cast (show j + 1 ≤ index bin t by omega)
      dsimp [lowWeight] at hh
      have h1 : ((j : ℝ) + 1) / R ≤ (index bin t : ℝ) / R := div_le_div_of_nonneg_right hr hRp.le
      linarith [hh.1, h1, hi]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t + k ≤ j ∧ product t % q = c % q
    · simp [H.1, H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1, h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

end Ap2PowBinTransfer

-- =========================================================================
-- Remaining Ap2Pow Core Modules (Density, Abel, Long, Rank, CoarsePair, Grid)
-- =========================================================================

namespace Ap2PowDensity
open Finset

noncomputable def points (q w a : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)

noncomputable def count (q w a : ℕ) (t : ℝ) := (points q w a t).card

private theorem mem_points {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a := by
  simp only [points, mem_filter, mem_Icc, Nat.le_floor_iff ht]
  tauto

private theorem split {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : (p * b) % q = a) {t : ℝ} (ht : 0 ≤ t) :
    count q w a t = count q (w * p) a t + count q w b (t / p) := by
  classical
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t / p := div_nonneg ht pp.le
  have kept : (points q w a t).filter (fun n => ¬p ∣ n) = points q (w * p) a t := by
    ext n
    simp only [mem_filter, mem_points ht, Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p * m ∈ points q w a t ↔ m ∈ points q w b (t / p) := by
    have e : (p * m) % q = a ↔ m % q = b := by
      have h : (p * m ≡ p * b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change (p * m) % q = (p * b) % q ↔ m % q = b % q at h
      simpa only [hab, Nat.mod_eq_of_lt hb] using h
    rw [mem_points ht, mem_points ht', Nat.cast_mul, Nat.coprime_mul_iff_left,
      le_div_iff₀ pp, mul_comm (m : ℝ) (p : ℝ), e]
    simp [hp.pos]
    exact fun _ _ _ _ => hw
  have removed : (points q w b (t / p)).card = ((points q w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm, dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh, m, rfl⟩ := mem_filter.mp hn
      exact ⟨m, (product m).mp hh, rfl⟩
  unfold count
  rw [← kept, removed, add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm

def ErrorBound (q w : ℕ) (ρ E : ℝ) : Prop := ∀ a < q, a.Coprime q → ∀ t : ℝ, 0 ≤ t →
  |(count q w a t : ℝ) - ρ * t| ≤ E

theorem errorBound_of_coprime_iff {q w₁ w₂ : ℕ} {ρ E : ℝ}
    (hcop : ∀ n : ℕ, n.Coprime w₁ ↔ n.Coprime w₂)
    (h : ErrorBound q w₁ ρ E) : ErrorBound q w₂ ρ E := by
  intro a ha hc t ht
  have hpts : points q w₂ a t = points q w₁ a t := by
    ext n; simp only [points, mem_filter, hcop n]
  rw [count, hpts]
  exact h a ha hc t ht

def Invertible (q p : ℕ) : Prop := ∀ a : Fin q, a.val.Coprime q →
  ∃ b : Fin q, b.val.Coprime q ∧ (p * b.val) % q = a.val

instance (q p : ℕ) : Decidable (Invertible q p) := by unfold Invertible; infer_instance

theorem lift {q w p : ℕ} {ρ E : ℝ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hi : Invertible q p) (prev : ErrorBound q w ρ E) :
    ErrorBound q (w * p) (ρ * (1 - 1 / (p : ℝ))) (2 * E) := by
  intro a ha hc t ht
  obtain ⟨b, hb, hab⟩ := hi ⟨a, ha⟩ hc
  have lhs := abs_le.mp (prev a ha hc t ht)
  have rhs := abs_le.mp (prev b.val b.isLt hb (t / p) (div_nonneg ht (Nat.cast_nonneg _)))
  have eq : (count q w a t : ℝ) = (count q (w * p) a t : ℝ) + (count q w b.val (t / p) : ℝ) := by
    exact_mod_cast split hp hw hq b.isLt hab ht
  rw [show ρ * (1 - 1 / (p : ℝ)) * t = ρ * t - ρ * (t / p) by ring]
  exact abs_le.mpr ⟨by linarith only [eq, lhs.1, rhs.2], by linarith only [eq, lhs.2, rhs.1]⟩

end Ap2PowDensity

namespace Ap2PowLogAbel
open MeasureTheory Finset intervalIntegral
open scoped Interval

def count (c : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

theorem weighted (c : ℕ → ℝ) {b u ρ E L : ℝ} (hb : 0 < b) (hu : b ≤ u)
    (hlog : 0 ≤ L + Real.log u)
    (h : ∀ t ∈ Set.Icc b u, |count c t - ρ * t| ≤ E) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * c k) -
      ((L + Real.log u) * ρ * u - (L + Real.log b) * count c b - ρ * (u - b))| ≤
      E * (L + Real.log u + Real.log (u / b)) := by
  have hup : 0 < u := hb.trans_le hu
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc b u) :=
    continuousOn_id.inv₀ fun t ht => (hb.trans_le ht.1).ne'
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc b u) volume := hc.integrableOn_Icc
  have hd : deriv (fun t : ℝ => L + Real.log t) = fun t => t⁻¹ := by
    ext t; simp [Real.deriv_log]
  have abel := sum_mul_eq_sub_sub_integral_mul (f := fun t : ℝ => L + Real.log t) c hb.le hu
    (fun t ht => ((Real.hasDerivAt_log (hb.trans_le ht.1).ne').const_add L).differentiableAt) (hd ▸ hi)
  rw [hd, ← intervalIntegral.integral_of_le hu] at abel
  change _ = (L + Real.log u) * count c u - (L + Real.log b) * count c b -
    ∫ t in b..u, t⁻¹ * count c t at abel
  have intR : IntervalIntegrable (fun t : ℝ => t⁻¹ * count c t) volume b u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 (integrableOn_mul_sum_Icc c hb.le hi)
  have intE : IntervalIntegrable (fun t : ℝ => E * t⁻¹) volume b u :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 hi).const_mul E
  have con : IntervalIntegrable (fun _ : ℝ => ρ) volume b u := intervalIntegrable_const
  have estimates (t : ℝ) (ht : t ∈ Set.Icc b u) :
      ρ - E * t⁻¹ ≤ t⁻¹ * count c t ∧ t⁻¹ * count c t ≤ ρ + E * t⁻¹ := by
    rcases abs_le.mp (h t ht) with ⟨low, high⟩
    have pos := hb.trans_le ht.1
    have hcanc : t * t⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
    have hid : ρ * (t * t⁻¹) = ρ := by rw [hcanc, mul_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right low (inv_nonneg.mpr pos.le), hid]
    · nlinarith only [mul_le_mul_of_nonneg_right high (inv_nonneg.mpr pos.le), hid]
  have ilo := integral_mono_on hu (con.sub intE) intR (fun t ht => (estimates t ht).1)
  have ihi := integral_mono_on hu intR (con.add intE) (fun t ht => (estimates t ht).2)
  have eval : (∫ t in b..u, E * t⁻¹) = E * Real.log (u / b) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb hup]
  simp only [intervalIntegral.integral_sub con intE, intervalIntegral.integral_add con intE,
    intervalIntegral.integral_const, smul_eq_mul, eval] at ilo ihi
  rcases abs_le.mp (h u ⟨hu, le_rfl⟩) with ⟨low, high⟩
  rw [abel]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left low hlog, ihi],
    by linarith only [mul_le_mul_of_nonneg_left high hlog, ilo]⟩

end Ap2PowLogAbel

namespace Ap2PowLong
open Finset Ap2PowWheelCertificate Ap2PowLogShort Ap2PowLogSplit Ap2PowDensity
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def divs (B x : ℕ) := (Icc 1 (x / B)).filter (fun d => d.Coprime wheel)
def factors (B n : ℕ) := n.divisorsAntidiagonal.filter (fun dm =>
  B < dm.2 ∧ dm.1.Coprime wheel ∧ dm.2.Coprime wheel)

theorem coprime_pow2_of_wheel {q : ℕ} (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64)
    {n : ℕ} (hn : n.Coprime wheel) : n.Coprime q := by
  have h2w : 2 ∣ wheel := by norm_num [wheel]
  have hc2 : n.Coprime 2 := Nat.Coprime.of_dvd_right h2w hn
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact show n.Coprime (2 ^ 2) from hc2.pow_right 2
  · exact show n.Coprime (2 ^ 3) from hc2.pow_right 3
  · exact show n.Coprime (2 ^ 4) from hc2.pow_right 4
  · exact show n.Coprime (2 ^ 5) from hc2.pow_right 5
  · exact show n.Coprime (2 ^ 6) from hc2.pow_right 6

theorem mass_eq (B n : ℕ) : long B n = ∑ dm ∈ factors B n,
    (μ dm.1 : ℝ) * Real.log (dm.1 * dm.2 : ℕ) := by
  change ((rough wheel μ * largeFactors (rough wheel ζ) B) n) * Real.log n = _
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul, factors, sum_filter]
  apply sum_congr rfl
  rintro ⟨d, m⟩ h
  obtain ⟨eq, hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change d * m = n at eq
  have hm : m ≠ 0 := by intro z; simp [z] at eq; omega
  change (if d.Coprime wheel then (μ d : ℝ) else 0) *
      ((if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) -
       (if m ≤ B then (if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) else 0)) * Real.log n =
    (if B < m ∧ d.Coprime wheel ∧ m.Coprime wheel then (μ d : ℝ) * Real.log (d * m : ℕ) else 0)
  have hz : (ζ m : ℕ) = 1 := by simp [ArithmeticFunction.zeta_apply, hm]
  by_cases hB : m ≤ B
  · simp [hB, Nat.not_lt.mpr hB]
  · by_cases hd : d.Coprime wheel <;> by_cases hc : m.Coprime wheel <;>
      simp [hB, Nat.lt_of_not_ge hB, hd, hc, hz, eq]
    rw [ite_eq_left hc, ite_eq_left hd, ite_eq_left ⟨hd, hc⟩]

def mults (q B x d a : ℕ) := (Ioc B (x / d)).filter (fun m => m.Coprime wheel ∧ (d * m) % q = a)

theorem sum_eq (q B a x : ℕ) (hB : 0 < B) :
    (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a), long B n) =
      ∑ d ∈ divs B x, (μ d : ℝ) * ∑ m ∈ mults q B x d a, Real.log (d * m : ℕ) := by
  classical
  let rows := (range (x + 1)).filter (fun n => n % q = a)
  let pairs := rows.biUnion (factors B)
  let weight := fun dm : ℕ × ℕ => (μ dm.1 : ℝ) * Real.log (dm.1 * dm.2 : ℕ)
  have unique : (↑rows : Set ℕ).PairwiseDisjoint (factors B) := by
    intro n _ k _ hnk
    apply Finset.disjoint_left.mpr
    intro dm hn hk
    exact hnk ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hn).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hk).1).1)
  have fibers (dm : ℕ × ℕ) : dm ∈ pairs ↔ dm.1 ∈ divs B x ∧ dm.2 ∈ mults q B x dm.1 a := by
    obtain ⟨d, m⟩ := dm
    change (d, m) ∈ rows.biUnion (factors B) ↔ _
    simp only [mem_biUnion, rows, mem_filter, mem_range, factors, Nat.mem_divisorsAntidiagonal,
      divs, mults, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨n, ⟨hx, hr⟩, ⟨prod, hn⟩, hm, hd, hc⟩
      subst n
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun z => hn (by simp [z]))
      have hdx : d * B ≤ x := (Nat.mul_le_mul_left d hm.le).trans (by omega)
      have hmx : m * d ≤ x := by rw [Nat.mul_comm]; omega
      exact ⟨⟨⟨hdpos, (Nat.le_div_iff_mul_le hB).mpr hdx⟩, hd⟩,
        ⟨⟨hm, (Nat.le_div_iff_mul_le hdpos).mpr hmx⟩, hc, hr⟩⟩
    · rintro ⟨⟨⟨hdp, hdx⟩, hd⟩, ⟨⟨hm, hmx⟩, hc, hr⟩⟩
      have pos : 0 < d * m := Nat.mul_pos hdp (by omega)
      have lim := (Nat.le_div_iff_mul_le (show 0 < d from hdp)).mp hmx
      rw [Nat.mul_comm] at lim
      exact ⟨d * m, ⟨by omega, hr⟩, ⟨rfl, pos.ne'⟩, hm, hd, hc⟩
  calc
    _ = ∑ n ∈ rows, ∑ dm ∈ factors B n, weight dm := by simp_rw [mass_eq]; rfl
    _ = ∑ dm ∈ pairs, weight dm := (sum_biUnion unique).symm
    _ = ∑ d ∈ divs B x, ∑ m ∈ mults q B x d a, weight (d, m) :=
      sum_finset_product pairs (divs B x) (fun d => mults q B x d a) fibers
    _ = _ := by simp only [mul_sum]; rfl

theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : Invertible q d := by
  letI : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u : ZMod q).val, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, ?_⟩
  change (d * (u : ZMod q).val) % q = a.val
  rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  have eu : (d : ZMod q) * (u : ZMod q) = (a.val : ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc, ← ZMod.coe_unitOfCoprime a.val ha, ← Units.val_mul]
    simp [u]
  rw [eu, ZMod.val_natCast_of_lt a.isLt]

private def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ m % q = a then 1 else 0

private theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    Ap2PowLogAbel.count (indicator q w a) t = (count q w a t : ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases z : n = 0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold Ap2PowLogAbel.count indicator count points
  rw [Finset.sum_boole, sets]

def mainTerm (B x d : ℕ) : ℝ := (x : ℝ) / d * (Real.log x - 1) - B * (Real.log ((d : ℝ) * B) - 1)
def nonzeroDivs (B x : ℕ) := (divs B x).filter fun d => μ d ≠ 0

end Ap2PowLong

namespace Ap2PowSharpLong
open Finset Ap2PowWheelCertificate Ap2PowLogShort Ap2PowLogSplit Ap2PowDensity Ap2PowLong
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def AtEndpoint (q w : ℕ) (ρ b e : ℝ) := ∀ a < q, a.Coprime q → |(count q w a b : ℝ) - ρ * b| ≤ e

private def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ m % q = a then 1 else 0

private theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    Ap2PowLogAbel.count (indicator q w a) t = (count q w a t : ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases z : n = 0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold Ap2PowLogAbel.count indicator count points
  rw [Finset.sum_boole, sets]

theorem weight {q w a : ℕ} {ρ E b u L E₀ D : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (ep : AtEndpoint q w ρ b E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 67 * E + 50 * E₀ ≤ 50 * D)
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b) (ratio : 50 * Real.log (u / b) ≤ 17 * (L + Real.log u)) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * indicator q w a k) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1))| ≤ D * (L + Real.log u) := by
  have hmu := Real.log_le_log hb hu
  have lu : 0 ≤ L + Real.log u := by linarith only [hmu, hL]
  have h := Ap2PowLogAbel.weighted (indicator q w a) hb hu lu (ρ := ρ) (E := E) (fun t ht => by
    rw [count_indicator hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicator hw] at h
  obtain ⟨el, er⟩ := abs_le.mp h
  obtain ⟨bl, br⟩ := abs_le.mp (ep a ha hc)
  have budget : E * (L + Real.log u + Real.log (u / b)) + E₀ * (L + Real.log b) ≤ D * (L + Real.log u) := by
    nlinarith only [mul_le_mul_of_nonneg_left ratio hE, mul_le_mul_of_nonneg_left hmu he,
      mul_le_mul_of_nonneg_right hD lu]
  exact abs_le.mpr ⟨by linarith only [el, mul_le_mul_of_nonneg_left br hL, budget],
    by linarith only [er, mul_le_mul_of_nonneg_left bl hL, budget]⟩

theorem ratio_small {B x d : ℕ} (bp : 0 < B) (dp : 0 < d) (xp : 0 < x) (power : x ^ 33 ≤ B ^ 50) :
    50 * Real.log (((x : ℝ) / d) / B) ≤ 17 * (Real.log d + Real.log ((x : ℝ) / d)) := by
  have hpow : (x : ℝ) ^ 33 ≤ (B : ℝ) ^ 50 := by exact_mod_cast power
  have xr := (Nat.cast_pos.mpr xp : (0 : ℝ) < x)
  have dr := (Nat.cast_pos.mpr dp : (0 : ℝ) < d)
  have br := (Nat.cast_pos.mpr bp : (0 : ℝ) < B)
  have logPow := Real.log_le_log (pow_pos xr 33) hpow
  have ld : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast dp)
  rw [Real.log_pow, Real.log_pow] at logPow
  rw [Real.log_div (div_pos xr dr).ne' br.ne', Real.log_div xr.ne' dr.ne']
  norm_num at logPow
  linarith only [ld, logPow]

theorem row {q B x d a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q)
    (hqc : ∀ n : ℕ, n.Coprime wheel → n.Coprime q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (ep : AtEndpoint q wheel ρ B E₀) (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 67 * E + 50 * E₀ ≤ 50 * D)
    (xp : 0 < x) (power : x ^ 33 ≤ B ^ 50) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d| ≤ D * Real.log x := by
  obtain ⟨hI, hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp, hdX⟩ := mem_Icc.mp hI
  have dp : (0 : ℝ) < d := by exact_mod_cast hdp
  have bp : (0 : ℝ) < B := by exact_mod_cast hB
  have bound : (B : ℝ) ≤ (x : ℝ) / d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B * d ≤ x)
  have dc := hqc d hcW
  obtain ⟨r, hr, hmod⟩ := inverse q d hq dc ⟨a, ha⟩ hc
  have congruence (m : ℕ) : (d * m) % q = a ↔ m % q = r.val := by
    have h : (d * m ≡ d * r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm, fun h => h.mul_left d⟩
    change (d * m) % q = (d * r.val) % q ↔ m % q = r.val % q at h
    simpa only [hmod, Nat.mod_eq_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight (w := wheel) (by decide) r.isLt hr den ep hE he hD bp bound
    (add_nonneg logd logB) (ratio_small hB hdp xp power)
  have hx : (0 : ℝ) < x := by
    have := bp.trans_le bound
    exact (div_pos_iff_of_pos_right dp).mp this
  have logX : Real.log (d : ℝ) + Real.log ((x : ℝ) / d) = Real.log (x : ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x : ℝ) / d⌋₊ = x / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [Nat.floor_natCast, floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z - ρ * mainTerm B x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul, Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime wheel ∧ m % q = r.val <;> simp [indicator, congruence m, hgood]

theorem total {q B x a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q)
    (hqc : ∀ n : ℕ, n.Coprime wheel → n.Coprime q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 67 * E + 50 * E₀ ≤ 50 * D) (power : x ^ 33 ≤ B ^ 50) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => n % q = a), long B n) -
      ρ * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d| ≤
      ((nonzeroDivs B x).card : ℝ) * (D * Real.log x) := by
  rw [sum_eq q B a x hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ D * Real.log x := mul_nonneg (by linarith only [he, hE, hD])
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
        ρ * ((μ d : ℝ) * mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, (if μ d ≠ 0 then (D * Real.log x) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row hq hqc ha hc den hB ep hE he hD hx power hd
        rw [ite_eq_left hz, show (μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
              ρ * ((μ d : ℝ) * mainTerm B x d) = (μ d : ℝ) * ((∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
                ρ * mainTerm B x d) by ring, abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

end Ap2PowSharpLong

namespace Ap2PowEndpointRank
open Finset Ap2PowDensity

private theorem member {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a := by
  simp only [points, mem_filter, mem_Icc, Nat.le_floor_iff ht]
  tauto

private theorem splitCount {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : (p * b) % q = a) {t : ℝ} (ht : 0 ≤ t) :
    count q w a t = count q (w * p) a t + count q w b (t / p) := by
  classical
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t / p := div_nonneg ht pp.le
  have kept : (points q w a t).filter (fun n => ¬p ∣ n) = points q (w * p) a t := by
    ext n
    simp only [mem_filter, member ht, Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p * m ∈ points q w a t ↔ m ∈ points q w b (t / p) := by
    have e : (p * m) % q = a ↔ m % q = b := by
      have h : (p * m ≡ p * b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change (p * m) % q = (p * b) % q ↔ m % q = b % q at h
      simpa only [hab, Nat.mod_eq_of_lt hb] using h
    rw [member ht, member ht', Nat.cast_mul, Nat.coprime_mul_iff_left,
      le_div_iff₀ pp, mul_comm (m : ℝ) (p : ℝ), e]
    simp [hp.pos]
    exact fun _ _ _ _ => hw
  have removed : (points q w b (t / p)).card = ((points q w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm, dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh, m, rfl⟩ := mem_filter.mp hn
      exact ⟨m, (product m).mp hh, rfl⟩
  unfold count
  rw [← kept, removed, add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm

def rank0 (q a n : ℕ) := (n + q - a) / q

def RankCorrect (q w : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a < q, a.Coprime q → ∀ n : ℕ, count q w a n = f a n

theorem rank_of_coprime_iff {q w₁ w₂ : ℕ} {f : ℕ → ℕ → ℕ}
    (hcop : ∀ n : ℕ, n.Coprime w₁ ↔ n.Coprime w₂)
    (hf : RankCorrect q w₁ f) : RankCorrect q w₂ f := by
  intro a ha hc n
  have hpts : points q w₂ a n = points q w₁ a n := by
    ext m; simp only [points, mem_filter, hcop m]
  rw [count, hpts]
  exact hf a ha hc n

theorem initial {q : ℕ} (hq : 1 < q) : RankCorrect q q (rank0 q) := by
  intro a ha hc n
  change ((Icc 1 ⌊(n : ℝ)⌋₊).filter _).card = _
  rw [Nat.floor_natCast]
  have ap : 0 < a := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    subst a
    have : q = 1 := by simpa using hc
    omega
  unfold rank0
  symm
  calc
    _ = (range ((n + q - a) / q)).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun j _ => q * j + a)
      · intro j hj
        have jm := mem_range.mp hj
        have le := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp (show j + 1 ≤ (n + q - a) / q by omega)
        have sum : q * j + a ≤ n := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j q] at le; omega
        have rem : (q * j + a) % q = a := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
        have cop : (q * j + a).Coprime q := by simpa [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec (q * j + a) q, rem] using hc
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, sum⟩, cop, rem⟩
      · intro i hi j hj eq
        have h : q * i = q * j := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
      · intro m hm
        obtain ⟨⟨_, h⟩, _, r⟩ := (by simpa only [mem_filter, mem_Icc] using hm : (1 ≤ m ∧ m ≤ n) ∧ m.Coprime q ∧ m % q = a)
        have e := Nat.div_add_mod m q
        rw [r] at e
        refine ⟨m / q, mem_range.mpr ?_, e⟩
        apply Nat.lt_of_succ_le
        apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
        rw [Nat.succ_mul, Nat.mul_comm (m / q) q]
        omega

def step (q p z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) := f a n - f ((a * z) % q) (n / p)

def UnitInv (q p z : ℕ) := ∀ a : Fin q, a.val.Coprime q →
    ((a.val * z) % q).Coprime q ∧ (p * ((a.val * z) % q)) % q = a.val

instance (q p z : ℕ) : Decidable (UnitInv q p z) := by unfold UnitInv; infer_instance

theorem extend {q w p z : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hp : p.Prime) (cw : p.Coprime w)
    (cq : p.Coprime q) (hz : UnitInv q p z) (hf : RankCorrect q w f) :
    RankCorrect q (w * p) (step q p z f) := by
  intro a ha hc n
  obtain ⟨c, r⟩ := hz ⟨a, ha⟩ hc
  change ((a * z) % q).Coprime q at c
  change (p * ((a * z) % q)) % q = a at r
  have b := Nat.mod_lt (a * z) hq
  have eq := splitCount hp cw cq b r (t := (n : ℝ)) (by positivity)
  have floors : count q w ((a * z) % q) ((n : ℝ) / p) = count q w ((a * z) % q) ((n / p : ℕ) : ℝ) := by
    unfold count points
    rw [Nat.floor_div_natCast, Nat.floor_natCast, Nat.floor_natCast]
  rw [floors, hf a ha hc n, hf _ b c] at eq
  unfold step
  omega

def endpointOK (q phi n D : ℕ) (f : ℕ → ℕ → ℕ) :=
   (List.range q).all fun a => !decide (a.Coprime q) ||
     decide (200560490130 * phi * (f a n) ≤ 30656102400 * n + 200560490130 * phi * D ∧
        30656102400 * n ≤ 200560490130 * phi * (f a n) + 200560490130 * phi * D)

theorem cutoff {q phi n D : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hphi : phi = q.totient)
    (hf : RankCorrect q 200560490130 f) (ok : endpointOK q phi n D f = true) {a : ℕ} (ha : a < q) (hc : a.Coprime q) :
    |(count q 200560490130 a n : ℝ) - ((30656102400 : ℝ) / (200560490130 * q.totient)) * n| ≤ D := by
  have prop := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at prop
  have decided := Bool.or_eq_true_iff.mp prop
  have rest := decided.resolve_left (by simp [hc])
  have prop := of_decide_eq_true rest
  rw [hphi] at prop
  let h : ℝ := 200560490130 * q.totient
  have z : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp : 0 < h := by dsimp [h]; positivity
  have l : h * (f a n) ≤ 30656102400 * (n : ℝ) + h * D := by dsimp only [h]; exact_mod_cast prop.1
  have u : 30656102400 * (n : ℝ) ≤ h * (f a n) + h * D := by dsimp only [h]; exact_mod_cast prop.2
  rw [hf a ha hc n, abs_le]
  change -(D : ℝ) ≤ _ - (30656102400 / h) * n ∧ _ - (30656102400 / h) * n ≤ _
  constructor <;> (field_simp [hp.ne']; first | linarith only [l] | linarith only [u])

end Ap2PowEndpointRank
