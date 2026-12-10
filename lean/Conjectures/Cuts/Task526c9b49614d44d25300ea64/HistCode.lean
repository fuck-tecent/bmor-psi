import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges

noncomputable section

namespace Ap2PowHistLanes
open Finset Ap2PowWords Ap2PowMomentLaw

theorem bitwise_eq {w n : ℕ} (wp : 0 < w) (op : Bool → Bool → Bool) (zero : op false false = false)
    (f g : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g) :
    Nat.bitwise op (packed w n f) (packed w n g) = packed w n (fun i => Nat.bitwise op (f i) (g i)) := by
  have bounded (r : ℕ → ℕ) (hr : Fits w n r) : packed w n r < 2 ^ (w * n) := packed_lt w n r hr
  apply extWord wp
  · rw [← pow_mul]; exact Nat.bitwise_lt_two_pow (bounded f hf) (bounded g hg)
  · intro i hi; exact Nat.bitwise_lt_two_pow (hf _ hi) (hg _ hi)
  · intro i hi
    have dist (x y : ℕ) : lane w i (Nat.bitwise op x y) = Nat.bitwise op (lane w i x) (lane w i y) := by
      simp only [lane, Nat.shiftRight_eq_div_pow, Nat.bitwise_mod_two_pow zero, Nat.bitwise_div_two_pow zero]
    rw [dist, lane_word w n f hf hi, lane_word w n g hg hi]

def select (w n x y selector : ℕ) :=
  x ^^^ ((x ^^^ y) &&& (selector * ((1 <<< w) - 1)))

theorem select_eq {w n : ℕ} (wp : 0 < w) (f g s : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g)
    (hs : ∀ i < n, s i = 0 ∨ s i = 1) :
    select w n (packed w n f) (packed w n g) (packed w n s) =
      packed w n (fun i => if s i = 0 then f i else g i) := by
  have hX (i : ℕ) (hi : i < n) : f i ^^^ g i < 2 ^ w := Nat.bitwise_lt_two_pow (hf i hi) (hg i hi)
  have hS (i : ℕ) (his : i < n) : s i * (2 ^ w - 1) < 2 ^ w := by
    rcases hs i his with h | h <;> rw [h] <;> simp
  have band := bitwise_eq wp Bool.and rfl (fun i => f i ^^^ g i) (fun i => s i * (2 ^ w - 1)) hX hS
  have out := bitwise_eq wp Bool.xor rfl f (fun i => (f i ^^^ g i) &&& (s i * (2 ^ w - 1))) hf
    (fun i hi => Nat.and_le_left.trans_lt (hX i hi))
  change _ ^^^ ((_ ^^^ _) &&& (_ * ((1 <<< w) - 1))) = _
  have hx : packed w n f ^^^ packed w n g = packed w n (fun i => f i ^^^ g i) :=
    bitwise_eq wp Bool.xor rfl f g hf hg
  have hand : (packed w n (fun i => f i ^^^ g i) &&& packed w n (fun i => s i * (2 ^ w - 1))) =
      packed w n (fun i => (f i ^^^ g i) &&& (s i * (2 ^ w - 1))) := band
  have hout : (packed w n f ^^^ packed w n (fun i => (f i ^^^ g i) &&& (s i * (2 ^ w - 1)))) =
      packed w n (fun i => f i ^^^ ((f i ^^^ g i) &&& (s i * (2 ^ w - 1)))) := out
  rw [Nat.one_shiftLeft, pack_scale, hx, hand, hout]
  apply sum_congr rfl
  intro i hi
  have inR := mem_range.mp hi
  rcases hs i inR with z | z
  · simp [z]
  · simp [z, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hX i inR), ← Nat.xor_assoc]

theorem bit_packed {w n : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w n f) (j : ℕ) :
    (packed w n f).testBit j = (decide (j / w < n) && (f (j / w)).testBit (j % w)) := by
  by_cases live : j / w < n
  · have atLane := congrArg (fun x : ℕ => x.testBit (j % w)) (lane_word w n f fit live)
    simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.mod_lt _ wp,
      decide_true, Bool.true_and, live, Nat.div_add_mod] using atLane
  · have le : w * n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (by omega)
    have upper : (2 ^ w) ^ n ≤ 2 ^ j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) le
    simp [live, Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le upper)]

theorem bit_ones {w n : ℕ} (hw : 0 < w) (j : ℕ) :
    (ones w n).testBit j = decide (j / w < n ∧ j % w = 0) := by
  have fit : Fits w n (fun _ => 1) := fun _ _ => Nat.one_lt_two_pow_iff.mpr hw.ne'
  rw [ones_eq w n hw, bit_packed hw _ fit]
  have single (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
    change (2 ^ 0 : ℕ).testBit k = _
    rw [Nat.testBit_two_pow]; simp [eq_comm]
  simp only [single, Bool.decide_and]

def join (w n x y : ℕ) := x + (y <<< (w * n))

theorem join_eq (w l h : ℕ) (f : ℕ → ℕ) :
    join w l (packed w l f) (packed w h (fun j => f (l + j))) = packed w (l + h) f := by
  rw [join, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ l)]
  exact (Ap2PowWords.split _ _ _ _).symm

theorem splitWord (w l h : ℕ) (f : ℕ → ℕ) (fit : Fits w l f) :
    let v := packed w (l + h) f
    v % (1 <<< (w * l)) = packed w l f ∧
    v >>> (w * l) = packed w h (fun j => f (l + j)) := by
  intro v
  have low := word_bound (2 ^ w) l f (Nat.two_pow_pos w) fit
  have divpos : 0 < (2 ^ w) ^ l := Nat.pow_pos (Nat.two_pow_pos w)
  simp only [v, packed, Ap2PowWords.split (2 ^ w) l h, Nat.one_shiftLeft,
    Nat.shiftRight_eq_div_pow, pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low,
    Nat.add_mul_div_left _ _ divpos, Nat.div_eq_of_lt low, Nat.zero_add, and_self]

theorem firstLane {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) (pos : 0 < n) :
    packed w n f % (1 <<< w) = f 0 := by
  simpa only [lane, Nat.mul_zero, Nat.shiftRight_zero, Nat.one_shiftLeft] using lane_word w n f fit pos

theorem nest (w m n : ℕ) (f : ℕ → ℕ) :
    packed (w * m) n (fun i => packed w m (fun j => f (m * i + j))) = packed w (m * n) f := by
  induction n with
  | zero => simp [packed, word]
  | succ n ih =>
    have e1 : m * (n + 1) = m * n + m := by ring
    have e2 : (2 ^ (w * m)) ^ n = (2 ^ w) ^ (m * n) := by rw [← pow_mul, ← pow_mul]; ring_nf
    change word (2 ^ (w * m)) (n + 1) _ = word (2 ^ w) (m * (n + 1)) f
    rw [e1, Ap2PowWords.split (2 ^ w) (m * n) m f]
    change word (2 ^ (w * m)) n _ = word (2 ^ w) (m * n) f at ih
    rw [word, Finset.sum_range_succ, ← ih]
    change word (2 ^ (w * m)) n _ + _ = _
    rw [e2, Nat.mul_comm (packed w m fun j => f (m * n + j))]

theorem lane_of_packed {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) {i : ℕ} (hi : i < n) :
    Nat.land (Nat.shiftRight (packed w n f) (w * i)) (Nat.sub (Nat.shiftLeft 1 w) 1) = f i := by
  have h := lane_word w n f fit hi
  change (packed w n f >>> (w * i)) &&& ((1 <<< w) - 1) = f i
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem mask_mod (x k : ℕ) : Nat.land x (Nat.sub (Nat.shiftLeft 1 k) 1) = x % (1 <<< k) := by
  change x &&& ((1 <<< k) - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

end Ap2PowHistLanes

namespace Ap2PowHistSwap
open Ap2PowMomentLaw Ap2PowHistLanes

theorem bit_add_pow {x k : ℕ} (h : x.testBit k = false) (i : ℕ) :
    (x + 2 ^ k).testBit i = (x.testBit i || decide (i = k)) := by
  have hdec : 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + x % 2 ^ (k + 1) = x := Nat.div_add_mod x _
  have hr1 : x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (x % 2 ^ (k + 1)).testBit k = false := by
    rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr : x % 2 ^ (k + 1) < 2 ^ k := by
    by_contra hc
    have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt hc) hr1
    rw [hrk] at this; exact Bool.false_ne_true this
  have hs : 2 ^ k + x % 2 ^ (k + 1) < 2 ^ (k + 1) := by have e := pow_succ 2 k; omega
  have ex : x + 2 ^ k = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + (2 ^ k + x % 2 ^ (k + 1)) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs]
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k + 1
  · simp only [hi, if_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_two_pow_add_eq, hrk]; simp
    · rw [Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, if_false]
    simp [show i ≠ k by omega]

theorem bit_sub_pow {x k : ℕ} (h : x.testBit k = true) (i : ℕ) :
    (x - 2 ^ k).testBit i = (x.testBit i && !decide (i = k)) := by
  have hdec : 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + x % 2 ^ (k + 1) = x := Nat.div_add_mod x _
  have hr1 : x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (x % 2 ^ (k + 1)).testBit k = true := by
    rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr : 2 ^ k ≤ x % 2 ^ (k + 1) := Nat.ge_two_pow_of_testBit hrk
  have hs : x % 2 ^ (k + 1) - 2 ^ k < 2 ^ k := by have e := pow_succ 2 k; omega
  have hs' : x % 2 ^ (k + 1) - 2 ^ k < 2 ^ (k + 1) := by have e := pow_succ 2 k; omega
  have ex : x - 2 ^ k = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + (x % 2 ^ (k + 1) - 2 ^ k) := by omega
  have er : x % 2 ^ (k + 1) = 2 ^ k + (x % 2 ^ (k + 1) - 2 ^ k) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs']
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k + 1
  · simp only [hi, if_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_lt_two_pow hs]; simp
    · rw [er, Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, if_false]
    simp [show i ≠ k by omega]

theorem bit_mod_iff (j k : ℕ) : j.testBit k = decide (2 ^ k ≤ j % 2 ^ (k + 1)) := by
  have hm : (j % 2 ^ (k + 1)).testBit k = j.testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [← hm]
  by_cases h : 2 ^ k ≤ j % 2 ^ (k + 1)
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]; simp [h]

theorem add_shuffle (j a b : ℕ) (hb : b ≤ j) (hab : b ≤ a) : j + (a - b) = (j - b) + a := by omega
theorem sub_shuffle (j a b : ℕ) (hab : b ≤ a) (ha : a ≤ j) : j - (a - b) = (j - a) + b := by omega

def tau (A B i : ℕ) : ℕ := if i = A then B else if i = B then A else i

def sw (A B j : ℕ) : ℕ :=
  if j.testBit A = j.testBit B then j else if j.testBit B then j + (2 ^ A - 2 ^ B) else j - (2 ^ A - 2 ^ B)

theorem sw_bit {A B : ℕ} (hBA : B < A) (j i : ℕ) : (sw A B j).testBit i = j.testBit (tau A B i) := by
  have p2 : 2 ^ B < 2 ^ A := Nat.pow_lt_pow_right (by decide) hBA
  unfold sw tau
  by_cases he : j.testBit A = j.testBit B
  · rw [if_pos he]
    by_cases hA : i = A
    · subst hA; simp [he]
    · by_cases hB : i = B
      · subst hB; simp [hA, he]
      · simp [hA, hB]
  · rw [if_neg he]
    by_cases hb : j.testBit B = true
    · have ha : j.testBit A = false := by cases h : j.testBit A <;> simp_all
      rw [if_pos hb]
      have le : 2 ^ B ≤ j := Nat.ge_two_pow_of_testBit hb
      have ex : j + (2 ^ A - 2 ^ B) = (j - 2 ^ B) + 2 ^ A := add_shuffle j _ _ le p2.le
      have ha' : (j - 2 ^ B).testBit A = false := by rw [bit_sub_pow hb]; simp [ha]
      rw [ex, bit_add_pow ha', bit_sub_pow hb]
      by_cases hA : i = A
      · subst hA; simp [hb, hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]
    · have hb' : j.testBit B = false := by simpa using hb
      have ha : j.testBit A = true := by cases h : j.testBit A <;> simp_all
      rw [if_neg hb]
      have le : 2 ^ A ≤ j := Nat.ge_two_pow_of_testBit ha
      have ex : j - (2 ^ A - 2 ^ B) = (j - 2 ^ A) + 2 ^ B := sub_shuffle j _ _ p2.le le
      have hb2 : (j - 2 ^ A).testBit B = false := by rw [bit_sub_pow ha]; simp [hb']
      rw [ex, bit_add_pow hb2, bit_sub_pow ha]
      by_cases hA : i = A
      · subst hA; simp [hb', hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]

def rep : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d + 1, w, v => rep d (2 * w) (Nat.lor v (Nat.shiftLeft v w))

theorem rep_spec (d : ℕ) : ∀ (w v : ℕ), 0 < w → v < 2 ^ w →
    rep d w v < 2 ^ (w * 2 ^ d) ∧ ∀ j, (rep d w v).testBit j = (decide (j < w * 2 ^ d) && v.testBit (j % w)) := by
  induction d with
  | zero =>
    intro w v _ hv
    refine ⟨by simpa [rep] using hv, ?_⟩
    intro j
    simp only [rep, pow_zero, Nat.mul_one]
    by_cases hj : j < w
    · simp [hj, Nat.mod_eq_of_lt hj]
    · simp only [hj, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))
  | succ d ih =>
    intro w v hw hv
    have hsh : Nat.shiftLeft v w < 2 ^ (2 * w) := by
      change v <<< w < _
      rw [Nat.shiftLeft_eq, two_mul, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos w)
    have hv2 : v < 2 ^ (2 * w) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hor : Nat.lor v (Nat.shiftLeft v w) < 2 ^ (2 * w) := Nat.or_lt_two_pow hv2 hsh
    obtain ⟨b1, b2⟩ := ih (2 * w) _ (by omega) hor
    have e : 2 * w * 2 ^ d = w * 2 ^ (d + 1) := by rw [pow_succ]; ring
    refine ⟨by simpa [rep, e] using b1, ?_⟩
    intro j
    change (rep d (2 * w) (Nat.lor v (Nat.shiftLeft v w))).testBit j = _
    rw [b2 j, e]
    congr 1
    have hmod : j % w = j % (2 * w) % w := (Nat.mod_mod_of_dvd j (Dvd.intro_left 2 rfl)).symm
    change (v ||| (v <<< w)).testBit (j % (2 * w)) = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, hmod]
    by_cases hlt : j % (2 * w) < w
    · rw [Nat.mod_eq_of_lt hlt]; simp [Nat.not_le.mpr hlt]
    · have hge : w ≤ j % (2 * w) := Nat.le_of_not_lt hlt
      have hsub : j % (2 * w) - w < w := by
        have := Nat.mod_lt j (by omega : 0 < 2 * w)
        omega
      have e2 : j % (2 * w) % w = j % (2 * w) - w := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
      rw [e2, Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hge))]
      simp [hge]

def swapMask (n A B : ℕ) : ℕ :=
  rep (n - A - 1) (2 ^ (A + 1)) (rep (A - B - 1) (2 ^ (B + 1))
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2 ^ B)) 1) (2 ^ B)))

theorem swapMask_bit {n A B : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) :
    (swapMask n A B).testBit j = (decide (j < 2 ^ n) && !j.testBit A && j.testBit B) := by
  let v0 := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2 ^ B)) 1) (2 ^ B)
  have v0e : v0 = (2 ^ (2 ^ B) - 1) * 2 ^ (2 ^ B) := by
    change ((1 <<< 2 ^ B) - 1) <<< 2 ^ B = _
    rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  have v0lt : v0 < 2 ^ (2 ^ (B + 1)) := by
    rw [v0e, pow_succ, pow_mul, sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)
  have v0bit (k : ℕ) (hk : k < 2 ^ (B + 1)) : v0.testBit k = decide (2 ^ B ≤ k) := by
    change ((((1 <<< 2 ^ B) - 1) <<< 2 ^ B)).testBit k = _
    rw [Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h : 2 ^ B ≤ k
    · have : k - 2 ^ B < 2 ^ B := by rw [pow_succ] at hk; omega
      simp [h, this]
    · simp [h]
  obtain ⟨i1, i2⟩ := rep_spec (A - B - 1) (2 ^ (B + 1)) v0 (Nat.two_pow_pos _) v0lt
  have eA : 2 ^ (B + 1) * 2 ^ (A - B - 1) = 2 ^ A := by rw [← pow_add]; congr 1; omega
  rw [eA] at i1
  have i1' : rep (A - B - 1) (2 ^ (B + 1)) v0 < 2 ^ (2 ^ (A + 1)) :=
    i1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨_, o2⟩ := rep_spec (n - A - 1) (2 ^ (A + 1)) _ (Nat.two_pow_pos _) i1'
  have eN : 2 ^ (A + 1) * 2 ^ (n - A - 1) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  change (rep (n - A - 1) (2 ^ (A + 1)) (rep (A - B - 1) (2 ^ (B + 1)) v0)).testBit j = _
  rw [o2, eN, i2, eA]
  have dv : 2 ^ (B + 1) ∣ 2 ^ (A + 1) := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ dv, v0bit _ (Nat.mod_lt _ (Nat.two_pow_pos _)), bit_mod_iff j A, bit_mod_iff j B]
  by_cases hlt : j % 2 ^ (A + 1) < 2 ^ A
  · simp [hlt, Nat.not_le.mpr hlt]
  · simp [hlt, Nat.le_of_not_lt hlt]

def dswap (S M x : ℕ) : ℕ :=
  let t := Nat.land (Nat.xor (Nat.shiftRight x S) x) M
  Nat.xor (Nat.xor x t) (Nat.shiftLeft t S)

theorem sw_ne {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    sw A B k = k + (2 ^ A - 2 ^ B) := by unfold sw; simp [ha, hb]

theorem partner {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    (k + (2 ^ A - 2 ^ B)).testBit A = true ∧ (k + (2 ^ A - 2 ^ B)).testBit B = false := by
  have h1 := sw_bit hBA k A
  have h2 := sw_bit hBA k B
  rw [sw_ne hBA ha hb] at h1 h2
  simp only [tau, if_true, hBA.ne, if_false] at h1 h2
  exact ⟨h1.trans hb, h2.trans ha⟩

theorem dswap_bit {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2 ^ (2 ^ n)) (j : ℕ) :
    (dswap (2 ^ A - 2 ^ B) (swapMask n A B) x).testBit j = x.testBit (sw A B j) := by
  have xb : ∀ k, 2 ^ n ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hk))
  have noPrev : ∀ k, 2 ^ A - 2 ^ B ≤ k → (k - (2 ^ A - 2 ^ B)).testBit A = false →
      (k - (2 ^ A - 2 ^ B)).testBit B = true → k.testBit A = true ∧ k.testBit B = false := by
    intro k hk ha hb
    have := partner hBA ha hb
    rwa [Nat.sub_add_cancel hk] at this
  have Mb := swapMask_bit hBA hA
  have ex : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  have ea : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  have er : ∀ a b : ℕ, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have el : ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  simp only [dswap, ex, ea, er, el, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Mb]
  cases hjA : j.testBit A <;> cases hjB : j.testBit B
  · have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2 ^ A - 2 ^ B) && ((x.testBit (2 ^ A - 2 ^ B + (j - (2 ^ A - 2 ^ B))) ^^ x.testBit (j - (2 ^ A - 2 ^ B))) &&
        (decide (j - (2 ^ A - 2 ^ B) < 2 ^ n) && !(j - (2 ^ A - 2 ^ B)).testBit A && (j - (2 ^ A - 2 ^ B)).testBit B))) = false := by
      by_cases hs : j ≥ 2 ^ A - 2 ^ B
      · cases h1 : (j - (2 ^ A - 2 ^ B)).testBit A <;> cases h2 : (j - (2 ^ A - 2 ^ B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]; simp
  · rw [sw_ne hBA hjA hjB]
    have z : (decide (j ≥ 2 ^ A - 2 ^ B) && ((x.testBit (2 ^ A - 2 ^ B + (j - (2 ^ A - 2 ^ B))) ^^ x.testBit (j - (2 ^ A - 2 ^ B))) &&
        (decide (j - (2 ^ A - 2 ^ B) < 2 ^ n) && !(j - (2 ^ A - 2 ^ B)).testBit A && (j - (2 ^ A - 2 ^ B)).testBit B))) = false := by
      by_cases hs : j ≥ 2 ^ A - 2 ^ B
      · cases h1 : (j - (2 ^ A - 2 ^ B)).testBit A <;> cases h2 : (j - (2 ^ A - 2 ^ B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]
    rw [Nat.add_comm (2 ^ A - 2 ^ B) j]
    by_cases hj : j < 2 ^ n
    · simp only [hj, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.xor_false]
      cases x.testBit j <;> simp
    · have h1 := xb j (Nat.le_of_not_lt hj)
      have h2 := xb (j + (2 ^ A - 2 ^ B)) ((Nat.le_of_not_lt hj).trans (Nat.le_add_right _ _))
      simp [hj, h1, h2]
  · have le : 2 ^ A ≤ j := Nat.ge_two_pow_of_testBit hjA
    have hs : 2 ^ A - 2 ^ B ≤ j := (Nat.sub_le _ _).trans le
    have e : sw A B j = j - (2 ^ A - 2 ^ B) := by unfold sw; simp [hjA, hjB]
    have k1 := sw_bit hBA j A
    have k2 := sw_bit hBA j B
    rw [e] at k1 k2
    simp only [tau, if_true, hBA.ne, if_false, hjA, hjB] at k1 k2
    rw [e, Nat.add_sub_cancel' hs, k1, k2]
    by_cases hk : j - (2 ^ A - 2 ^ B) < 2 ^ n
    · simp [hs, hk]
    · have h1 := xb j ((Nat.le_of_not_lt hk).trans (Nat.sub_le _ _))
      have h2 := xb (j - (2 ^ A - 2 ^ B)) (Nat.le_of_not_lt hk)
      simp [h1, h2]
  · have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2 ^ A - 2 ^ B) && ((x.testBit (2 ^ A - 2 ^ B + (j - (2 ^ A - 2 ^ B))) ^^ x.testBit (j - (2 ^ A - 2 ^ B))) &&
        (decide (j - (2 ^ A - 2 ^ B) < 2 ^ n) && !(j - (2 ^ A - 2 ^ B)).testBit A && (j - (2 ^ A - 2 ^ B)).testBit B))) = false := by
      by_cases hs : j ≥ 2 ^ A - 2 ^ B
      · cases h1 : (j - (2 ^ A - 2 ^ B)).testBit A <;> cases h2 : (j - (2 ^ A - 2 ^ B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjB] at this; simp at this
      · simp [hs]
    rw [z]; simp

def swapAB (n A B x : ℕ) : ℕ := dswap (2 ^ A - 2 ^ B) (swapMask n A B) x

theorem sw_high {A B n : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) (hj : 2 ^ n ≤ j) : 2 ^ n ≤ sw A B j := by
  by_contra hc
  have small := Nat.lt_of_not_le hc
  have : j < 2 ^ n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have e := sw_bit hBA j i
    have t : tau A B i = i := by unfold tau; simp [show i ≠ A by omega, show i ≠ B by omega]
    rw [t] at e
    rw [← e]
    exact Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) hi))
  omega

theorem swapAB_spec {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2 ^ (2 ^ n)) :
    swapAB n A B x < 2 ^ (2 ^ n) ∧ ∀ j, (swapAB n A B x).testBit j = x.testBit (sw A B j) := by
  refine ⟨?_, dswap_bit hBA hA hx⟩
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [swapAB, dswap_bit hBA hA hx]
  exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (sw_high hBA hA j hj)))

def applySwaps (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | p :: L, x => applySwaps n L (swapAB n p.1 p.2 x)

def perm : List (ℕ × ℕ) → ℕ → ℕ
  | [], j => j
  | p :: L, j => sw p.1 p.2 (perm L j)

def rho : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | p :: L, i => rho L (tau p.1 p.2 i)

def ValidL (n : ℕ) (L : List (ℕ × ℕ)) : Prop := ∀ p ∈ L, p.2 < p.1 ∧ p.1 < n

theorem perm_bit (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (j i : ℕ) :
    (perm L j).testBit i = j.testBit (rho L i) := by
  induction L generalizing i with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [perm, rho]
    rw [sw_bit hp.1, ih hL']

theorem apply_spec (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (x : ℕ) (hx : x < 2 ^ (2 ^ n)) :
    applySwaps n L x < 2 ^ (2 ^ n) ∧ ∀ j, (applySwaps n L x).testBit j = x.testBit (perm L j) := by
  induction L generalizing x with
  | nil => exact ⟨hx, fun j => rfl⟩
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨b1, b2⟩ := swapAB_spec hp.1 hp.2 hx
    obtain ⟨c1, c2⟩ := ih hL' _ b1
    refine ⟨c1, fun j => ?_⟩
    simp only [applySwaps, perm]
    rw [c2, b2]

theorem rho_high (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (i : ℕ) (hi : n ≤ i) : rho L i = i := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [rho]
    have t : tau p.1 p.2 i = i := by unfold tau; simp [show i ≠ p.1 by omega, show i ≠ p.2 by omega]
    rw [t, ih hL']

def tgtK (k bm i : ℕ) : ℕ :=
  if i < 3 then i else if i < 3 + k then i + bm else i - k

theorem bits3 (u b r W k : ℕ) (hu : u < 8) (hb : b < 2 ^ W) :
    (2 ^ 3 * (b + 2 ^ W * r) + u).testBit k =
      if k < 3 then u.testBit k else if k - 3 < W then b.testBit (k - 3) else r.testBit (k - 3 - W) := by
  rw [Nat.testBit_two_pow_mul_add _ (by simpa using hu)]
  by_cases h1 : k < 3
  · simp [h1]
  · simp only [h1, if_false]
    rw [Nat.add_comm b, Nat.testBit_two_pow_mul_add _ hb]

theorem transposeK_eq (k bm : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL (3 + k + bm) L)
    (hr : ∀ i < 3 + k + bm, rho L i = tgtK k bm i) (f : ℕ → ℕ → ℕ) (hf : ∀ b r, f b r < 256) :
    applySwaps (3 + k + bm) L (packed (8 * 2 ^ k) (2 ^ bm) (fun b => packed 8 (2 ^ k) (f b))) =
      packed (2 ^ (3 + bm)) (2 ^ k) (fun r => packed 8 (2 ^ bm) (fun b => f b r)) := by
  have f8 : ∀ b r, f b r < 2 ^ 8 := fun b r => hf b r
  have gfit : Fits (8 * 2 ^ k) (2 ^ bm) (fun b => packed 8 (2 ^ k) (f b)) := fun b _ => by
    rw [pow_mul]
    exact Ap2PowWords.word_bound (2 ^ 8) (2 ^ k) _ (by decide) (fun r _ => f8 b r)
  have e1 : (8 * 2 ^ k) * 2 ^ bm = 2 ^ (3 + k + bm) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]
  have e2 : 8 * 2 ^ bm = 2 ^ (3 + bm) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  have e3 : 2 ^ (3 + bm) * 2 ^ k = 2 ^ (3 + k + bm) := by
    rw [← pow_add]; congr 1; omega
  have Ylt : packed (8 * 2 ^ k) (2 ^ bm) (fun b => packed 8 (2 ^ k) (f b)) < 2 ^ (2 ^ (3 + k + bm)) := by
    rw [← e1]; exact packed_lt _ _ _ gfit
  have rfit : Fits (2 ^ (3 + bm)) (2 ^ k) (fun r => packed 8 (2 ^ bm) (fun b => f b r)) := by
    intro r _
    rw [← e2]; exact packed_lt _ _ _ (fun b _ => f8 b r)
  have Rlt : packed (2 ^ (3 + bm)) (2 ^ k) (fun r => packed 8 (2 ^ bm) (fun b => f b r)) < 2 ^ (2 ^ (3 + k + bm)) := by
    rw [← e3]; exact packed_lt _ _ _ rfit
  obtain ⟨Alt, Abit⟩ := apply_spec (3 + k + bm) L hL _ Ylt
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2 ^ (3 + k + bm)
  · rw [Abit]
    have hpbm : (0 : ℕ) < 2 ^ bm := Nat.two_pow_pos _
    let u := j % 8
    let b := j / 8 % 2 ^ bm
    let r := j / 2 ^ (3 + bm)
    have hu : u < 8 := Nat.mod_lt _ (by decide)
    have hb : b < 2 ^ bm := Nat.mod_lt _ hpbm
    have hrl : r < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [Nat.mul_comm, e3]; exact hj
    have jdec : j = 2 ^ 3 * (b + 2 ^ bm * r) + u := by
      have a1 := Nat.div_add_mod j 8
      have a2 := Nat.div_add_mod (j / 8) (2 ^ bm)
      have a3 : j / 8 / 2 ^ bm = r := by rw [Nat.div_div_eq_div_mul, e2]
      rw [a3] at a2
      change j = 8 * (j / 8 % 2 ^ bm + 2 ^ bm * r) + j % 8
      omega
    have hperm : perm L j = 2 ^ 3 * (r + 2 ^ k * b) + u := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [perm_bit (3 + k + bm) L hL, bits3 u r b k i hu hrl]
      conv_lhs => rw [jdec]
      by_cases hi : i < 3 + k + bm
      · rw [hr i hi, bits3 u b r bm _ hu hb]
        unfold tgtK
        by_cases h1 : i < 3
        · simp [h1]
        · by_cases h2 : i < 3 + k
          · have h2a : ¬ i + bm < 3 := by omega
            have h2b : ¬ i + bm - 3 < bm := by omega
            have hL2 : i - 3 < k := by omega
            simp only [h1, h2, h2a, h2b, hL2, if_true, if_false]
            rw [show i + bm - 3 - bm = i - 3 by omega]
          · have h3a : ¬ i - k < 3 := by omega
            have h3b : i - k - 3 < bm := by omega
            have hL2 : ¬ i - 3 < k := by omega
            simp only [h1, h2, h3a, h3b, hL2, if_true, if_false]
            rw [show i - k - 3 = i - 3 - k by omega]
      · rw [rho_high (3 + k + bm) L hL i (by omega), bits3 u b r bm _ hu hb]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [Nat.testBit_lt_two_pow (hrl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hT : 2 ^ 3 * (r + 2 ^ k * b) + u = (8 * 2 ^ k) * b + (8 * r + u) := by ring
    rw [hperm, hT, bit_packed (by positivity) _ gfit]
    have q1 : ((8 * 2 ^ k) * b + (8 * r + u)) / (8 * 2 ^ k) = b := by
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have q2 : ((8 * 2 ^ k) * b + (8 * r + u)) % (8 * 2 ^ k) = 8 * r + u := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [q1, q2, bit_packed (by decide) _ (fun r _ => f8 b r)]
    have q3 : (8 * r + u) / 8 = r := by omega
    have q4 : (8 * r + u) % 8 = u := by omega
    rw [q3, q4, bit_packed (Nat.two_pow_pos _) _ rfit]
    have q5 : j / 2 ^ (3 + bm) = r := rfl
    have q6 : j % 2 ^ (3 + bm) = 8 * b + u := by
      rw [← e2]
      have h1 : 8 * b + u < 8 * 2 ^ bm := by omega
      rw [show j = (8 * b + u) + (8 * 2 ^ bm) * r by rw [jdec]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    rw [q5, q6, bit_packed (by decide) _ (fun b _ => f8 b r)]
    have q7 : (8 * b + u) / 8 = b := by omega
    have q8 : (8 * b + u) % 8 = u := by omega
    rw [q7, q8]
    simp [hrl, hb]
  · have hj' : 2 ^ (3 + k + bm) ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (Alt.trans_le (Nat.pow_le_pow_right (by decide) hj')),
      Nat.testBit_lt_two_pow (Rlt.trans_le (Nat.pow_le_pow_right (by decide) hj'))]

end Ap2PowHistSwap

namespace Ap2PowHistTile
open Finset Ap2PowMomentLaw Ap2PowHistLanes Ap2PowWords Ap2PowTilesChecked Ap2PowEdges Ap2PowLogShort
open Ap2PowBinTransfer Ap2PowBinRows

abbrev bound : ℕ := 500000000
def e (j : ℕ) := min bound (Ap2PowTiles.edge j - 1)
def rangeTile (t : ℕ) := 29580 ≤ t ∧ t ≤ 164086

private theorem in_range_sieve {j : ℕ} (hlo : 15144960 ≤ j) (hj : j ≤ 84013567) :
    29580 ≤ j / Ap2PowTiles.tileSize ∧ j / Ap2PowTiles.tileSize < 164089 := by
  have b1 : 29580 ≤ j / Ap2PowTiles.tileSize := by
    have : 29580 * Ap2PowTiles.tileSize ≤ j := by change 29580 * 512 ≤ j; omega
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact this)
  have b2 : j / Ap2PowTiles.tileSize < 164089 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    change j < 164089 * 512; omega
  exact ⟨b1, b2⟩

theorem topBin : 84013567 ≤ logBinMax (2 ^ 29) := by
  have h1 : 29580 ≤ 84013567 / Ap2PowTiles.tileSize := by decide
  have h2 : 84013567 / Ap2PowTiles.tileSize < 164089 := by decide
  rw [← sieve_edge_le_index h1 h2 (by decide : 0 < 2 ^ 29)]
  decide +kernel

theorem edge_small {j : ℕ} (hlo : 15144960 ≤ j) (hj : j ≤ 84013567) :
    Ap2PowTiles.edge j ≤ 2 ^ 29 := by
  obtain ⟨b1, b2⟩ := in_range_sieve hlo hj
  exact (sieve_edge_le_index b1 b2 (by decide : 0 < 2 ^ 29)).mpr (hj.trans topBin)

theorem edge_big {j : ℕ} (hlo : 15144960 ≤ j) (hj : j ≤ 84013567) :
    1 < Ap2PowTiles.edge j := by
  obtain ⟨b1, b2⟩ := in_range_sieve hlo hj
  apply Nat.lt_of_not_ge
  intro small
  have below := (sieve_edge_le_index b1 b2 (by decide : 0 < 1)).mp small
  simp [logBinMax, logBin] at below; omega

def packedEnds (s : ℕ) :=
  let m := ones 288 512
  (((Ap2PowTiles.lower * s + ((1 <<< 224) - 1) * m) >>> 224) &&& (((1 <<< 48) - 1) * m))

theorem packedEnds_eq (s : ℕ) : packedEnds s = Ap2PowTiles.packed Ap2PowTiles.lower s := by
  simp only [packedEnds, Ap2PowTiles.packed, Ap2PowTiles.roundInput, Ap2PowTiles.outputMask,
    Ap2PowTiles.rep, ones, Nat.one_shiftLeft, Ap2PowTiles.tileSize]

def boundsWord32 (t : ℕ) := compact 9 288 32 (packedEnds (Ap2PowTiles.seedAt t).1)

theorem bounds32_eq {t : ℕ} (ht : rangeTile t) :
    boundsWord32 t = packed 32 512 (fun i => Ap2PowTiles.edge (512 * t + i)) := by
  unfold rangeTile at ht
  have pass : Ap2PowTiles.passes t = true :=
    sieve_tiles_ok t ht.1 (by omega)
  change (decide ((Ap2PowTiles.seedAt t).2 ≤ 2 ^ 158) && _) = true at pass
  have seedCap := of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1
  have ord : (Ap2PowTiles.seedAt t).1 ≤ (Ap2PowTiles.seedAt t).2 := Ap2PowTiles.ordered (Ap2PowSeeds.seed_covers t)
  have upper (i : ℕ) (hi : i < 512) :=
    (Ap2PowTiles.ordered (atIndex_covers i)).trans (Ap2PowTiles.micro_upper hi)
  have small (i : ℕ) (hi : i < 512) : Ap2PowTiles.edge (512 * t + i) < 2 ^ 32 :=
    (edge_small (by have := ht.1; omega) (by have := ht.2; omega)).trans_lt (by decide)
  have lanes : Ap2PowTiles.packed Ap2PowTiles.lower (Ap2PowTiles.seedAt t).1 =
      packed 288 512 (fun i => Ap2PowTiles.edge (512 * t + i)) := by
    apply extWord (by decide)
    · unfold Ap2PowTiles.packed
      have hmul : (2 ^ 48 - 1) * Ap2PowTiles.rep ≤ (2 ^ 288 - 1) * Ap2PowTiles.rep :=
        Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by decide : 48 ≤ 288)) 1)
      have hdiv : (2 ^ 288 - 1) * Ap2PowTiles.rep ≤ 2 ^ (288 * 512) - 1 := by
        rw [Nat.mul_comm, Ap2PowTiles.rep, Ap2PowTiles.tileSize]; exact Nat.div_mul_le_self _ _
      have hpow : 2 ^ (288 * 512) - 1 < (2 ^ 288) ^ 512 := by
        rw [← pow_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
      exact Nat.and_le_right.trans_lt (hmul.trans_lt (hdiv.trans_lt hpow))
    · intro i hi; exact (edge_small (by have := ht.1; omega) (by have := ht.2; omega)).trans_lt (by decide)
    · intro i hi
      rw [Ap2PowTiles.packed_at (fun k => (atIndex k).1) Ap2PowTiles.lower_spec (ord.trans seedCap) upper hi]
      unfold Ap2PowTiles.edge
      rw [Nat.mul_add_div (by decide : 0 < 512), Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hi]
  rw [boundsWord32, packedEnds_eq]
  exact (congrArg (compact 9 288 32) lanes).trans
    (compact_eq 9 288 32 (by decide) (by decide) _ small)

def clip32 (n x : ℕ) :=
  let v := x - ones 32 n
  let biased := v + ones 32 n * (2 ^ 30 - 1 - bound)
  select 32 n v (ones 32 n * bound) (slice 32 n 30 1 biased)

theorem clip32_eq {n : ℕ} (f : ℕ → ℕ) (fit : ∀ i < n, f i ≤ 2 ^ 29) (pos : ∀ i < n, 0 < f i) :
    clip32 n (packed 32 n f) = packed 32 n (fun i => min bound (f i - 1)) := by
  let g := fun i => f i - 1
  let y := fun i => g i + (2 ^ 30 - 1 - bound)
  have small (i : ℕ) (hi : i < n) : g i < 2 ^ 30 := by
    have h1 := fit i hi; have h2 := pos i hi; show f i - 1 < 2 ^ 30; omega
  have yfit (i : ℕ) (hi : i < n) : y i < 2 ^ 32 :=
    (Nat.add_le_add_right (small i hi).le _).trans_lt (by decide)
  have fl (i : ℕ) (hi : i < n) : (y i >>> 30) % 2 ^ 1 = if g i ≤ bound then 0 else 1 := by
    have h := small i hi
    simp only [y, Nat.shiftRight_eq_div_pow]
    split_ifs with v <;> norm_num [bound] at * <;> omega
  have flag (i : ℕ) (hi : i < n) : (y i >>> 30) % 2 ^ 1 = 0 ∨ (y i >>> 30) % 2 ^ 1 = 1 := by
    rw [fl i hi]; split <;> simp
  have fpos : ∀ i < n, 1 ≤ f i := fun i hi => pos i hi
  have off : packed 32 n f - ones 32 n = packed 32 n g := by
    rw [ones_eq 32 n (by decide), pack_sub _ _ _ _ fpos]
  rw [clip32, off, constant_eq 32 n bound (by decide), constant_eq 32 n (2 ^ 30 - 1 - bound) (by decide), pack_add]
  rw [slice_eq (by decide) 30 1 y yfit (by decide), select_eq (by decide) g (fun _ => bound) _
    (fun i hi => (small i hi).trans (by decide)) (fun _ _ => (by decide : bound < 2 ^ 32)) flag]
  apply Finset.sum_congr rfl
  intro i hi
  have h := fl i (Finset.mem_range.mp hi)
  change (if ((y i >>> 30) % 2 ^ 1) = 0 then g i else bound) * _ = min bound (g i) * _
  rw [h]
  by_cases low : g i ≤ bound
  · rw [if_pos low, if_pos rfl, min_eq_right low]
  · rw [if_neg low, if_neg (by decide : ¬ (1 : ℕ) = 0), min_eq_left (le_of_not_ge low)]

def ends32 (t : ℕ) := clip32 512 (boundsWord32 t)

theorem ends32_eq {t : ℕ} (ht : rangeTile t) :
    ends32 t = packed 32 512 (fun i => e (512 * t + i)) := by
  rw [ends32, bounds32_eq ht]
  exact clip32_eq _ (fun i hi => edge_small (by have := ht.1; omega) (by have := ht.2; omega))
    (fun i hi => (edge_big (by have := ht.1; omega) (by have := ht.2; omega)).trans' (by decide))

def startEdge (t : ℕ) := min bound ((((Ap2PowTiles.seedAt t).1 * scale + (1 <<< 224) - 1) >>> 224) - 1)

theorem atIndex_zero : atIndex 0 = Ap2PowEdges.one := by
  rw [atIndex, if_pos rfl]

theorem startEdge_eq (t : ℕ) : startEdge t = e (512 * t) := by
  have h1 : Ap2PowTiles.edge (512 * t) =
      ((Ap2PowTiles.seedAt t).1 * scale + (1 <<< 224) - 1) >>> 224 := by
    unfold Ap2PowTiles.edge Ap2PowTiles.ceilProd
    have d1 : 512 * t / Ap2PowTiles.tileSize = t := by change 512 * t / 512 = t; omega
    have d2 : 512 * t % Ap2PowTiles.tileSize = 0 := by change 512 * t % 512 = 0; omega
    rw [d1, d2, atIndex_zero, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft,
      Nat.add_sub_assoc Nat.one_le_two_pow]
    rfl
  unfold startEdge e
  rw [h1]

-- division-free ones via binary doubling for byte sieve
def onesBin : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | bits + 1, w, n =>
    let q := n / 2
    let h := onesBin bits w q
    let dbl := h + (h <<< (w * q))
    if n % 2 = 0 then dbl else 1 + (dbl <<< w)

theorem onesBin_eq (bits w n : ℕ) (hn : n < 2 ^ bits) :
    onesBin bits w n = packed w n (fun _ => 1) := by
  induction bits generalizing n with
  | zero =>
    have hz : n = 0 := by omega
    subst hz; simp [onesBin, packed, word]
  | succ bits ih =>
    have hq : n / 2 < 2 ^ bits := by
      have : 2 ^ (bits + 1) = 2 * 2 ^ bits := pow_succ' 2 bits
      omega
    have ihq := ih (n / 2) hq
    rw [onesBin]
    rw [ihq, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ (n / 2))]
    have hdbl : packed w (n / 2) (fun _ => 1) + (2 ^ w) ^ (n / 2) * packed w (n / 2) (fun _ => 1) =
        packed w (2 * (n / 2)) (fun _ => 1) := by
      rw [show 2 * (n / 2) = n / 2 + n / 2 by omega]
      exact (Ap2PowWords.split (2 ^ w) (n / 2) (n / 2) (fun _ => 1)).symm
    rw [hdbl]
    by_cases he : n % 2 = 0
    · rw [if_pos he]; exact congrArg (fun m => packed w m (fun _ => 1)) (by omega)
    · rw [if_neg he, Nat.shiftLeft_eq]
      have h1 : (1 : ℕ) = word (2 ^ w) 1 (fun _ => 1) := by simp [word]
      have hsp := Ap2PowWords.split (2 ^ w) 1 (2 * (n / 2)) (fun _ => 1)
      have hnn : n = 1 + 2 * (n / 2) := by omega
      calc 1 + packed w (2 * (n / 2)) (fun _ => 1) * 2 ^ w
          = word (2 ^ w) 1 (fun _ => 1) + (2 ^ w) ^ 1 * packed w (2 * (n / 2)) (fun _ => 1) := by
            rw [← h1, pow_one, Nat.mul_comm]
        _ = packed w (1 + 2 * (n / 2)) (fun _ => 1) := hsp.symm
        _ = packed w n (fun _ => 1) := by rw [← hnn]

def onesHist (w n : ℕ) : ℕ := onesBin (Nat.log2 n + 1) w n

theorem onesHist_eq {w n : ℕ} (hw : 0 < w) : onesHist w n = ones w n := by
  have hn : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  rw [onesHist, onesBin_eq (Nat.log2 n + 1) w n hn, ← ones_eq w n hw]

-- byte sieve of 31-rough integers
def strike (start size p : ℕ) :=
  onesHist (8 * p) ((size + p - 1) / p) <<< (8 * ((p - start % p) % p))

def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def sieved (start size : ℕ) :=
  let allBytes := onesHist 8 size
  let hit := ps.foldl (fun acc p => acc ||| strike start size p) 0
  allBytes ^^^ (allBytes &&& hit)

theorem phase_iff {start p i : ℕ} (hp : 0 < p) :
    (let phase := (p - start % p) % p
     phase ≤ i ∧ (i - phase) % p = 0) ↔ (start + i) % p = 0 := by
  let s := start % p
  have hs : s < p := Nat.mod_lt _ hp
  have startmod : (start + i) % p = (s + i) % p := (Nat.mod_add_mod ..).symm
  rw [startmod]
  by_cases sz : s = 0
  · change ((p - s) % p ≤ i ∧ (i - (p - s) % p) % p = 0) ↔ (s + i) % p = 0
    simp [sz]
  · have sp : p - s < p := by omega
    change ((p - s) % p ≤ i ∧ (i - (p - s) % p) % p = 0) ↔ (s + i) % p = 0
    rw [Nat.mod_eq_of_lt sp]
    by_cases enough : p - s ≤ i
    · rw [and_iff_right enough, show s + i = (i - (p - s)) + p by omega, Nat.add_mod_right]
    · have sumlt : s + i < p := by omega
      rw [Nat.mod_eq_of_lt sumlt]; omega

theorem bit_strike {start size p i : ℕ} (hp : 0 < p) (hi : i < size) :
    (strike start size p).testBit (8 * i) = decide ((start + i) % p = 0) := by
  let phase := (p - start % p) % p
  have small : (i - phase) / p < (size + p - 1) / p := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h := Nat.mod_add_div (size + p - 1) p
    have hr := Nat.mod_lt (size + p - 1) hp
    rw [Nat.mul_comm p] at h
    omega
  have equivalence := phase_iff (start := start) (i := i) hp
  simp only [strike, onesHist_eq (by omega : 0 < 8 * p), Nat.testBit_shiftLeft, bit_ones (by omega : 0 < 8 * p),
    ← Nat.mul_sub, Nat.mul_div_mul_left _ _ (by decide : 0 < 8), Nat.mul_mod_mul_left]
  change (decide (8 * phase ≤ 8 * i) && decide ((i - phase) / p < (size + p - 1) / p ∧ 8 * ((i - phase) % p) = 0)) =
    decide ((start + i) % p = 0)
  simp only [small, true_and, (show (8 * phase ≤ 8 * i) ↔ phase ≤ i by omega), Nat.mul_eq_zero,
    show (8 : ℕ) ≠ 0 by decide, false_or, ← Bool.decide_and]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using equivalence

private theorem folded_hit (l : List ℕ) (good : ∀ p ∈ l, 0 < p) (acc start size i : ℕ) (hi : i < size) :
    (l.foldl (fun x p => x ||| strike start size p) acc).testBit (8 * i) =
      (acc.testBit (8 * i) || l.any (fun p => decide ((start + i) % p = 0))) := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, List.any_cons, ih (fun r h => good r (List.mem_cons_of_mem _ h)),
      Nat.testBit_or, bit_strike (good p List.mem_cons_self) hi, Bool.or_assoc]

private theorem cop_of_primes (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) (m : ℕ) :
    m.Coprime l.prod ↔ ∀ p ∈ l, m % p ≠ 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons, Nat.coprime_mul_iff_right, Nat.coprime_comm (n := m) (m := p),
      (pr p List.mem_cons_self).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
      ih (fun r h => pr r (List.mem_cons_of_mem p h))]
    simp only [List.forall_mem_cons]

def countBit (start i : ℕ) : ℕ := if (start + i).Coprime wheel then 1 else 0

theorem sieved_eq (start size : ℕ) : sieved start size = packed 8 size (countBit start) := by
  have primes : ∀ p ∈ ps, Nat.Prime p := by
    intro p hp
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have product : ps.prod = wheel := by decide
  have fit : Fits 8 size (countBit start) := fun i _ => by unfold countBit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_packed (by decide) _ fit]
  unfold sieved
  rw [Nat.testBit_xor, Nat.testBit_and, onesHist_eq (by decide : 0 < 8), bit_ones (by decide)]
  by_cases live : j / 8 < size
  · by_cases atBit : j % 8 = 0
    · let i := j / 8
      have mul : 8 * i = j := by have h := Nat.div_add_mod j 8; omega
      have hit := folded_hit ps (fun p h => (primes p h).pos) 0 start size i live
      rw [mul] at hit
      have cop := cop_of_primes ps primes (start + i)
      rw [product] at cop
      have test : ps.any (fun p => decide ((start + i) % p = 0)) = !decide ((start + i).Coprime wheel) := by
        cases val : ps.any (fun p => decide ((start + i) % p = 0)) <;>
          simp [List.any_eq_false, List.any_eq_true, cop] at val ⊢ <;> tauto
      rw [test] at hit
      simp [live, atBit, hit, countBit, Nat.testBit_zero, i]
      split_ifs with hc <;> simp [hc] <;> assumption
    · have zero : (countBit start (j / 8)).testBit (j % 8) = false := by
        apply Nat.testBit_lt_two_pow
        have small : countBit start (j / 8) ≤ 1 := by unfold countBit; split <;> decide
        exact small.trans_lt (Nat.one_lt_two_pow_iff.mpr atBit)
      simp [live, atBit, zero]
  · simp [live]

theorem sieve_split (start l h : ℕ) :
    let s := sieved start (l + h)
    s % (1 <<< (8 * l)) = sieved start l ∧
    s >>> (8 * l) = sieved (start + l) h := by
  have fit : Fits 8 l (countBit start) := fun i _ => by unfold countBit; split <;> decide
  have H := splitWord 8 l h _ fit
  have shift : (fun j => countBit start (l + j)) = countBit (start + l) := by
    funext j; simp only [countBit, Nat.add_assoc]
  simpa only [sieved_eq, shift] using H

-- residue fold of one bin
def foldCell (q start z : ℕ) :=
  (z <<< (8 * (start % q))) % ((1 <<< (8 * q)) - 1)

def active (start size : ℕ) := (range size).filter fun i => (start + i).Coprime wheel

def cellCount (q start size a : ℕ) :=
  ((active start size).filter fun i => (start + i) % q = a).card

theorem count_cap_le {B q start size a : ℕ} (hq : 0 < q) (hs : size ≤ B * q) :
    cellCount q start size a ≤ B := by
  let S := (active start size).filter (fun i => (start + i) % q = a)
  have inside {i : ℕ} (hi : i ∈ S) : i < size ∧ (start + i) % q = a :=
    ⟨mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have card : S.card ≤ (range B).card := by
    apply card_le_card_of_injOn (fun i => i / q)
    · intro i hi
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      exact (inside hi).1.trans_le (hs.trans_eq (by ring))
    · intro x hx y hy hqxy
      have modSum : start + x ≡ start + y [MOD q] := (inside hx).2.trans (inside hy).2.symm
      have rem : x % q = y % q := Nat.ModEq.add_left_cancel' start modSum
      have xe := Nat.div_add_mod x q
      have ye := Nat.div_add_mod y q
      change x / q = y / q at hqxy
      rw [hqxy, rem] at xe
      exact xe.symm.trans ye
  change S.card ≤ B
  simpa only [card_range] using card

theorem count_cap {q start size a : ℕ} (hq : 0 < q) (hs : size ≤ 200 * q) :
    cellCount q start size a ≤ 200 :=
  count_cap_le hq hs

private theorem pow_wrap (q u : ℕ) :
    256 ^ u ≡ 256 ^ (u % q) [MOD 256 ^ q - 1] := by
  have modbase : 256 ^ q ≡ 1 [MOD 256 ^ q - 1] := Nat.modEq_sub (show 1 ≤ 256 ^ q from Nat.one_le_pow _ _ (by decide))
  have power := (modbase.pow (u / q)).mul_left (256 ^ (u % q))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at power
  exact power

theorem fold_eq {q start size : ℕ} (hq : 0 < q) (hs : size ≤ 200 * q) :
    foldCell q start (sieved start size) = packed 8 q (cellCount q start size) := by
  let modulus := 256 ^ q - 1
  let r := fun i => (start + i) % q
  let S := active start size
  have lift : (sieved start size) <<< (8 * (start % q)) =
      ∑ i ∈ S, (256 : ℕ) ^ (i + start % q) := by
    rw [sieved_eq, Nat.shiftLeft_eq, Nat.pow_mul]
    change (∑ i ∈ range size, countBit start i * 256 ^ i) * 256 ^ (start % q) = _
    rw [sum_mul]
    unfold S active
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases h : (start + i).Coprime wheel <;> simp [countBit, h, pow_add]
  have per (i : ℕ) : (i + start % q) % q = r i := by
    unfold r; rw [Nat.add_comm i, Nat.mod_add_mod]
  have reduce : (∑ i ∈ S, (256 : ℕ) ^ (i + start % q)) ≡ ∑ i ∈ S, 256 ^ (r i) [MOD modulus] :=
    Nat.ModEq.sum fun i _ => by simpa only [per i] using pow_wrap q (i + start % q)
  have organize : (∑ i ∈ S, (256 : ℕ) ^ (r i)) = packed 8 q (cellCount q start size) := by
    rw [← sum_fiberwise_of_maps_to' (t := range q) (fun i (_ : i ∈ S) => mem_range.mpr (Nat.mod_lt (start + i) hq)) (fun j => (256 : ℕ) ^ j)]
    simp only [Finset.sum_const, smul_eq_mul]
    rfl
  have cap (a : ℕ) : cellCount q start size a ≤ 200 := count_cap hq hs
  have low : packed 8 q (cellCount q start size) < modulus := by
    let f := cellCount q start size
    have fit : Fits 8 q (fun a => f a + if a = 0 then 1 else 0) := by
      intro a _; have h := cap a; change cellCount q start size a + _ < 256; split <;> omega
    have upper := word_bound (2 ^ 8) q _ (by decide) fit
    change packed 8 q (fun a => f a + if a = 0 then 1 else 0) < (2 ^ 8) ^ q at upper
    rw [← pack_add 8 q f (fun a => if a = 0 then 1 else 0)] at upper
    have one : packed 8 q (fun a => if a = 0 then 1 else 0) = 1 := by
      simp [packed, word, ite_mul, mem_range.mpr hq]
    rw [one] at upper
    change packed 8 q f + 1 < 256 ^ q at upper
    change packed 8 q f < 256 ^ q - 1
    omega
  unfold foldCell
  rw [lift, Nat.one_shiftLeft, Nat.pow_mul]
  change (∑ i ∈ S, 256 ^ (i + start % q)) % modulus = _
  rw [reduce, organize, Nat.mod_eq_of_lt low]

theorem mono {j k : ℕ} (hlo : 15144960 ≤ j) (order : j ≤ k) (hi : k ≤ 84013567) : e j ≤ e k := by
  have p := (edge_big (hlo.trans order) hi).le.trans' (by decide : 0 < 1)
  obtain ⟨k1, k2⟩ := in_range_sieve (hlo.trans order) hi
  obtain ⟨j1, j2⟩ := in_range_sieve hlo (order.trans hi)
  have ek := (sieve_edge_le_index k1 k2 p).mp (le_rfl (a := Ap2PowTiles.edge k))
  exact min_le_min_left _ (Nat.sub_le_sub_right ((sieve_edge_le_index j1 j2 p).mpr (order.trans ek)) 1)

private theorem stepLog {x : ℕ} (xp : 0 < x) (xc : x ≤ bound) :
    logBinMax x + 1 ≤ logBinMax (x + 120) := by
  have expBound : Real.exp (1 / 4194304) ≤ 1 + 1 / 4194000 := by
    have hu := unit_covers.2
    norm_num only [unit, scale, unitLo, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, Prod.snd] at hu
    linarith only [hu]
  have xr : (0 : ℝ) < x := by exact_mod_cast xp
  have top : (x : ℝ) ≤ bound := by exact_mod_cast xc
  have lift : (x : ℝ) * Real.exp (1 / 4194304) ≤ x + 120 := by
    have hmul := mul_le_mul_of_nonneg_left expBound xr.le
    have hbnd : (x : ℝ) * (1 + 1 / 4194000) ≤ (x : ℝ) + 120 := by
      dsimp [bound] at top
      linarith only [top]
    exact hmul.trans hbnd
  have logUpper := Real.log_le_log (mul_pos xr (Real.exp_pos _)) lift
  rw [Real.log_mul xr.ne' (Real.exp_pos _).ne', Real.log_exp] at logUpper
  have nonneg : 0 ≤ (4194304 : ℝ) * Real.log x :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast xp))
  have floor := Nat.floor_le nonneg
  unfold logBinMax logBin
  apply Nat.le_floor
  push_cast
  linarith only [floor, logUpper]

theorem gap {j : ℕ} (hlo : 15144960 ≤ j) (hi : j + 1 ≤ 84013567) : e (j + 1) - e j ≤ 120 := by
  by_cases h : Ap2PowTiles.edge j ≤ bound
  · have p := (edge_big hlo (by omega)).le.trans' (by decide : 0 < 1)
    obtain ⟨j1, j2⟩ := in_range_sieve hlo (by omega : j ≤ 84013567)
    obtain ⟨k1, k2⟩ := in_range_sieve (by omega : 15144960 ≤ j + 1) hi
    have a := (sieve_edge_le_index j1 j2 p).mp (le_rfl (a := Ap2PowTiles.edge j))
    have b := (sieve_edge_le_index k1 k2 (by omega : 0 < Ap2PowTiles.edge j + 120)).mpr
      ((Nat.succ_le_succ a).trans (stepLog p h))
    unfold e bound at *
    omega
  · have equal : e j = bound := min_eq_left (by change bound ≤ Ap2PowTiles.edge j - 1; omega)
    rw [equal]
    have le : e (j + 1) ≤ bound := min_le_left ..
    omega

-- Single-pass binary recursion specification (32-bit ends) + fast per-modulus evaluators
def halveQ (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | d, s, e, z =>
    if hlt : d ≤ k then foldCell (4 * 2 ^ k) s z
    else
      let d' := d - 1
      let n := 1 <<< d'
      let upperEnds := e >>> (32 * n)
      let mid := (upperEnds % (1 <<< 32)) + 1
      let bits := 8 * (mid - s)
      let lower := halveQ k d' s (e % (1 <<< (32 * n))) (z % (1 <<< bits))
      let upper := halveQ k d' mid upperEnds (z >>> bits)
      lower + (upper <<< (32 * n))

theorem halveQ_zero (k d s e : ℕ) : halveQ k d s e 0 = 0 := by
  induction d generalizing s e with
  | zero => simp [halveQ, foldCell]
  | succ d ih =>
    rw [halveQ]
    split_ifs with hlt
    · simp [foldCell]
    · simp [Nat.zero_mod, Nat.zero_shiftRight, ih]

def blockRowQ (q : ℕ) (step : ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  packed 8 q (cellCount q (a (step * i) + 1) (a (step * (i + 1)) - a (step * i)))

theorem halveQ_eq (k : ℕ) (hk : k ≤ 4) : ∀ d ≥ k, ∀ (a : ℕ → ℕ),
    Fits 32 (2 ^ d) a →
    (∀ i j, i ≤ j → j ≤ 2 ^ d → a i ≤ a j) →
    (∀ i < 2 ^ d, a (i + 1) - a i ≤ 120) →
    halveQ k d (a 0 + 1) (packed 32 (2 ^ d) a) (sieved (a 0 + 1) (a (2 ^ d) - a 0)) =
      packed (8 * (4 * 2 ^ k)) (2 ^ (d - k)) (blockRowQ (4 * 2 ^ k) (2 ^ k) a) := by
  intro d hd
  induction d with
  | zero =>
    intro a fit mon gap
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [halveQ, le_refl, ↓reduceDIte, pow_zero, Nat.mul_one, Nat.sub_zero,
      packed, word, Finset.sum_range_one, blockRowQ]
    simpa [packed, word] using fold_eq (by decide : 0 < 4)
      (show a 1 - a 0 ≤ 200 * 4 by have := gap 0 (by decide); change a 1 - a 0 ≤ 120 at this; omega)
  | succ d ih =>
    intro a fit mon gap
    by_cases hbase : d + 1 ≤ k
    · have heq : d + 1 = k := by omega
      rw [halveQ, dif_pos hbase]
      have hsub : d + 1 - k = 0 := by omega
      rw [hsub, pow_zero, packed, word, Finset.sum_range_one]
      have gapK : a (2 ^ (d + 1)) - a 0 ≤ 120 * 2 ^ (d + 1) := by
        have step_sum : ∀ m ≤ 2 ^ (d + 1), a m - a 0 ≤ 120 * m := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ihm =>
            have h1 := mon 0 m (Nat.zero_le _) (by omega)
            have h2 := mon m (m + 1) (by omega) hm
            have h3 := gap m (by omega)
            have h4 := ihm (by omega)
            omega
        exact step_sum _ le_rfl
      have hs : a (2 ^ (d + 1)) - a 0 ≤ 200 * (4 * 2 ^ k) := by
        rw [← heq]
        have : 120 * 2 ^ (d + 1) ≤ 200 * (4 * 2 ^ (d + 1)) := by omega
        exact gapK.trans this
      have hf := fold_eq (q := 4 * 2 ^ k) (start := a 0 + 1) (size := a (2 ^ (d + 1)) - a 0) (by positivity) hs
      rw [hf]
      simp [blockRowQ, heq]
    · have hdk : k ≤ d := by omega
      let n := 2 ^ d
      have np : 0 < n := Nat.two_pow_pos d
      have dim : 2 ^ (d + 1) = n + n := by rw [pow_succ]; change n * 2 = n + n; omega
      let b := fun i => a (n + i)
      have fl : Fits 32 n a := fun i hi => fit i (by rw [dim]; omega)
      have fr : Fits 32 n b := fun i hi => fit (n + i) (by rw [dim]; omega)
      have ml : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j := fun i j h m => mon i j h (by rw [dim]; omega)
      have mr : ∀ i j, i ≤ j → j ≤ n → b i ≤ b j := fun i j h m => mon (n + i) (n + j) (by omega) (by rw [dim]; omega)
      have gl : ∀ i < n, a (i + 1) - a i ≤ 120 := fun i hi => gap i (by rw [dim]; omega)
      have gr : ∀ i < n, b (i + 1) - b i ≤ 120 := fun i hi => by
        dsimp only [b]; rw [← Nat.add_assoc]; exact gap (n + i) (by rw [dim]; omega)
      have lower := ih hdk a fl ml gl
      have upper := ih hdk b fr mr gr
      let l := a n - a 0
      let h := a (n + n) - a n
      have before := ml 0 n (Nat.zero_le _) le_rfl
      have after := mon n (n + n) (by omega) (by rw [dim])
      have len : a (n + n) - a 0 = l + h := by dsimp only [l, h]; omega
      have start : a 0 + 1 + l = a n + 1 := by dsimp only [l]; omega
      have es := splitWord 32 n n a fl
      have ss := sieve_split (a 0 + 1) l h
      have one := firstLane b fr np
      have at0 : b 0 = a n := by simp [b]
      have atN : b n = a (n + n) := rfl
      rw [at0, atN] at upper
      rw [start] at ss
      rw [halveQ, dif_neg hbase]
      simp only [Nat.add_sub_cancel, Nat.one_shiftLeft (n := d)]
      change halveQ k d (a 0 + 1) _ _ + (halveQ k d _ _ _ <<< (32 * n)) = _
      rw [dim, es.1, es.2, one, at0, len, show 8 * (a n + 1 - (a 0 + 1)) = 8 * l by dsimp [l]; omega,
        ss.1, ss.2, lower, upper]
      have hn_eq : n = 2 ^ k * 2 ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hdk]
      have shifted : blockRowQ (4 * 2 ^ k) (2 ^ k) b = fun i => blockRowQ (4 * 2 ^ k) (2 ^ k) a (2 ^ (d - k) + i) := by
        funext i
        simp only [blockRowQ, b, Nat.mul_add, hn_eq.symm, Nat.add_assoc]
      have hpow_sh : 32 * n = 8 * (4 * 2 ^ k) * 2 ^ (d - k) := by
        rw [hn_eq]; ring
      have hdim_k : 2 ^ (d + 1 - k) = 2 ^ (d - k) + 2 ^ (d - k) := by
        rw [show d + 1 - k = (d - k) + 1 by omega, pow_succ]; ring
      rw [shifted, hpow_sh, hdim_k, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ (8 * (4 * 2 ^ k))) ^ 2 ^ (d - k))]
      exact (Ap2PowWords.split (2 ^ (8 * (4 * 2 ^ k))) (2 ^ (d - k)) (2 ^ (d - k)) _).symm

-- Fast per-modulus 32-bit-ends kernel evaluators
private def mod4Mask  : ℕ := 4294967295
private def mod8Mask  : ℕ := 18446744073709551615
private def mod16Mask : ℕ := 340282366920938463463374607431768211455
private def mod32Mask : ℕ := 115792089237316195423570985008687907853269984665640564039457584007913129639935
private def mod64Mask : ℕ := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095
private def e32_2L    : ℕ := 18446744073709551615
private def e32_4L    : ℕ := 340282366920938463463374607431768211455
private def e32_8L    : ℕ := 115792089237316195423570985008687907853269984665640564039457584007913129639935
private def e32_16L   : ℕ := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095
private def e32_32L   : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137215
private def e32_64L   : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283120630877367300996091750197750389652106796057638384067568276792218642619756161838094338476170470581645852036305042887575891541065808607552399123930385521914333389668342420684974786564569494856176035326322058077805659331026192708460314150258592864177116725943603718461857357598351152301645904403697613233287231227125684710820209725157101726931323469678542580656697935045997268352998638215525166389437335543602135433229604645318478604952148193555853611059596230655
private def e32_128L  : ℕ := 1044388881413152506691752710716624382579964249047383780384233483283953907971557456848826811934997558340890106714439262837987573438185793607263236087851365277945956976543709998340361590134383718314428070011855946226376318839397712745672334684344586617496807908705803704071284048740118609114467977783598029006686938976881787785946905630190260940599579453432823469303026696443059025015972399867714215541693835559885291486318237914434496734087811872639496475100189041349008417061675093668333850551032972088269550769983616369411933015213796825837188091833656751221318492846368125550225998300412344784862595674492194617023806505913245610825731835380087608622102834270197698202313169017678006675195485079921636419370285375124784014907159135459982790513399611551794271106831134090584272884279791554849782954323534517065223269061394905987693002122963395687782878948440616007412945674919823050571642377154816321380631045902916136926708342856440730447899971901781465763473223850267253059899795996090799469201774624817718449867455659250178329070473119433165550807568221846571746373296884912819520317457002440926616910874148385078411929804522981857338977648103126085903001302413467189726673216491511131602920781738033436090243804708340403154190335
private def e32_256L  : ℕ := 1090748135619415929462984244733782862448264161996232692431832786189721331849119295216264234525201987223957291796157025273109870820177184063610979765077554799078906298842192989538609825228048205159696851613591638196771886542609324560121290553901886301017900252535799917200010079600026535836800905297805880952350501630195475653911005312364560014847426035293551245843928918752768696279344088055617515694349945406677825140814900616105920256438504578013326493565836047242407382442812245131517757519164899226365743722432277368075027627883045206501792761700945699168497257879683851737049996900961120515655050115561271491492515342105748966629547032786321505730828430221664970324396138635251626409516168005427623435996308921691446181187406395310665404885739434832877428167407495370993511868756359970390117021823616749458620969857006263612082706715408157066575137281027022310927564910276759160520878304632411049364568754920967322982459184763427383790272448438018526977764941072715611580434690827459339991961414242741410599117426060556483763756314527611362658628383368621157993638020878537675545336789915694234433955666315070087213535470255670312004130725495834508357439653828936077080978550578912967907352780054935621561090795845172954115972927479877527738560008204118558930004777748727761853813510493840581861598652211605960308356405941821189714037868726219481498727603653616298856174822413033485438785324024751419417183012281078209729303537372804574372095228703622776363945290869806258422355148507571039619387449629866808188769662815778153079393179093143648340761738581819563002994422790754955061288818308430079648693232179158765918035565216157115402992120276155607873107937477466841528362987708699450152031231862594203085693838944657061346236704234026821102958954951197087076546186622796294536451620756509351018906023773821539532776208676978589731966330308893304665169436185078350641568336944530051437491311298834367265238595404904273455928723949525227184617404367854754610474377019768025576605881038077270707717942221977090385438585844095492116099852538903974655703943973086090930596963360767529964938414598185705963754561497355827813623833288906309004288017321424808663962671333528009232758350873059614118723781422101460198615747386855096896089189180441339558524822867541113212638793675567650340362970031930023397828465318547238244232028015189689660418822976000815437610652254270163595650875433851147123214227266605403581781469090806576468950587661997186505665475715792895

private theorem m4_eq   : mod4Mask  = (1 <<< (8 * 4)) - 1 := by decide
private theorem m8_eq   : mod8Mask  = (1 <<< (8 * 8)) - 1 := by decide
private theorem m16_eq  : mod16Mask = (1 <<< (8 * 16)) - 1 := by decide
private theorem m32_eq  : mod32Mask = (1 <<< (8 * 32)) - 1 := by decide
private theorem m64_eq  : mod64Mask = (1 <<< (8 * 64)) - 1 := by decide
private theorem m32_mask_eq : (4294967295 : ℕ) = Nat.sub (Nat.shiftLeft 1 32) 1 := by decide
private theorem e32_2L_eq   : e32_2L   = Nat.sub (Nat.shiftLeft 1 64) 1 := by decide
private theorem e32_4L_eq   : e32_4L   = Nat.sub (Nat.shiftLeft 1 128) 1 := by decide +kernel
private theorem e32_8L_eq   : e32_8L   = Nat.sub (Nat.shiftLeft 1 256) 1 := by decide +kernel
private theorem e32_16L_eq  : e32_16L  = Nat.sub (Nat.shiftLeft 1 512) 1 := by decide +kernel
private theorem e32_32L_eq  : e32_32L  = Nat.sub (Nat.shiftLeft 1 1024) 1 := by decide +kernel
private theorem e32_64L_eq  : e32_64L  = Nat.sub (Nat.shiftLeft 1 2048) 1 := by decide +kernel
private theorem e32_128L_eq : e32_128L = Nat.sub (Nat.shiftLeft 1 4096) 1 := by decide +kernel
private theorem e32_256L_eq : e32_256L = Nat.sub (Nat.shiftLeft 1 8192) 1 := by decide +kernel

theorem beq_zero_true {z : ℕ} (hz : z = 0) : Nat.beq z 0 = true := by subst hz; rfl

theorem beq_zero_false {z : ℕ} (hz : z ≠ 0) : Nat.beq z 0 = false := by
  cases h : Nat.beq z 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hz

def stepFast (sh eMask : ℕ) (rec : ℕ → ℕ → ℕ → ℕ) (s e z : ℕ) : ℕ :=
  match Nat.beq z 0 with
  | true => 0
  | false =>
    let u := Nat.shiftRight e sh
    let m := Nat.add (Nat.land u 4294967295) 1
    let b := Nat.mul 8 (Nat.sub m s)
    let zR := Nat.shiftRight z b
    let zL := Nat.sub z (Nat.shiftLeft zR b)
    Nat.add (rec s (Nat.land e eMask) zL) (Nat.shiftLeft (rec m u zR) sh)

theorem sub_shl_shr_eq_mod (z b : ℕ) : Nat.sub z (Nat.shiftLeft (Nat.shiftRight z b) b) = z % (1 <<< b) := by
  change z - (z >>> b) <<< b = z % (1 <<< b)
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]
  have h := Nat.div_add_mod z (2 ^ b)
  rw [Nat.mul_comm] at h
  omega

theorem stepFast_eq (k d sh n eMask : ℕ) (hdk : k ≤ d) (hn : n = 2 ^ d) (hsh : sh = 32 * n)
    (he : eMask = Nat.sub (Nat.shiftLeft 1 sh) 1)
    (rec : ℕ → ℕ → ℕ → ℕ) (hr : ∀ s e z, rec s e z = halveQ k d s e z)
    (s e z : ℕ) :
    stepFast sh eMask rec s e z = halveQ k (d + 1) s e z := by
  unfold stepFast
  by_cases hz : z = 0
  · subst hz; simp [halveQ_zero]
  · rw [beq_zero_false hz]
    dsimp only
    have hlt : ¬ d + 1 ≤ k := by omega
    rw [halveQ, dif_neg hlt]
    rw [hr, hr, he, m32_mask_eq, mask_mod, mask_mod, sub_shl_shr_eq_mod, hsh]
    simp only [Nat.add_sub_cancel, Nat.one_shiftLeft, hn]
    rfl

def k0_64 (s _e z : ℕ) : ℕ := match Nat.beq z 0 with | true => 0 | false => Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 64))) mod64Mask
def k1_64 := stepFast 512 e32_16L k0_64
def k2_64 := stepFast 1024 e32_32L k1_64
def k3_64 := stepFast 2048 e32_64L k2_64
def k4_64 := stepFast 4096 e32_128L k3_64
def k5_64 := stepFast 8192 e32_256L k4_64

def k0_32 (s _e z : ℕ) : ℕ := match Nat.beq z 0 with | true => 0 | false => Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 32))) mod32Mask
def k1_32 := stepFast 256 e32_8L k0_32
def k2_32 := stepFast 512 e32_16L k1_32
def k3_32 := stepFast 1024 e32_32L k2_32
def k4_32 := stepFast 2048 e32_64L k3_32
def k5_32 := stepFast 4096 e32_128L k4_32
def k6_32 := stepFast 8192 e32_256L k5_32

def k0_16 (s _e z : ℕ) : ℕ := match Nat.beq z 0 with | true => 0 | false => Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 16))) mod16Mask
def k1_16 := stepFast 128 e32_4L k0_16
def k2_16 := stepFast 256 e32_8L k1_16
def k3_16 := stepFast 512 e32_16L k2_16
def k4_16 := stepFast 1024 e32_32L k3_16
def k5_16 := stepFast 2048 e32_64L k4_16
def k6_16 := stepFast 4096 e32_128L k5_16
def k7_16 := stepFast 8192 e32_256L k6_16

def k1_8U (s e z : ℕ) : ℕ :=
  match Nat.beq z 0 with
  | true => 0
  | false =>
    let m1 := Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1
    let b1 := Nat.mul 8 (Nat.sub m1 s)
    let z1 := Nat.shiftRight z b1
    let z0 := Nat.sub z (Nat.shiftLeft z1 b1)
    Nat.add (Nat.mod (Nat.shiftLeft z0 (Nat.mul 8 (Nat.mod s 8))) mod8Mask)
            (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z1 (Nat.mul 8 (Nat.mod m1 8))) mod8Mask) 64)
def k2_8 := stepFast 128 e32_4L k1_8U
def k3_8 := stepFast 256 e32_8L k2_8
def k4_8 := stepFast 512 e32_16L k3_8
def k5_8 := stepFast 1024 e32_32L k4_8
def k6_8 := stepFast 2048 e32_64L k5_8
def k7_8 := stepFast 4096 e32_128L k6_8
def k8_8 := stepFast 8192 e32_256L k7_8

def k1_4U (s e z : ℕ) : ℕ :=
  match Nat.beq z 0 with
  | true => 0
  | false =>
    let m1 := Nat.add (Nat.land (Nat.shiftRight e 32) 4294967295) 1
    let b1 := Nat.mul 8 (Nat.sub m1 s)
    let z1 := Nat.shiftRight z b1
    let z0 := Nat.sub z (Nat.shiftLeft z1 b1)
    Nat.add (Nat.mod (Nat.shiftLeft z0 (Nat.mul 8 (Nat.mod s 4))) mod4Mask)
            (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z1 (Nat.mul 8 (Nat.mod m1 4))) mod4Mask) 32)
def k2_4 := stepFast 64 e32_2L k1_4U
def k3_4 := stepFast 128 e32_4L k2_4
def k4_4 := stepFast 256 e32_8L k3_4
def k5_4 := stepFast 512 e32_16L k4_4
def k6_4 := stepFast 1024 e32_32L k5_4
def k7_4 := stepFast 2048 e32_64L k6_4
def k8_4 := stepFast 4096 e32_128L k7_4
def k9_4 := stepFast 8192 e32_256L k8_4

private theorem base_k0_eq (k q mask : ℕ) (hq : q = 4 * 2 ^ k) (hm : mask = (1 <<< (8 * q)) - 1) (s e z : ℕ) :
    Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s q))) mask = halveQ k k s e z := by
  unfold halveQ foldCell
  simp only [le_refl, ↓reduceDIte, ← hq, hm]
  rfl

private theorem base_k0_match_eq (k q mask : ℕ) (hq : q = 4 * 2 ^ k) (hm : mask = (1 <<< (8 * q)) - 1) (s e z : ℕ) :
    (match Nat.beq z 0 with | true => 0 | false => Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s q))) mask) = halveQ k k s e z := by
  by_cases hz : z = 0
  · subst hz; simp [halveQ_zero]
  · rw [beq_zero_false hz]
    exact base_k0_eq k q mask hq hm s e z

private theorem mask32_mod_div (e d : ℕ) : ((e % 2 ^ (d + 32)) >>> d) % 2 ^ 32 = (e >>> d) % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 32
  · have hlt : d + i < d + 32 := by omega
    simp [hi, hlt]
  · simp [hi]

theorem k5_64_eq (s e z : ℕ) : k5_64 s e z = halveQ 4 9 s e z := by
  have h0 : ∀ s e z, k0_64 s e z = halveQ 4 4 s e z := base_k0_match_eq 4 64 mod64Mask rfl m64_eq
  have h1 := stepFast_eq 4 4 512 16 e32_16L (by decide) rfl rfl e32_16L_eq k0_64 h0
  have h2 := stepFast_eq 4 5 1024 32 e32_32L (by decide) rfl rfl e32_32L_eq k1_64 h1
  have h3 := stepFast_eq 4 6 2048 64 e32_64L (by decide) rfl rfl e32_64L_eq k2_64 h2
  have h4 := stepFast_eq 4 7 4096 128 e32_128L (by decide) rfl rfl e32_128L_eq k3_64 h3
  exact stepFast_eq 4 8 8192 256 e32_256L (by decide) rfl rfl e32_256L_eq k4_64 h4 s e z

theorem k6_32_eq (s e z : ℕ) : k6_32 s e z = halveQ 3 9 s e z := by
  have h0 : ∀ s e z, k0_32 s e z = halveQ 3 3 s e z := base_k0_match_eq 3 32 mod32Mask rfl m32_eq
  have h1 := stepFast_eq 3 3 256 8 e32_8L (by decide) rfl rfl e32_8L_eq k0_32 h0
  have h2 := stepFast_eq 3 4 512 16 e32_16L (by decide) rfl rfl e32_16L_eq k1_32 h1
  have h3 := stepFast_eq 3 5 1024 32 e32_32L (by decide) rfl rfl e32_32L_eq k2_32 h2
  have h4 := stepFast_eq 3 6 2048 64 e32_64L (by decide) rfl rfl e32_64L_eq k3_32 h3
  have h5 := stepFast_eq 3 7 4096 128 e32_128L (by decide) rfl rfl e32_128L_eq k4_32 h4
  exact stepFast_eq 3 8 8192 256 e32_256L (by decide) rfl rfl e32_256L_eq k5_32 h5 s e z

theorem k7_16_eq (s e z : ℕ) : k7_16 s e z = halveQ 2 9 s e z := by
  have h0 : ∀ s e z, k0_16 s e z = halveQ 2 2 s e z := base_k0_match_eq 2 16 mod16Mask rfl m16_eq
  have h1 := stepFast_eq 2 2 128 4 e32_4L (by decide) rfl rfl e32_4L_eq k0_16 h0
  have h2 := stepFast_eq 2 3 256 8 e32_8L (by decide) rfl rfl e32_8L_eq k1_16 h1
  have h3 := stepFast_eq 2 4 512 16 e32_16L (by decide) rfl rfl e32_16L_eq k2_16 h2
  have h4 := stepFast_eq 2 5 1024 32 e32_32L (by decide) rfl rfl e32_32L_eq k3_16 h3
  have h5 := stepFast_eq 2 6 2048 64 e32_64L (by decide) rfl rfl e32_64L_eq k4_16 h4
  have h6 := stepFast_eq 2 7 4096 128 e32_128L (by decide) rfl rfl e32_128L_eq k5_16 h5
  exact stepFast_eq 2 8 8192 256 e32_256L (by decide) rfl rfl e32_256L_eq k6_16 h6 s e z

private theorem k1_8U_eq (s e z : ℕ) : k1_8U s e z = halveQ 1 2 s e z := by
  unfold k1_8U
  by_cases hz : z = 0
  · subst hz; simp [halveQ_zero]
  · rw [beq_zero_false hz]
    dsimp only
    rw [halveQ, dif_neg (by decide : ¬ 2 ≤ 1)]
    dsimp only
    rw [show 2 - 1 = 1 by rfl]
    simp only [Nat.one_shiftLeft, show (2 : ℕ) ^ 1 = 2 by rfl]
    rw [← base_k0_eq 1 8 mod8Mask rfl m8_eq, ← base_k0_eq 1 8 mod8Mask rfl m8_eq]
    rw [m32_mask_eq, mask_mod, sub_shl_shr_eq_mod]
    simp only [Nat.one_shiftLeft]
    rfl

theorem k8_8_eq (s e z : ℕ) : k8_8 s e z = halveQ 1 9 s e z := by
  have h1 := k1_8U_eq
  have h2 := stepFast_eq 1 2 128 4 e32_4L (by decide) rfl rfl e32_4L_eq k1_8U h1
  have h3 := stepFast_eq 1 3 256 8 e32_8L (by decide) rfl rfl e32_8L_eq k2_8 h2
  have h4 := stepFast_eq 1 4 512 16 e32_16L (by decide) rfl rfl e32_16L_eq k3_8 h3
  have h5 := stepFast_eq 1 5 1024 32 e32_32L (by decide) rfl rfl e32_32L_eq k4_8 h4
  have h6 := stepFast_eq 1 6 2048 64 e32_64L (by decide) rfl rfl e32_64L_eq k5_8 h5
  have h7 := stepFast_eq 1 7 4096 128 e32_128L (by decide) rfl rfl e32_128L_eq k6_8 h6
  exact stepFast_eq 1 8 8192 256 e32_256L (by decide) rfl rfl e32_256L_eq k7_8 h7 s e z

private theorem k1_4U_eq (s e z : ℕ) : k1_4U s e z = halveQ 0 1 s e z := by
  unfold k1_4U
  by_cases hz : z = 0
  · subst hz; simp [halveQ_zero]
  · rw [beq_zero_false hz]
    dsimp only
    rw [halveQ, dif_neg (by decide : ¬ 1 ≤ 0)]
    dsimp only
    rw [show 1 - 1 = 0 by rfl]
    simp only [Nat.one_shiftLeft, Nat.pow_zero, Nat.mul_one]
    rw [halveQ, dif_pos (by decide : 0 ≤ 0), halveQ, dif_pos (by decide : 0 ≤ 0)]
    unfold foldCell
    simp only [Nat.one_shiftLeft, Nat.pow_zero, Nat.mul_one]
    rw [show (2 : ℕ) ^ (8 * 4) - 1 = mod4Mask by decide, m32_mask_eq, mask_mod, sub_shl_shr_eq_mod]
    simp only [Nat.one_shiftLeft]
    rfl

theorem k9_4_eq (s e z : ℕ) : k9_4 s e z = halveQ 0 9 s e z := by
  have h1 := k1_4U_eq
  have h2 := stepFast_eq 0 1 64 2 e32_2L (by decide) rfl rfl e32_2L_eq k1_4U h1
  have h3 := stepFast_eq 0 2 128 4 e32_4L (by decide) rfl rfl e32_4L_eq k2_4 h2
  have h4 := stepFast_eq 0 3 256 8 e32_8L (by decide) rfl rfl e32_8L_eq k3_4 h3
  have h5 := stepFast_eq 0 4 512 16 e32_16L (by decide) rfl rfl e32_16L_eq k4_4 h4
  have h6 := stepFast_eq 0 5 1024 32 e32_32L (by decide) rfl rfl e32_32L_eq k5_4 h5
  have h7 := stepFast_eq 0 6 2048 64 e32_64L (by decide) rfl rfl e32_64L_eq k6_4 h6
  have h8 := stepFast_eq 0 7 4096 128 e32_128L (by decide) rfl rfl e32_128L_eq k7_4 h7
  exact stepFast_eq 0 8 8192 256 e32_256L (by decide) rfl rfl e32_256L_eq k8_4 h8 s e z

def evalK : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0 => k9_4
  | 1 => k8_8
  | 2 => k7_16
  | 3 => k6_32
  | _ => k5_64

theorem evalK_eq {k : ℕ} (hk : k ≤ 4) (s e z : ℕ) : evalK k s e z = halveQ k 9 s e z := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact k9_4_eq s e z
  · exact k8_8_eq s e z
  · exact k7_16_eq s e z
  · exact k6_32_eq s e z
  · exact k5_64_eq s e z

-- Fast per-modulus tile evaluator returning 16384-bit packed bin row
def rawQ (k t : ℕ) : ℕ :=
  if Nat.blt t 29580 || Nat.blt 164086 t then 0
  else
    let s := Nat.add (startEdge t) 1
    let u := startEdge (Nat.add t 1)
    if Nat.blt u s then 0
    else
      let z := sieved s (Nat.sub (Nat.add u 1) s)
      match Nat.beq z 0 with
      | true => 0
      | false => evalK k s (ends32 t) z

noncomputable def cntQ (q dR r j : ℕ) : ℕ :=
  if r < q then count q bound (logBin (4194304 / dR)) 1 r j else 0

theorem cell_rowQ {k a j : ℕ} (hk : k ≤ 4) (ha : a < 4 * 2 ^ k)
    (hlo : 15144960 / 2 ^ k ≤ j) (hj : (j + 1) * 2 ^ k ≤ 84013567) :
    cellCount (4 * 2 ^ k) (e (2 ^ k * j) + 1) (e (2 ^ k * (j + 1)) - e (2 ^ k * j)) a =
      count (4 * 2 ^ k) bound (logBin (4194304 / 2 ^ k)) 1 a j := by
  let q := 4 * 2 ^ k
  let dR := 2 ^ k
  have hdR0 : 0 < dR := Nat.two_pow_pos k
  have hdR_div : dR ∣ 4194304 := by
    dsimp [dR]
    have hk4 : k ≤ 22 := by omega
    rw [show (4194304 : ℕ) = 2 ^ 22 by norm_num]
    exact Nat.pow_dvd_pow 2 hk4
  have hj_lo : 15144960 ≤ dR * j := by
    have hdm := Nat.div_add_mod 15144960 dR
    have hr : 15144960 % dR = 0 := by
      dsimp [dR]; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hr, Nat.add_zero] at hdm
    have hmul : dR * (15144960 / 2 ^ k) ≤ dR * j := Nat.mul_le_mul_left dR hlo
    dsimp [dR]; exact hdm.symm.trans_le hmul
  have hj_hi : dR * (j + 1) ≤ 84013567 := by
    dsimp [dR]; rw [Nat.mul_comm]; exact hj
  have hstep : dR * j ≤ dR * (j + 1) := Nat.mul_le_mul_left dR (Nat.le_succ j)
  have hl : ∀ m, 0 < m → (Ap2PowTiles.edge (dR * j) ≤ m ↔ j ≤ logBin (4194304 / dR) m) := by
    intro m hm
    obtain ⟨b1, b2⟩ := in_range_sieve hj_lo (hstep.trans hj_hi)
    rw [sieve_edge_le_index b1 b2 hm, logBin_div hdR0 hdR_div, Nat.mul_comm dR j]
    exact (Nat.le_div_iff_mul_le hdR0).symm
  have hh : ∀ m, 0 < m → (Ap2PowTiles.edge (dR * (j + 1)) ≤ m ↔ j + 1 ≤ logBin (4194304 / dR) m) := by
    intro m hm
    obtain ⟨b1, b2⟩ := in_range_sieve (hj_lo.trans hstep) hj_hi
    rw [sieve_edge_le_index b1 b2 hm, logBin_div hdR0 hdR_div, Nat.mul_comm dR (j + 1)]
    exact (Nat.le_div_iff_mul_le hdR0).symm
  rw [row_count_of_edges (4194304 / dR) q bound a j (Ap2PowTiles.edge (dR * j)) (Ap2PowTiles.edge (dR * (j + 1))) hl hh]
  have p : 1 < Ap2PowTiles.edge (dR * j) := edge_big hj_lo (hstep.trans hj_hi)
  have char (m : ℕ) : e (dR * j) < m ∧ m ≤ e (dR * (j + 1)) ↔
      Ap2PowTiles.edge (dR * j) ≤ m ∧ m < Ap2PowTiles.edge (dR * (j + 1)) ∧ 1 < m ∧ m ≤ bound := by
    have haux : ∀ u v : ℕ, 1 < u → (min bound (u - 1) < m ∧ m ≤ min bound (v - 1) ↔ u ≤ m ∧ m < v ∧ 1 < m ∧ m ≤ bound) := by
      intro u v hu; dsimp only [bound]; constructor <;> omega
    unfold e; exact haux _ _ p
  let S := (active (e (dR * j) + 1) (e (dR * (j + 1)) - e (dR * j))).filter (fun i => (e (dR * j) + 1 + i) % q = a)
  change S.card = _
  have domain (i : ℕ) : i ∈ S ↔ i < e (dR * (j + 1)) - e (dR * j) ∧
      (e (dR * j) + 1 + i).Coprime wheel ∧ (e (dR * j) + 1 + i) % q = a := by
    simp only [S, active, mem_filter, mem_range, and_assoc]
  have codomain (m : ℕ) : m ∈ (Ico (Ap2PowTiles.edge (dR * j)) (Ap2PowTiles.edge (dR * (j + 1)))).filter
      (fun m => 1 < m ∧ m ≤ bound ∧ m.Coprime wheel ∧ m % q = a % q) ↔
      (e (dR * j) < m ∧ m ≤ e (dR * (j + 1))) ∧ m.Coprime wheel ∧ m % q = a := by
    have haq : a < q := ha; rw [char]; simp only [mem_filter, mem_Ico, Nat.mod_eq_of_lt haq, and_assoc]
  apply card_bij (fun i _ => e (dR * j) + 1 + i)
  · intro i h
    obtain ⟨h1, h2, h3⟩ := (domain i).mp h
    exact (codomain _).mpr ⟨⟨by omega, by omega⟩, h2, h3⟩
  · intro i _ l _ eq; omega
  · intro m hm
    obtain ⟨⟨ml, mu⟩, mc, mr⟩ := (codomain m).mp hm
    have eq : e (dR * j) + 1 + (m - (e (dR * j) + 1)) = m := by omega
    refine ⟨m - (e (dR * j) + 1), (domain _).mpr ⟨by omega, ?_, ?_⟩, eq⟩ <;> rwa [eq]

theorem edge_15144960 : Ap2PowTiles.edge 15144960 = 37 := by decide +kernel
theorem edge_84012544 : Ap2PowTiles.edge 84012544 = 500016356 := by decide +kernel

private theorem atom_logBinMax_range {m : ℕ} (hm1 : 1 < m) (hmB : m ≤ bound) (hmw : m.Coprime wheel) :
    15144960 ≤ logBinMax m ∧ logBinMax m < 84012544 := by
  have hge37 : 37 ≤ m := by
    by_contra hc
    have hm36 : m < 37 := by omega
    have bad : ∀ n < 37, 1 < n → ¬ n.Coprime wheel := by decide
    exact bad m hm36 hm1 hmw
  have hl : 15144960 ≤ logBinMax m := by
    have b1 : 29580 ≤ 15144960 / Ap2PowTiles.tileSize := by decide
    have b2 : 15144960 / Ap2PowTiles.tileSize < 164089 := by decide
    rw [← sieve_edge_le_index b1 b2 (by omega), edge_15144960]
    exact hge37
  have hu : logBinMax m < 84012544 := by
    by_contra hc
    have hge : 84012544 ≤ logBinMax m := by omega
    have b1 : 29580 ≤ 84012544 / Ap2PowTiles.tileSize := by decide
    have b2 : 84012544 / Ap2PowTiles.tileSize < 164089 := by decide
    rw [← sieve_edge_le_index b1 b2 (by omega), edge_84012544] at hge
    dsimp [bound] at hmB; omega
  exact ⟨hl, hu⟩

theorem cntQ_zero_out {k r t i : ℕ} (hk : k ≤ 4) (hi : i < 512 / 2 ^ k) (hout : t < 29580 ∨ 164086 < t) :
    cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i) = 0 := by
  unfold cntQ
  split_ifs with hr
  · let q := 4 * 2 ^ k
    let dR := 2 ^ k
    let j := (512 / dR) * t + i
    have hdR0 : 0 < dR := Nat.two_pow_pos k
    have hdR_div : dR ∣ 4194304 := by
      dsimp [dR]; rw [show (4194304 : ℕ) = 2 ^ 22 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)
    have h512 : dR * (512 / dR) = 512 := by
      dsimp [dR]; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [count_tuples]
    apply Finset.sum_eq_zero
    intro tup _
    refine if_neg ?_
    rintro ⟨hidx, _⟩
    have hm_gt1 : 1 < Ap2PowAtomTuples.value (tup 0) := (tup 0).prop.1
    have hm_leB : Ap2PowAtomTuples.value (tup 0) ≤ bound := Nat.lt_succ_iff.mp (tup 0).val.isLt
    have hm_cop : (Ap2PowAtomTuples.value (tup 0)).Coprime wheel := (tup 0).prop.2
    obtain ⟨hl, hu⟩ := atom_logBinMax_range hm_gt1 hm_leB hm_cop
    have hidx' : logBinMax (Ap2PowAtomTuples.value (tup 0)) / dR = j := by
      rw [Ap2PowAtomTuples.index, Fin.sum_univ_one] at hidx
      change logBin (4194304 / dR) (Ap2PowAtomTuples.value (tup 0)) = j at hidx
      rwa [logBin_div hdR0 hdR_div] at hidx
    have hmod := Nat.mod_lt (logBinMax (Ap2PowAtomTuples.value (tup 0))) hdR0
    have hdiv := Nat.div_add_mod (logBinMax (Ap2PowAtomTuples.value (tup 0))) dR
    rw [hidx'] at hdiv
    have hr1 : dR * j ≤ logBinMax (Ap2PowAtomTuples.value (tup 0)) := by omega
    have hr2 : logBinMax (Ap2PowAtomTuples.value (tup 0)) < dR * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rcases hout with hlo | hhi
    · have h1 : j + 1 ≤ (512 / dR) * 29580 := by
        have hm := Nat.mul_le_mul_left (512 / dR) (show t + 1 ≤ 29580 by omega)
        rw [Nat.mul_add, Nat.mul_one] at hm
        have hlt : i + 1 ≤ 512 / dR := by dsimp [dR]; omega
        dsimp [j, dR] at *; omega
      have h2 : dR * (j + 1) ≤ 15144960 := by
        calc dR * (j + 1) ≤ dR * ((512 / dR) * 29580) := Nat.mul_le_mul_left dR h1
        _ = (dR * (512 / dR)) * 29580 := by rw [Nat.mul_assoc]
        _ = 15144960 := by rw [h512]
      omega
    · have h1 : 84012544 ≤ dR * j := by
        have hsub : (512 / dR) * 164087 ≤ j := by
          have hm := Nat.mul_le_mul_left (512 / dR) (show 164087 ≤ t by omega)
          dsimp [j]; omega
        calc 84012544 = (dR * (512 / dR)) * 164087 := by rw [h512]
        _ = dR * ((512 / dR) * 164087) := by rw [Nat.mul_assoc]
        _ ≤ dR * j := Nat.mul_le_mul_left dR hsub
      omega
  · rfl

theorem cntQ_le_30_in (k r j : ℕ) (hk : k ≤ 4) (hlo : 15144960 / 2 ^ k ≤ j) (hj : (j + 1) * 2 ^ k ≤ 84013567) :
    cntQ (4 * 2 ^ k) (2 ^ k) r j ≤ 30 := by
  unfold cntQ
  split_ifs with hr
  · rw [← cell_rowQ hk hr hlo hj]
    have hgap : e (2 ^ k * (j + 1)) - e (2 ^ k * j) ≤ 120 * 2 ^ k := by
      have step_sum : ∀ m ≤ 2 ^ k, e (2 ^ k * j + m) - e (2 ^ k * j) ≤ 120 * m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          have hm' : m + 1 ≤ 2 ^ k := hm
          have hbase_lo : 15144960 ≤ 2 ^ k * j := by
            have hrem : 15144960 % 2 ^ k = 0 := by
              rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
            have hdm := Nat.div_add_mod 15144960 (2 ^ k)
            rw [hrem, Nat.add_zero] at hdm
            exact hdm.symm.trans_le (Nat.mul_le_mul_left (2 ^ k) hlo)
          have hlo_m : 15144960 ≤ 2 ^ k * j + m := by omega
          have hup_step : 2 ^ k * j + (m + 1) ≤ (j + 1) * 2 ^ k := by
            have : (j + 1) * 2 ^ k = 2 ^ k * j + 2 ^ k := by ring
            omega
          have hup_m : 2 ^ k * j + m ≤ 84013567 := by omega
          have h1 : e (2 ^ k * j + m) ≤ e (2 ^ k * j + (m + 1)) := by
            rw [← Nat.add_assoc]; exact mono hlo_m (Nat.le_succ _) (by omega)
          have h2 : e (2 ^ k * j) ≤ e (2 ^ k * j + m) := mono hbase_lo (by omega) hup_m
          have h3 : e (2 ^ k * j + (m + 1)) - e (2 ^ k * j + m) ≤ 120 := by
            rw [← Nat.add_assoc]; exact gap hlo_m (by omega)
          have h4 := ihm (Nat.le_of_succ_le hm)
          generalize e (2 ^ k * j) = x at h2 h4 ⊢
          generalize e (2 ^ k * j + m) = y at h1 h2 h3 h4 ⊢
          generalize e (2 ^ k * j + (m + 1)) = w at h1 h3 ⊢
          rw [Nat.mul_succ]; omega
      simpa only [Nat.mul_add, Nat.mul_one] using step_sum (2 ^ k) le_rfl
    have hs : e (2 ^ k * (j + 1)) - e (2 ^ k * j) ≤ 30 * (4 * 2 ^ k) :=
      hgap.trans (by omega)
    exact count_cap_le (by positivity) hs
  · decide

theorem cntQ_lt (k r j : ℕ) (hk : k ≤ 4) (hlo : 15144960 / 2 ^ k ≤ j) (hj : (j + 1) * 2 ^ k ≤ 84013567) :
    cntQ (4 * 2 ^ k) (2 ^ k) r j < 256 :=
  (cntQ_le_30_in k r j hk hlo hj).trans_lt (by decide)

theorem cntQ_le_30_all (k r t i : ℕ) (hk : k ≤ 4) (hi : i < 512 / 2 ^ k) :
    cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i) ≤ 30 := by
  by_cases ht : 29580 ≤ t ∧ t ≤ 164086
  · apply cntQ_le_30_in k r _ hk
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [cntQ_zero_out hk hi (by omega)]; decide

theorem cntQ_le_30 (k r j : ℕ) (hk : k ≤ 4) : cntQ (4 * 2 ^ k) (2 ^ k) r j ≤ 30 := by
  have hd0 : 0 < 512 / 2 ^ k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hdiv : (512 / 2 ^ k) * (j / (512 / 2 ^ k)) + j % (512 / 2 ^ k) = j :=
    Nat.div_add_mod j (512 / 2 ^ k)
  rw [← hdiv]
  exact cntQ_le_30_all k r (j / (512 / 2 ^ k)) (j % (512 / 2 ^ k)) hk (Nat.mod_lt _ hd0)

theorem cntQ_lt_all (k r t i : ℕ) (hk : k ≤ 4) (hi : i < 512 / 2 ^ k) :
    cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i) < 256 := by
  by_cases ht : 29580 ≤ t ∧ t ≤ 164086
  · apply cntQ_lt k r _ hk
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [cntQ_zero_out hk hi (by omega)]; decide

theorem cntQ_lt_any (k r j : ℕ) (hk : k ≤ 4) : cntQ (4 * 2 ^ k) (2 ^ k) r j < 256 := by
  have hd0 : 0 < 512 / 2 ^ k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hdiv : (512 / 2 ^ k) * (j / (512 / 2 ^ k)) + j % (512 / 2 ^ k) = j :=
    Nat.div_add_mod j (512 / 2 ^ k)
  rw [← hdiv]
  exact cntQ_lt_all k r (j / (512 / 2 ^ k)) (j % (512 / 2 ^ k)) hk (Nat.mod_lt _ hd0)

theorem rawQ_eq {k : ℕ} (hk : k ≤ 4) (t : ℕ) :
    rawQ k t = packed (8 * (4 * 2 ^ k)) (512 / 2 ^ k)
      (fun i => packed 8 (4 * 2 ^ k) (fun r => cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i))) := by
  by_cases ht : rangeTile t
  · have ht_bool : (Nat.blt t 29580 || Nat.blt 164086 t) = false := by
      have h1 : Nat.blt t 29580 = false := by
        cases hc : Nat.blt t 29580
        · rfl
        · exfalso; exact (Nat.not_lt.mpr ht.1) (Nat.blt_eq.mp hc)
      have h2 : Nat.blt 164086 t = false := by
        cases hc : Nat.blt 164086 t
        · rfl
        · exfalso; exact (Nat.not_lt.mpr ht.2) (Nat.blt_eq.mp hc)
      simp [h1, h2]
    let a := fun i => e (512 * t + i)
    have lo := ht.1
    have hi := ht.2
    have fit : Fits 32 512 a := fun i _ => (min_le_left .. : e (512 * t + i) ≤ bound).trans_lt (by decide)
    have monot : ∀ i j : ℕ, i ≤ j → j ≤ 512 → a i ≤ a j := fun i j h m =>
      mono (by omega) (by omega) (by omega)
    have gaps : ∀ i < 512, a (i + 1) - a i ≤ 120 := fun i h => by
      unfold a; rw [← Nat.add_assoc]; exact gap (by omega) (by omega)
    have H := halveQ_eq k hk 9 (by omega) a fit monot gaps
    rw [show (2 : ℕ) ^ 9 = 512 by norm_num, show 2 ^ (9 - k) = 512 / 2 ^ k by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide] at H
    have hgoal :
        halveQ k 9 (a 0 + 1) (packed 32 512 a) (sieved (a 0 + 1) (a 512 - a 0)) =
          packed (8 * (4 * 2 ^ k)) (512 / 2 ^ k)
            (fun i => packed 8 (4 * 2 ^ k) (fun r => cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i))) := by
      rw [H]
      apply pack_congr
      intro i hi
      unfold blockRowQ
      apply pack_congr
      intro r hr
      unfold cntQ a
      rw [if_pos hr]
      have h512 : 2 ^ k * (512 / 2 ^ k) = 512 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      have hlo_j : 15144960 / 2 ^ k ≤ (512 / 2 ^ k) * t + i := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
      have hhi_j : ((512 / 2 ^ k) * t + i + 1) * 2 ^ k ≤ 84013567 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
      rw [← cell_rowQ hk hr hlo_j hhi_j]
      have e1 : 2 ^ k * ((512 / 2 ^ k) * t + i) = 512 * t + 2 ^ k * i := by
        rw [Nat.mul_add, ← Nat.mul_assoc, h512]
      have e2 : 2 ^ k * ((512 / 2 ^ k) * t + i + 1) = 512 * t + 2 ^ k * (i + 1) := by
        rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, h512]; ring
      rw [e1, e2]
    have se0 : startEdge t = a 0 := by rw [startEdge_eq]; rfl
    have se1 : startEdge (Nat.add t 1) = a 512 := by
      have ht1 : Nat.add t 1 = t + 1 := rfl
      rw [ht1, startEdge_eq]; change e (512 * (t + 1)) = e (512 * t + 512); ring_nf
    have hends : ends32 t = packed 32 512 a := ends32_eq ht
    unfold rawQ
    rw [ht_bool, if_neg Bool.false_ne_true]
    dsimp only
    rw [se0, se1, hends, ← hgoal]
    generalize packed 32 512 a = E
    generalize a 0 = x0
    generalize a 512 = x1
    have hs : Nat.add x0 1 = x0 + 1 := rfl
    have hu : Nat.add x1 1 = x1 + 1 := rfl
    have hsub : Nat.sub (x1 + 1) (x0 + 1) = x1 - x0 := Nat.add_sub_add_right x1 1 x0
    rw [hs, hu, hsub]
    by_cases hbl : Nat.blt x1 (x0 + 1) = true
    · rw [if_pos hbl]
      have hlt : x1 < x0 + 1 := Nat.blt_eq.mp hbl
      have hz : x1 - x0 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ hlt)
      have hsz : sieved (x0 + 1) (x1 - x0) = 0 := by rw [hz, sieved_eq]; simp [packed, word]
      rw [hsz, halveQ_zero]
    · have hblf : Nat.blt x1 (x0 + 1) = false := Bool.eq_false_iff.mpr hbl
      rw [hblf, if_neg Bool.false_ne_true]
      generalize sieved (x0 + 1) (x1 - x0) = Z
      by_cases hz : Z = 0
      · subst hz; simp [halveQ_zero]
      · rw [beq_zero_false hz]
        exact evalK_eq hk (x0 + 1) E Z
  · have hout : t < 29580 ∨ 164086 < t := by unfold rangeTile at ht; omega
    have ht_bool : (Nat.blt t 29580 || Nat.blt 164086 t) = true := by
      rcases hout with h1 | h2
      · simp [Nat.blt_eq.mpr h1]
      · simp [Nat.blt_eq.mpr h2]
    unfold rawQ
    rw [if_pos ht_bool]
    symm
    change word _ _ _ = 0
    apply Finset.sum_eq_zero
    intro i hi
    have hip := Finset.mem_range.mp hi
    have hz : packed 8 (4 * 2 ^ k) (fun r => cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i)) = 0 := by
      change word _ _ _ = 0
      apply Finset.sum_eq_zero
      intro r _
      change cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i) * _ = 0
      rw [cntQ_zero_out hk hip hout, Nat.zero_mul]
    change packed 8 (4 * 2 ^ k) (fun r => cntQ (4 * 2 ^ k) (2 ^ k) r ((512 / 2 ^ k) * t + i)) * _ = 0
    rw [hz, Nat.zero_mul]

-- Shared 5-modulus binary tree (top-level, mask-free e, bit-shift 3, bitwise mod q)
theorem halveQ_mod_e (k d : ℕ) : ∀ s e z,
    halveQ k d s (e % 2 ^ (32 * 2 ^ d)) z = halveQ k d s e z := by
  induction d with
  | zero =>
    intro s e z
    simp [halveQ]
  | succ d ih =>
    intro s e z
    rw [halveQ, halveQ]
    split_ifs with hlt
    · rfl
    · have hdiv32 : 2 ^ 32 ∣ 2 ^ (32 * 2 ^ d) := Nat.pow_dvd_pow 2 (by have := Nat.two_pow_pos d; omega)
      have hed : 2 ^ (32 * 2 ^ (d + 1)) = 2 ^ (32 * 2 ^ d) * 2 ^ (32 * 2 ^ d) := by
        rw [pow_succ]; ring_nf
      have hmod1 : (e % 2 ^ (32 * 2 ^ (d + 1))) % (1 <<< (32 * (1 <<< d))) =
          e % (1 <<< (32 * (1 <<< d))) := by
        rw [Nat.one_shiftLeft d, Nat.one_shiftLeft (32 * 2 ^ d), hed]
        exact Nat.mod_mod_of_dvd e (dvd_mul_right _ _)
      have hshr : (e % 2 ^ (32 * 2 ^ (d + 1))) >>> (32 * (1 <<< d)) =
          (e >>> (32 * (1 <<< d))) % 2 ^ (32 * 2 ^ d) := by
        rw [Nat.one_shiftLeft d, hed, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.mod_mul_right_div_self]
      have hmod32 : (((e >>> (32 * (1 <<< d))) % 2 ^ (32 * 2 ^ d)) % (1 <<< 32)) =
          ((e >>> (32 * (1 <<< d))) % (1 <<< 32)) := by
        rw [Nat.one_shiftLeft 32]
        exact Nat.mod_mod_of_dvd _ hdiv32
      dsimp only
      rw [Nat.add_sub_cancel, hshr, hmod32, hmod1]
      rw [Nat.one_shiftLeft d, ih _ _ _]

private theorem land_two_pow_sub_one (x k : ℕ) : Nat.land x (2 ^ k - 1) = x % 2 ^ k := by
  change x &&& (2 ^ k - 1) = _
  exact Nat.and_two_pow_sub_one_eq_mod x k

private theorem shl3_eq_mul8 (x : ℕ) : Nat.shiftLeft x 3 = Nat.mul 8 x := by
  change x <<< 3 = 8 * x
  rw [Nat.shiftLeft_eq, show (2 : ℕ) ^ 3 = 8 by decide, Nat.mul_comm]

def sh1_m (s e z : ℕ) : ℕ :=
  match Nat.beq z 0 with
  | true => 0
  | false =>
    let m1 := Nat.add (Nat.land (Nat.shiftRight e 32) 4294967295) 1
    let b1 := Nat.shiftLeft (Nat.sub m1 s) 3
    let z1 := Nat.shiftRight z b1
    let z0 := Nat.sub z (Nat.shiftLeft z1 b1)
    Nat.add (Nat.mod (Nat.shiftLeft z0 (Nat.shiftLeft (Nat.land s 3) 3)) mod4Mask)
            (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z1 (Nat.shiftLeft (Nat.land m1 3) 3)) mod4Mask) 32)

theorem sh1_m_eq (s e z : ℕ) : sh1_m s e z = halveQ 0 1 s e z := by
  have hL3 : ∀ x, Nat.land x 3 = Nat.mod x 4 := fun x => by
    rw [show (3 : ℕ) = 2 ^ 2 - 1 by decide, land_two_pow_sub_one]; rfl
  unfold sh1_m
  by_cases hz : z = 0
  · subst hz; simp [halveQ_zero]
  · rw [beq_zero_false hz]
    dsimp only
    simp only [shl3_eq_mul8, hL3]
    rw [← k1_4U_eq s e z, k1_4U, beq_zero_false hz]

def sh2_m (s1 e1 z1 : ℕ) : ℕ × ℕ :=
  match Nat.beq z1 0 with
  | true => (0, 0)
  | false =>
    let eH2 := Nat.shiftRight e1 64
    let m2  := Nat.add (Nat.land eH2 4294967295) 1
    let b2  := Nat.shiftLeft (Nat.sub m2 s1) 3
    let zR2 := Nat.shiftRight z1 b2
    let zL2 := Nat.sub z1 (Nat.shiftLeft zR2 b2)
    let r8 := Nat.add (Nat.mod (Nat.shiftLeft zL2 (Nat.shiftLeft (Nat.land s1 7) 3)) mod8Mask)
                      (Nat.shiftLeft (Nat.mod (Nat.shiftLeft zR2 (Nat.shiftLeft (Nat.land m2 7) 3)) mod8Mask) 64)
    let r4 := Nat.add (sh1_m s1 e1 zL2) (Nat.shiftLeft (sh1_m m2 eH2 zR2) 64)
    (r4, r8)

theorem sh2_m_eq (s e z : ℕ) : sh2_m s e z = (halveQ 0 2 s e z, halveQ 1 2 s e z) := by
  have hL7 : ∀ x, Nat.land x 7 = Nat.mod x 8 := fun x => by
    rw [show (7 : ℕ) = 2 ^ 3 - 1 by decide, land_two_pow_sub_one]; rfl
  unfold sh2_m
  by_cases hz : z = 0
  · subst hz; simp [halveQ_zero]
  · rw [beq_zero_false hz]
    dsimp only
    simp only [shl3_eq_mul8, hL7, sh1_m_eq]
    have h4 : halveQ 0 2 s e z =
        Nat.add (halveQ 0 1 s e (Nat.sub z (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1) s))) (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1) s)))))
                (Nat.shiftLeft (halveQ 0 1 (Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1) (Nat.shiftRight e 64) (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1) s)))) 64) := by
      rw [halveQ, dif_neg (by decide : ¬ 2 ≤ 0)]
      dsimp only
      rw [show 2 - 1 = 1 by rfl, show (1 <<< 1 : ℕ) = 2 by decide,
        show 32 * 2 = 64 by rfl, m32_mask_eq, mask_mod, sub_shl_shr_eq_mod,
        Nat.one_shiftLeft 64, show (64 : ℕ) = 32 * 2 ^ 1 by rfl, halveQ_mod_e 0 1]
      rfl
    have h8 : Nat.add (Nat.mod (Nat.shiftLeft (Nat.sub z (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1) s))) (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1) s)))) (Nat.mul 8 (Nat.mod s 8))) mod8Mask)
                      (Nat.shiftLeft (Nat.mod (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1) s))) (Nat.mul 8 (Nat.mod (Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1) 8))) mod8Mask) 64) =
        halveQ 1 2 s e z := by
      rw [← k1_8U_eq s e z, k1_8U, beq_zero_false hz]
    exact congrArg₂ Prod.mk h4.symm h8

def sh3_m (s0 e0 z0 : ℕ) : ℕ × ℕ × ℕ :=
  match Nat.beq z0 0 with
  | true => (0, 0, 0)
  | false =>
    let eH4 := Nat.shiftRight e0 128
    let m4  := Nat.add (Nat.land eH4 4294967295) 1
    let b4  := Nat.shiftLeft (Nat.sub m4 s0) 3
    let zR4 := Nat.shiftRight z0 b4
    let zL4 := Nat.sub z0 (Nat.shiftLeft zR4 b4)
    let r16 := Nat.add (Nat.mod (Nat.shiftLeft zL4 (Nat.shiftLeft (Nat.land s0 15) 3)) mod16Mask)
                       (Nat.shiftLeft (Nat.mod (Nat.shiftLeft zR4 (Nat.shiftLeft (Nat.land m4 15) 3)) mod16Mask) 128)
    match sh2_m s0 e0 zL4, sh2_m m4 eH4 zR4 with
    | (a1, a2), (b1, b2) =>
      (Nat.add a1 (Nat.shiftLeft b1 128), Nat.add a2 (Nat.shiftLeft b2 128), r16)

theorem sh3_m_eq (s e z : ℕ) :
    sh3_m s e z = (halveQ 0 3 s e z, halveQ 1 3 s e z, halveQ 2 3 s e z) := by
  have hL15 : ∀ x, Nat.land x 15 = Nat.mod x 16 := fun x => by
    rw [show (15 : ℕ) = 2 ^ 4 - 1 by decide, land_two_pow_sub_one]; rfl
  unfold sh3_m
  by_cases hz : z = 0
  · subst hz; simp [halveQ_zero]
  · rw [beq_zero_false hz]
    dsimp only
    simp only [shl3_eq_mul8, hL15, sh2_m_eq]
    have step_k : ∀ k ≤ 1,
        Nat.add (halveQ k 2 s e (Nat.sub z (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 128) 4294967295) 1) s))) (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 128) 4294967295) 1) s)))))
                (Nat.shiftLeft (halveQ k 2 (Nat.add (Nat.land (Nat.shiftRight e 128) 4294967295) 1) (Nat.shiftRight e 128) (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 128) 4294967295) 1) s)))) 128)
        = halveQ k 3 s e z := by
      intro k hk
      conv_rhs => rw [halveQ, dif_neg (by omega : ¬ 3 ≤ k)]
      dsimp only
      rw [show 3 - 1 = 2 by rfl, show (1 <<< 2 : ℕ) = 4 by decide,
        show 32 * 4 = 128 by rfl, m32_mask_eq, mask_mod, sub_shl_shr_eq_mod,
        Nat.one_shiftLeft 128, show (128 : ℕ) = 32 * 2 ^ 2 by rfl, halveQ_mod_e k 2]
      rfl
    have h16 : halveQ 2 3 s e z =
        Nat.add (Nat.mod (Nat.shiftLeft (Nat.sub z (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 128) 4294967295) 1) s))) (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 128) 4294967295) 1) s)))) (Nat.mul 8 (Nat.mod s 16))) mod16Mask)
                (Nat.shiftLeft (Nat.mod (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 128) 4294967295) 1) s))) (Nat.mul 8 (Nat.mod (Nat.add (Nat.land (Nat.shiftRight e 128) 4294967295) 1) 16))) mod16Mask) 128) := by
      rw [halveQ, dif_neg (by decide : ¬ 3 ≤ 2)]
      dsimp only
      rw [show 3 - 1 = 2 by rfl, show (1 <<< 2 : ℕ) = 4 by decide, show 32 * 4 = 128 by rfl,
        ← base_k0_eq 2 16 mod16Mask rfl m16_eq, ← base_k0_eq 2 16 mod16Mask rfl m16_eq,
        m32_mask_eq, mask_mod, sub_shl_shr_eq_mod]; rfl
    exact congrArg₂ Prod.mk (step_k 0 (by omega)) (congrArg₂ Prod.mk (step_k 1 (by omega)) h16.symm)

def sh4_m (s e z : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match Nat.beq z 0 with
  | true => (0, 0, 0, 0, 0)
  | false =>
    let r64 := Nat.mod (Nat.shiftLeft z (Nat.shiftLeft (Nat.land s 63) 3)) mod64Mask
    let eH8 := Nat.shiftRight e 256
    let m8  := Nat.add (Nat.land eH8 4294967295) 1
    let b8  := Nat.shiftLeft (Nat.sub m8 s) 3
    let zR8 := Nat.shiftRight z b8
    let zL8 := Nat.sub z (Nat.shiftLeft zR8 b8)
    let r32 := Nat.add (Nat.mod (Nat.shiftLeft zL8 (Nat.shiftLeft (Nat.land s 31) 3)) mod32Mask)
                       (Nat.shiftLeft (Nat.mod (Nat.shiftLeft zR8 (Nat.shiftLeft (Nat.land m8 31) 3)) mod32Mask) 256)
    match sh3_m s e zL8, sh3_m m8 eH8 zR8 with
    | (l1, l2, l3), (r1, r2, r3) =>
      (Nat.add l1 (Nat.shiftLeft r1 256),
       Nat.add l2 (Nat.shiftLeft r2 256),
       Nat.add l3 (Nat.shiftLeft r3 256),
       r32, r64)

theorem sh4_m_eq (s e z : ℕ) :
    sh4_m s e z = (halveQ 0 4 s e z, halveQ 1 4 s e z, halveQ 2 4 s e z, halveQ 3 4 s e z, halveQ 4 4 s e z) := by
  have hL31 : ∀ x, Nat.land x 31 = Nat.mod x 32 := fun x => by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 by decide, land_two_pow_sub_one]; rfl
  have hL63 : ∀ x, Nat.land x 63 = Nat.mod x 64 := fun x => by
    rw [show (63 : ℕ) = 2 ^ 6 - 1 by decide, land_two_pow_sub_one]; rfl
  unfold sh4_m
  by_cases hz : z = 0
  · subst hz; simp [halveQ_zero]
  · rw [beq_zero_false hz]
    dsimp only
    simp only [shl3_eq_mul8, hL31, hL63, sh3_m_eq]
    have step_k : ∀ k ≤ 2,
        Nat.add (halveQ k 3 s e (Nat.sub z (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 256) 4294967295) 1) s))) (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 256) 4294967295) 1) s)))))
                (Nat.shiftLeft (halveQ k 3 (Nat.add (Nat.land (Nat.shiftRight e 256) 4294967295) 1) (Nat.shiftRight e 256) (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 256) 4294967295) 1) s)))) 256)
        = halveQ k 4 s e z := by
      intro k hk
      conv_rhs => rw [halveQ, dif_neg (by omega : ¬ 4 ≤ k)]
      dsimp only
      rw [show 4 - 1 = 3 by rfl, show (1 <<< 3 : ℕ) = 8 by decide,
        show 32 * 8 = 256 by rfl, m32_mask_eq, mask_mod, sub_shl_shr_eq_mod,
        Nat.one_shiftLeft 256, show (256 : ℕ) = 32 * 2 ^ 3 by rfl, halveQ_mod_e k 3]
      rfl
    have h32 : halveQ 3 4 s e z =
        Nat.add (Nat.mod (Nat.shiftLeft (Nat.sub z (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 256) 4294967295) 1) s))) (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 256) 4294967295) 1) s)))) (Nat.mul 8 (Nat.mod s 32))) mod32Mask)
                (Nat.shiftLeft (Nat.mod (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e 256) 4294967295) 1) s))) (Nat.mul 8 (Nat.mod (Nat.add (Nat.land (Nat.shiftRight e 256) 4294967295) 1) 32))) mod32Mask) 256) := by
      rw [halveQ, dif_neg (by decide : ¬ 4 ≤ 3)]
      dsimp only
      rw [show 4 - 1 = 3 by rfl, show (1 <<< 3 : ℕ) = 8 by decide, show 32 * 8 = 256 by rfl,
        ← base_k0_eq 3 32 mod32Mask rfl m32_eq, ← base_k0_eq 3 32 mod32Mask rfl m32_eq,
        m32_mask_eq, mask_mod, sub_shl_shr_eq_mod]; rfl
    have h64 : halveQ 4 4 s e z = Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 64))) mod64Mask :=
      (base_k0_eq 4 64 mod64Mask rfl m64_eq s e z).symm
    exact congrArg₂ Prod.mk (step_k 0 (by omega))
      (congrArg₂ Prod.mk (step_k 1 (by omega))
        (congrArg₂ Prod.mk (step_k 2 (by omega))
          (congrArg₂ Prod.mk h32.symm h64.symm)))

def stepAll5_m (sh : ℕ) (rec : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ) (s e z : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match Nat.beq z 0 with
  | true => (0, 0, 0, 0, 0)
  | false =>
    let u := Nat.shiftRight e sh
    let m := Nat.add (Nat.land u 4294967295) 1
    let b := Nat.shiftLeft (Nat.sub m s) 3
    let zR := Nat.shiftRight z b
    let zL := Nat.sub z (Nat.shiftLeft zR b)
    match rec s e zL, rec m u zR with
    | (l1, l2, l3, l4, l5), (r1, r2, r3, r4, r5) =>
      (Nat.add l1 (Nat.shiftLeft r1 sh),
       Nat.add l2 (Nat.shiftLeft r2 sh),
       Nat.add l3 (Nat.shiftLeft r3 sh),
       Nat.add l4 (Nat.shiftLeft r4 sh),
       Nat.add l5 (Nat.shiftLeft r5 sh))

theorem stepAll5_m_eq (d sh n : ℕ) (hd : 4 ≤ d) (hn : n = 2 ^ d) (hsh : sh = 32 * n)
    (rec : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ)
    (hr : ∀ s e z, rec s e z = (halveQ 0 d s e z, halveQ 1 d s e z, halveQ 2 d s e z, halveQ 3 d s e z, halveQ 4 d s e z))
    (s e z : ℕ) :
    stepAll5_m sh rec s e z =
      (halveQ 0 (d + 1) s e z, halveQ 1 (d + 1) s e z, halveQ 2 (d + 1) s e z, halveQ 3 (d + 1) s e z, halveQ 4 (d + 1) s e z) := by
  unfold stepAll5_m
  by_cases hz : z = 0
  · subst hz; simp [halveQ_zero]
  · rw [beq_zero_false hz]
    dsimp only
    rw [shl3_eq_mul8, hr, hr]
    dsimp only
    have step_k : ∀ k ≤ 4,
        Nat.add (halveQ k d s e (Nat.sub z (Nat.shiftLeft (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e sh) 4294967295) 1) s))) (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e sh) 4294967295) 1) s)))))
                (Nat.shiftLeft (halveQ k d (Nat.add (Nat.land (Nat.shiftRight e sh) 4294967295) 1) (Nat.shiftRight e sh) (Nat.shiftRight z (Nat.mul 8 (Nat.sub (Nat.add (Nat.land (Nat.shiftRight e sh) 4294967295) 1) s)))) sh)
        = halveQ k (d + 1) s e z := by
      intro k hk
      conv_rhs => rw [halveQ, dif_neg (by omega : ¬ d + 1 ≤ k)]
      dsimp only
      rw [Nat.add_sub_cancel, Nat.one_shiftLeft d, ← hn, m32_mask_eq, mask_mod, sub_shl_shr_eq_mod,
        ← hsh, Nat.one_shiftLeft sh, hsh, hn, halveQ_mod_e k d]
      rfl
    exact congrArg₂ Prod.mk (step_k 0 (by omega))
      (congrArg₂ Prod.mk (step_k 1 (by omega))
        (congrArg₂ Prod.mk (step_k 2 (by omega))
          (congrArg₂ Prod.mk (step_k 3 (by omega)) (step_k 4 (by omega)))))

def sh5_m := stepAll5_m 512 sh4_m
def sh6_m := stepAll5_m 1024 sh5_m
def sh7_m := stepAll5_m 2048 sh6_m
def sh8_m := stepAll5_m 4096 sh7_m
def sh9_m := stepAll5_m 8192 sh8_m

theorem sh9_m_eq (s e z : ℕ) :
    sh9_m s e z = (halveQ 0 9 s e z, halveQ 1 9 s e z, halveQ 2 9 s e z, halveQ 3 9 s e z, halveQ 4 9 s e z) := by
  have h5 := stepAll5_m_eq 4 512 16 (by decide) rfl rfl sh4_m sh4_m_eq
  have h6 := stepAll5_m_eq 5 1024 32 (by decide) rfl rfl sh5_m h5
  have h7 := stepAll5_m_eq 6 2048 64 (by decide) rfl rfl sh6_m h6
  have h8 := stepAll5_m_eq 7 4096 128 (by decide) rfl rfl sh7_m h7
  exact stepAll5_m_eq 8 8192 256 (by decide) rfl rfl sh8_m h8 s e z

def rawAll (t : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  if Nat.blt t 29580 || Nat.blt 164086 t then (0, 0, 0, 0, 0)
  else
    let s := Nat.add (startEdge t) 1
    let u := startEdge (Nat.add t 1)
    if Nat.blt u s then (0, 0, 0, 0, 0)
    else
      let z := sieved s (Nat.sub (Nat.add u 1) s)
      match Nat.beq z 0 with
      | true => (0, 0, 0, 0, 0)
      | false => sh9_m s (ends32 t) z

theorem rawAll_eq (t : ℕ) :
    rawAll t = (rawQ 0 t, rawQ 1 t, rawQ 2 t, rawQ 3 t, rawQ 4 t) := by
  unfold rawAll rawQ
  by_cases h1 : (Nat.blt t 29580 || Nat.blt 164086 t) = true
  · rw [if_pos h1, if_pos h1, if_pos h1, if_pos h1, if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, if_neg h1, if_neg h1, if_neg h1, if_neg h1]
    dsimp only
    by_cases h2 : Nat.blt (startEdge (Nat.add t 1)) (Nat.add (startEdge t) 1) = true
    · rw [if_pos h2, if_pos h2, if_pos h2, if_pos h2, if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg h2, if_neg h2, if_neg h2, if_neg h2]
      generalize sieved (Nat.add (startEdge t) 1) (Nat.sub (Nat.add (startEdge (Nat.add t 1)) 1) (Nat.add (startEdge t) 1)) = z
      by_cases hz : z = 0
      · subst hz; rfl
      · rw [beq_zero_false hz]
        dsimp only
        rw [sh9_m_eq,
          evalK_eq (by decide : 0 ≤ 4), evalK_eq (by decide : 1 ≤ 4),
          evalK_eq (by decide : 2 ≤ 4), evalK_eq (by decide : 3 ≤ 4),
          evalK_eq (by decide : 4 ≤ 4)]

end Ap2PowHistTile
end
