import Conjectures.Legendre.RichertWeightFloor.GridIndex
import Mathlib

section PackCorePart

open Finset

namespace LegendreFloor.Pack

/-- u is a natural number with n base 2^w digits, described by f. -/
def Holds (w n u : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < n, f i < 2 ^ w) ∧ u = ∑ i ∈ range n, f i * 2 ^ (w * i)

def digit (w u i : ℕ) : ℕ := Nat.mod (u >>> (w * i)) (2 ^ w)

def ones (w n : ℕ) : ℕ := ((1 <<< (w * n)) - 1) / ((1 <<< w) - 1)

end LegendreFloor.Pack

end PackCorePart

section PackArithPart

open Finset

namespace LegendreFloor.Pack

variable {w n u v : ℕ} {f g : ℕ → ℕ}

theorem Holds.add (a : Holds w n u f) (b : Holds w n v g)
    (h : ∀ i < n, f i + g i < 2 ^ w) :
    Holds w n (u + v) (fun i => f i + g i) := by
  refine ⟨h, ?_⟩
  rw [a.2, b.2]
  simp only [add_mul, sum_add_distrib]

theorem Holds.sub (a : Holds w n u f) (b : Holds w n v g)
    (h : ∀ i < n, g i ≤ f i) :
    Holds w n (u - v) (fun i => f i - g i) := by
  refine ⟨fun i hi => (Nat.sub_le _ _).trans_lt (a.1 i hi), ?_⟩
  rw [a.2, b.2]
  simp only [Nat.sub_mul]
  exact (sum_tsub_distrib _ fun i hi => Nat.mul_le_mul_right _ (h i (mem_range.mp hi))).symm

theorem Holds.const_mul (a : Holds w n u f) (c : ℕ)
    (h : ∀ i < n, c * f i < 2 ^ w) :
    Holds w n (c * u) (fun i => c * f i) := by
  refine ⟨h, ?_⟩
  rw [a.2, mul_sum]
  simp only [Nat.mul_assoc]

private lemma pack_sum_lt (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) :
    (∑ i ∈ range n, f i * 2 ^ (w * i)) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hp := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hd : 1 + f n ≤ 2 ^ w := by
      have := hf n (Nat.lt_succ_self n)
      omega
    calc
      _ < 2 ^ (w * n) + f n * 2 ^ (w * n) := Nat.add_lt_add_right hp _
      _ = (1 + f n) * 2 ^ (w * n) := by simp only [add_mul, one_mul]
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ hd
      _ = _ := by rw [Nat.mul_succ, pow_add, Nat.mul_comm]

private lemma pack_sum_split (a : Holds w n u f) {k : ℕ} (hk : k ≤ n) :
    u = (∑ i ∈ range k, f i * 2 ^ (w * i)) +
      2 ^ (w * k) * ∑ i ∈ range (n - k), f (i + k) * 2 ^ (w * i) := by
  rw [a.2]
  nth_rw 1 [← Nat.add_sub_of_le hk]
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm k i, Nat.mul_add, pow_add]
  ac_rfl

private lemma pack_sum_extend {k l w : ℕ} (hkl : k ≤ l) (f : ℕ → ℕ) :
    (∑ i ∈ range k, f i * 2 ^ (w * i)) =
      ∑ i ∈ range l, (if i < k then f i else 0) * 2 ^ (w * i) := by
  calc
    _ = ∑ i ∈ range k, (if i < k then f i else 0) * 2 ^ (w * i) :=
      sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]
    _ = _ := sum_subset (range_mono hkl) fun i _ hi => by
      rw [ite_eq_right (fun h => hi (mem_range.mpr h)), zero_mul]

theorem Holds.drop (a : Holds w n u f) (k : ℕ) :
    Holds w n (u >>> (w * k)) (fun i => if i + k < n then f (i + k) else 0) := by
  refine ⟨fun i _ => ?_, ?_⟩
  · dsimp only
    split
    · exact a.1 _ (by assumption)
    · exact Nat.two_pow_pos w
  · rw [Nat.shiftRight_eq_div_pow]
    by_cases hk : k ≤ n
    · have hsmall := pack_sum_lt w k f (fun i hi => a.1 i (hi.trans_le hk))
      rw [pack_sum_split a hk, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hsmall, zero_add,
        pack_sum_extend (Nat.sub_le n k) (fun i => f (i + k))]
      refine sum_congr rfl fun i _ => ?_
      simp only [show (i < n - k) ↔ i + k < n by omega]
    · have hu : u < 2 ^ (w * k) := by
        rw [a.2]
        exact (pack_sum_lt w n f a.1).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (by omega)))
      rw [Nat.div_eq_of_lt hu]
      symm
      refine sum_eq_zero fun i _ => ?_
      simp only [ite_eq_right (show ¬i + k < n by omega), zero_mul]

theorem Holds.take (a : Holds w n u f) (k : ℕ) :
    Holds w k (Nat.mod u (1 <<< (w * k))) (fun i => if i < n then f i else 0) := by
  refine ⟨fun i _ => ?_, ?_⟩
  · dsimp only
    split
    · exact a.1 _ (by assumption)
    · exact Nat.two_pow_pos w
  · change u % (1 <<< (w * k)) = _
    rw [Nat.shiftLeft_eq, one_mul]
    by_cases hk : k ≤ n
    · have hsmall := pack_sum_lt w k f (fun i hi => a.1 i (hi.trans_le hk))
      rw [pack_sum_split a hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
      refine sum_congr rfl fun i hi => ?_
      simp only [ite_eq_left ((mem_range.mp hi).trans_le hk)]
    · have hu : u < 2 ^ (w * k) := by
        rw [a.2]
        exact (pack_sum_lt w n f a.1).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (by omega)))
      rw [Nat.mod_eq_of_lt hu, a.2]
      exact pack_sum_extend (by omega) f

end LegendreFloor.Pack

end PackArithPart

section PackBasicPart

open Finset

namespace LegendreFloor.Pack

private theorem sum_digits_succ (w n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (n + 1), f i * 2 ^ (w * i)) =
      f 0 + 2 ^ w * ∑ i ∈ range n, f (i + 1) * 2 ^ (w * i) := by
  rw [sum_range_succ', mul_sum]
  simp only [mul_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_succ, pow_add]
  ac_rfl

private theorem digit_zero (w u : ℕ) : digit w u 0 = u % (2 ^ w) := by
  change (u >>> (w * 0)) % (2 ^ w) = u % (2 ^ w)
  simp [Nat.shiftRight_eq_div_pow]

private theorem digit_succ (w u i : ℕ) : digit w u (i + 1) = digit w (u / 2 ^ w) i := by
  simp only [digit, Nat.shiftRight_eq_div_pow, Nat.mul_succ, pow_add, Nat.div_div_eq_div_mul]
  rw [mul_comm (2 ^ (w * i)) (2 ^ w)]

theorem Holds.digit_eq {w n u : ℕ} {f : ℕ → ℕ} (h : Holds w n u f)
    {i : ℕ} (hi : i < n) : digit w u i = f i := by
  induction n generalizing u f i with
  | zero => omega
  | succ n ih =>
    let v := ∑ j ∈ range n, f (j + 1) * 2 ^ (w * j)
    have hu : u = f 0 + 2 ^ w * v := h.2.trans (sum_digits_succ w n f)
    have hb : 0 < 2 ^ w := Nat.two_pow_pos _
    have hf₀ : f 0 < 2 ^ w := h.1 0 (Nat.zero_lt_succ _)
    cases i with
    | zero => rw [digit_zero, hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf₀]
    | succ i =>
      have huv : u / 2 ^ w = v := by
        rw [hu, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hf₀, zero_add]
      rw [digit_succ, huv]
      exact ih ⟨fun j hj => h.1 (j + 1) (Nat.succ_lt_succ hj), rfl⟩ (Nat.lt_of_succ_lt_succ hi)

theorem Holds.lt {w n u : ℕ} {f : ℕ → ℕ} (h : Holds w n u f) : u < 2 ^ (w * n) := by
  induction n generalizing u f with
  | zero => simp_all [Holds]
  | succ n ih =>
    let v := ∑ j ∈ range n, f (j + 1) * 2 ^ (w * j)
    have hu : u = f 0 + 2 ^ w * v := h.2.trans (sum_digits_succ w n f)
    have hv := ih (u := v) (f := fun j => f (j + 1))
      ⟨fun j hj => h.1 (j + 1) (Nat.succ_lt_succ hj), rfl⟩
    have hf₀ := h.1 0 (Nat.zero_lt_succ n)
    calc
      u < 2 ^ w * (v + 1) := by rw [hu, Nat.mul_succ]; omega
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hv)
      _ = 2 ^ (w * (n + 1)) := by rw [Nat.mul_succ, pow_add, mul_comm]

theorem of_digits {w n u : ℕ} {f : ℕ → ℕ} (hu : u < 2 ^ (w * n))
    (hf : ∀ i < n, digit w u i = f i) : Holds w n u f := by
  induction n generalizing u f with
  | zero =>
    have hu₀ : u = 0 := by simpa using hu
    simp [Holds, hu₀]
  | succ n ih =>
    have hb : 0 < 2 ^ w := Nat.two_pow_pos _
    have hu' : u / 2 ^ w < 2 ^ (w * n) := by
      apply (Nat.div_lt_iff_lt_mul hb).2
      simpa only [Nat.mul_succ, pow_add] using hu
    have hf' : ∀ i < n, digit w (u / 2 ^ w) i = f (i + 1) := by
      intro i hi
      rw [← digit_succ]
      exact hf (i + 1) (Nat.succ_lt_succ hi)
    have hprev := ih hu' hf'
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← hf i hi]
      exact Nat.mod_lt _ hb
    · have h₀ := hf 0 (Nat.zero_lt_succ n)
      rw [digit_zero] at h₀
      rw [sum_digits_succ, ← hprev.2, ← h₀, Nat.mod_add_div]

theorem holds_ones {w : ℕ} (hw : 0 < w) (n : ℕ) : Holds w n (ones w n) (fun _ => 1) := by
  have hb : 1 < 2 ^ w := one_lt_pow₀ (by norm_num) hw.ne'
  refine ⟨fun _ _ => hb, ?_⟩
  simp only [ones, Nat.shiftLeft_eq, one_mul, pow_mul]
  have hgeom : (∑ i ∈ range n, (2 ^ w : ℕ) ^ i) * (2 ^ w - 1) = (2 ^ w : ℕ) ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih, Nat.mul_sub_left_distrib, mul_one, pow_succ]
      have hpow : 0 < (2 ^ w : ℕ) ^ n := by positivity
      have hprod := Nat.mul_le_mul_left ((2 ^ w : ℕ) ^ n) hb.le
      simp only [Nat.mul_one] at hprod
      omega
  rw [← hgeom]
  exact Nat.mul_div_left _ (Nat.sub_pos_of_lt hb)

end LegendreFloor.Pack

end PackBasicPart

section PackBitsPart

open Finset

namespace LegendreFloor.Pack

private theorem testBit_digit (w u i j : ℕ) :
    (digit w u i).testBit j = (decide (j < w) && u.testBit (w * i + j)) := by
  change ((u >>> (w * i)) % (2 ^ w)).testBit j =
    (decide (j < w) && u.testBit (w * i + j))
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem Holds.band {w n u v : ℕ} {f g : ℕ → ℕ}
    (a : Holds w n u f) (b : Holds w n v g) :
    Holds w n (u &&& v) (fun i => f i &&& g i) := by
  apply of_digits (Nat.and_lt_two_pow _ b.lt)
  intro i hi
  rw [← a.digit_eq hi, ← b.digit_eq hi]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_digit, Nat.testBit_and]
  cases decide (j < w) <;> rfl

theorem Holds.bor {w n u v : ℕ} {f g : ℕ → ℕ}
    (a : Holds w n u f) (b : Holds w n v g) :
    Holds w n (u ||| v) (fun i => f i ||| g i) := by
  apply of_digits (Nat.or_lt_two_pow a.lt b.lt)
  intro i hi
  rw [← a.digit_eq hi, ← b.digit_eq hi]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_digit, Nat.testBit_or]
  cases decide (j < w) <;> rfl

theorem Holds.bxor {w n u v : ℕ} {f g : ℕ → ℕ}
    (a : Holds w n u f) (b : Holds w n v g) :
    Holds w n (u ^^^ v) (fun i => f i ^^^ g i) := by
  apply of_digits (Nat.xor_lt_two_pow a.lt b.lt)
  intro i hi
  rw [← a.digit_eq hi, ← b.digit_eq hi]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_digit, Nat.testBit_xor]
  cases decide (j < w) <;> rfl

private theorem mask_holds {w : ℕ} (hw : 0 < w) (n : ℕ) {k : ℕ} :
    Holds w n (((1 <<< (w - k)) - 1) * ones w n) (fun _ => (1 <<< (w - k)) - 1) := by
  have hmask : (1 <<< (w - k)) - 1 < 2 ^ w := by
    rw [Nat.shiftLeft_eq, one_mul]
    have hle : 2 ^ (w - k) ≤ (2 : ℕ) ^ w :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le w k)
    have hp := Nat.two_pow_pos (w - k)
    omega
  refine ⟨fun _ _ => hmask, ?_⟩
  rw [(holds_ones hw n).2, mul_sum]
  simp only [one_mul]

theorem Holds.shr {w n u : ℕ} {f : ℕ → ℕ}
    (a : Holds w n u f) (hw : 0 < w) {k : ℕ} (hk : k ≤ w) :
    Holds w n ((u >>> k) &&& (((1 <<< (w - k)) - 1) * ones w n))
      (fun i => f i >>> k) := by
  simp only [Nat.shiftLeft_eq, one_mul]
  have hm := mask_holds (k := k) hw n
  simp only [Nat.shiftLeft_eq, one_mul] at hm
  apply of_digits (Nat.and_lt_two_pow _ hm.lt)
  intro i hi
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < w - k
  · have hj : j < w := h.trans_le (Nat.sub_le w k)
    have hkj : k + j < w := by omega
    have hx := congrArg (fun z : ℕ => z.testBit (k + j)) (a.digit_eq hi)
    have hy := congrArg (fun z : ℕ => z.testBit j) (hm.digit_eq hi)
    simp only [testBit_digit, hkj, decide_true, Bool.true_and] at hx
    simp only [testBit_digit, hj, decide_true, Bool.true_and,
      Nat.testBit_two_pow_sub_one, h] at hy
    simp only [testBit_digit, Nat.testBit_and, Nat.testBit_shiftRight, hj, decide_true,
      Bool.true_and, hy, Bool.and_true]
    rw [← hx]
    congr 1
    ac_rfl
  · have hkj : w ≤ k + j := by omega
    have hz := Nat.testBit_lt_two_pow ((a.1 i hi).trans_le
      (Nat.pow_le_pow_right (by decide) hkj))
    by_cases hj : j < w
    · have hy := congrArg (fun z : ℕ => z.testBit j) (hm.digit_eq hi)
      simp only [testBit_digit, hj, decide_true, Bool.true_and,
        Nat.testBit_two_pow_sub_one, h, decide_false] at hy
      simp only [testBit_digit, Nat.testBit_and, Nat.testBit_shiftRight, hj, decide_true,
        hy, Bool.and_false, hz]
    · simp only [testBit_digit, Nat.testBit_shiftRight, hj, decide_false, Bool.false_and, hz]

end LegendreFloor.Pack

end PackBitsPart

section PackSlicePart

open Finset

namespace LegendreFloor.Pack

def sectionBits (w a n u : ℕ) : ℕ := (u >>> (w * a)) &&& ((1 <<< (w * n)) - 1)

def glue (w n u v : ℕ) : ℕ := u + (v <<< (w * n))

variable {w n k u v : ℕ} {f g : ℕ → ℕ}

theorem Holds.congr (a : Holds w n u f) (h : ∀ i < n, f i = g i) :
    Holds w n u g := by
  refine ⟨fun i hi => h i hi ▸ a.1 i hi, a.2.trans ?_⟩
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem Holds.slice (h : Holds w n u f) (a k : ℕ) (hak : a + k ≤ n) :
    Holds w k (sectionBits w a k u) (fun i => f (a + i)) := by
  have hbits : sectionBits w a k u = Nat.mod (u >>> (w * a)) (1 <<< (w * k)) := by
    simp only [sectionBits, Nat.shiftLeft_eq, one_mul]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  rw [hbits]
  apply ((h.drop a).take k).congr
  intro i hi
  rw [ite_eq_left (show i < n by omega), ite_eq_left (show i + a < n by omega), Nat.add_comm i a]

theorem Holds.glue (a : Holds w n u f) (b : Holds w k v g) :
    Holds w (n + k) (glue w n u v) (fun i => if i < n then f i else g (i - n)) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · dsimp only
    split
    · exact a.1 _ (by assumption)
    · exact b.1 _ (by omega)
  · rw [LegendreFloor.Pack.glue, Nat.shiftLeft_eq, a.2, b.2, sum_mul, sum_range_add]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      simp only [ite_eq_left (mem_range.mp hi)]
    · refine sum_congr rfl fun i _ => ?_
      simp only [ite_eq_right (show ¬n + i < n by omega), Nat.add_sub_cancel_left,
        Nat.mul_add, pow_add]
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (w * i)) (2 ^ (w * n))]

end LegendreFloor.Pack

end PackSlicePart

section GridSeedPart

namespace LegendreFloor.Grid

open Pack

private def seedBlock : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => if n = 0 then 0 else first a
  | depth+1, a, n =>
    if n ≤ 1 then
      if n = 0 then 0 else first a
    else
      let k := n / 2
      glue 64 k (seedBlock depth a k) (seedBlock depth (a+k) (n-k))

def seed : ℕ := seedBlock 16 0 N

theorem first_le_top (d : ℕ) : first d ≤ top K := by
  unfold first startVal init
  split
  · decide
  · split
    · decide
    · exact le_rfl

private theorem holds_seedLeaf (a n : ℕ) (hn : n ≤ 1) :
    Holds 64 n (if n = 0 then 0 else first a) (fun i => first (a+i)) := by
  have hword : first a < 2^64 := (first_le_top a).trans_lt (by decide)
  interval_cases n
  · simp [Holds]
  · simpa [Holds] using hword

private theorem holds_seedBlock (depth a n : ℕ) (hn : n ≤ 2^depth) :
    Holds 64 n (seedBlock depth a n) (fun i => first (a+i)) := by
  induction depth generalizing a n with
  | zero =>
    simpa only [seedBlock] using holds_seedLeaf a n (by simpa using hn)
  | succ depth ih =>
    rw [seedBlock]
    split
    next hsmall => exact holds_seedLeaf a n hsmall
    next =>
      let k := n / 2
      have hk₀ : k ≤ n := Nat.div_le_self _ _
      have hn' : n ≤ 2^depth * 2 := by simpa only [pow_succ] using hn
      have hk : k ≤ 2^depth := by dsimp [k]; omega
      have hl : n-k ≤ 2^depth := by dsimp [k]; omega
      have hg := (ih a k hk).glue (ih (a+k) (n-k) hl)
      have hh := hg.congr (g := fun i => first (a+i)) (by
        intro i hi
        split
        · rfl
        · congr 1
          omega)
      simpa only [Nat.add_sub_of_le hk₀] using hh

theorem holds_seed : Holds 64 N seed first := by
  simpa only [seed, zero_add] using holds_seedBlock 16 0 N (by decide)

end LegendreFloor.Grid

end GridSeedPart

section PackOrderPart

namespace LegendreFloor.Pack

/-- Compute the truncated difference of every packed word. -/
def posPart (w b n u v : ℕ) : ℕ :=
  let t := (1 <<< b) * ones w n + u - v
  t &&& (((t >>> b) &&& ones w n) * ((1 <<< b) - 1))

def pmin (w b n u v : ℕ) : ℕ := u - posPart w b n u v

def pmax (w b n u v : ℕ) : ℕ := v + posPart w b n u v

private theorem word_posPart (b x y : ℕ) (hx : x < 2 ^ b) (hy : y < 2 ^ b) :
    let d := 2 ^ b + x - y
    d &&& ((2 ^ b - 1) * ((d >>> b) &&& 1)) = x - y := by
  intro d
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : y ≤ x
  · have hd : d = x - y + 2 ^ b := by dsimp [d]; omega
    have hsmall : x - y < 2 ^ b := (Nat.sub_le x y).trans_lt hx
    have hq : d / 2 ^ b = 1 := by
      rw [hd]
      simpa only [mul_one, Nat.div_eq_of_lt hsmall, zero_add] using
        Nat.add_mul_div_left (x - y) 1 (Nat.two_pow_pos b)
    rw [hq, show (1 : ℕ) &&& 1 = 1 by decide, mul_one, Nat.and_two_pow_sub_one_eq_mod, hd]
    simpa only [mul_one, Nat.mod_eq_of_lt hsmall] using Nat.add_mul_mod_self_left (x - y) (2 ^ b) 1
  · have hd : d < 2 ^ b := by dsimp [d]; omega
    rw [Nat.div_eq_of_lt hd, Nat.zero_and, mul_zero, Nat.and_zero, Nat.sub_eq_zero_of_le (by omega)]

private theorem word_mask_and_one {b w : ℕ} (hbw : b < w) :
    ((2 : ℕ) ^ (w - b) - 1) &&& 1 = 1 := by
  rw [Nat.and_one_is_mod, show w - b = (w - b - 1) + 1 by omega, pow_succ]
  have hp := Nat.two_pow_pos (w - b - 1)
  omega

private theorem Holds.shr_and_ones {w n t : ℕ} {f : ℕ → ℕ}
    (a : Holds w n t f) {b : ℕ} (hbw : b < w) :
    Holds w n ((t >>> b) &&& ones w n) (fun i => (f i >>> b) &&& 1) := by
  have hw : 0 < w := by omega
  have ho := holds_ones hw n
  let mask := (2 ^ (w - b) - 1) * ones w n
  have hmw : 2 ^ (w - b) - 1 < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le w b))
  have hm : Holds w n mask (fun _ => 2 ^ (w - b) - 1) := by
    simpa only [mul_one] using ho.const_mul (2 ^ (w - b) - 1)
      (fun _ _ => by simpa only [mul_one] using hmw)
  have heq : mask &&& ones w n = ones w n := by
    rw [(hm.band ho).2, ho.2]
    simp only [word_mask_and_one hbw]
  have hs : Holds w n ((t >>> b) &&& mask) (fun i => f i >>> b) := by
    simpa only [mask, Nat.shiftLeft_eq, one_mul] using a.shr hw hbw.le
  simpa only [Nat.land_assoc, heq] using hs.band ho

theorem Holds.posPart {w n u v : ℕ} {f g : ℕ → ℕ}
    (a : Holds w n u f) (c : Holds w n v g) {b : ℕ} (hb : 0 < b) (hbw : b < w)
    (hf : ∀ i < n, f i < 2 ^ b) (hg : ∀ i < n, g i < 2 ^ b) :
    Holds w n (posPart w b n u v) (fun i => f i - g i) := by
  have hw : 0 < w := hb.trans hbw
  let B := 2 ^ b
  have hBw : B < 2 ^ w := Nat.pow_lt_pow_right (by decide) hbw
  have hB2 : B * 2 ≤ 2 ^ w := by
    dsimp only [B]
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hbw
  have hbase : Holds w n (B * ones w n) (fun _ => B) := by
    simpa only [mul_one] using (holds_ones hw n).const_mul B (fun _ _ => by simpa only [mul_one] using hBw)
  have hadd : Holds w n (B * ones w n + u) (fun i => B + f i) :=
    hbase.add a (fun i hi => by have := hf i hi; change f i < B at this; omega)
  let t := B * ones w n + u - v
  let d (i : ℕ) := B + f i - g i
  have ht : Holds w n t d :=
    hadd.sub c (fun i hi => (hg i hi).le.trans (Nat.le_add_right _ _))
  have hshift := ht.shr_and_ones hbw
  have hsmall (i : ℕ) (hi : i < n) : (d i >>> b) &&& 1 ≤ 1 := by
    rw [Nat.and_one_is_mod]
    have := Nat.mod_lt (d i >>> b) (by decide : 0 < 2)
    omega
  have hmask : Holds w n (((t >>> b) &&& ones w n) * (B - 1))
      (fun i => (B - 1) * ((d i >>> b) &&& 1)) := by
    rw [mul_comm]
    apply hshift.const_mul
    intro i hi
    calc
      _ ≤ (B - 1) * 1 := Nat.mul_le_mul_left _ (hsmall i hi)
      _ < 2 ^ w := by simpa only [mul_one] using (Nat.sub_le B 1).trans_lt hBw
  have hpack := ht.band hmask
  unfold LegendreFloor.Pack.posPart
  simp only [Nat.shiftLeft_eq, one_mul]
  change Holds w n (t &&& (((t >>> b) &&& ones w n) * (B - 1))) _
  apply of_digits hpack.lt
  intro i hi
  exact (hpack.digit_eq hi).trans (word_posPart b (f i) (g i) (hf i hi) (hg i hi))

theorem Holds.pmin {w n u v : ℕ} {f g : ℕ → ℕ}
    (a : Holds w n u f) (c : Holds w n v g) {b : ℕ} (hb : 0 < b) (hbw : b < w)
    (hf : ∀ i < n, f i < 2 ^ b) (hg : ∀ i < n, g i < 2 ^ b) :
    Holds w n (pmin w b n u v) (fun i => min (f i) (g i)) := by
  have h := a.sub (a.posPart c hb hbw hf hg) (fun i _ => Nat.sub_le (f i) (g i))
  apply of_digits h.lt
  intro i hi
  rw [h.digit_eq hi]
  omega

theorem Holds.pmax {w n u v : ℕ} {f g : ℕ → ℕ}
    (a : Holds w n u f) (c : Holds w n v g) {b : ℕ} (hb : 0 < b) (hbw : b < w)
    (hf : ∀ i < n, f i < 2 ^ b) (hg : ∀ i < n, g i < 2 ^ b) :
    Holds w n (pmax w b n u v) (fun i => max (f i) (g i)) := by
  have heq (i : ℕ) : g i + (f i - g i) = max (f i) (g i) := by omega
  have h := c.add (a.posPart c hb hbw hf hg)
    (fun i hi => by rw [heq]; exact max_lt (a.1 i hi) (c.1 i hi))
  apply of_digits h.lt
  intro i hi
  exact (h.digit_eq hi).trans (heq i)

end LegendreFloor.Pack

end PackOrderPart

section GridPackedPart

namespace LegendreFloor.Grid

open Pack

def br (x : ℕ) : ℕ := x * ones 64 N

def vmul (p x : ℕ) : ℕ :=
  (((p*x) >>> 25) &&& br ((1 <<< 39)-1)) + ones 64 N

def vmin (x y : ℕ) : ℕ := pmin 64 40 N x y
def vmax (x y : ℕ) : ℕ := pmax 64 40 N x y

def maskLo (n : ℕ) : ℕ := (1 <<< (64*n))-1

def leftBits (k : ℕ) : ℕ :=
  glue 64 H (maskLo (H-k)) (maskLo (M-k) * ones (64*M) J)

def rightBits (k : ℕ) : ℕ :=
  (maskLo (N - (3*M + ((k-1)/2+1)*M))) <<< (64*(3*M))

def chooseBits (m x y : ℕ) : ℕ :=
  (m &&& x) ||| ((m ^^^ maskLo N) &&& y)

def leftMax (k x : ℕ) : ℕ :=
  vmax (x >>> (64*(k-1))) (x >>> (64*k))

def rightMax (k x : ℕ) : ℕ :=
  let z := (k-1)/2
  let x₁ := x >>> (64*(z*M))
  let x₂ := x >>> (64*((z+1)*M))
  vmax ((maskLo H ^^^ maskLo N) &&& x₁) x₂

def vSlope (c k x p : ℕ) : ℕ :=
  let l := leftMax k x + vmul (halfStep k) (leftMax k p)
  let r := rightMax k x + vmul (halfStep k) (rightMax k p)
  vmin (br c) (vmin (chooseBits (leftBits k) l (br (top K)))
    (chooseBits (rightBits k) r (br (top K))))

def vSlopes (k u l : ℕ) : ℕ → ℕ × ℕ
  | 0 => (br (cap K (k-1)), br (top K))
  | r+1 =>
    let z := vSlopes k u l r
    (vSlope (cap K (k-1)) k l z.2, vSlope (top K) k u z.1)

def vAdvance (k u l : ℕ) : ℕ × ℕ :=
  let z := vSlopes k u l (passes k)
  (vmin (br (top K)) (u + vmin (br (jump K k)) (vmul (step k) z.1)),
   vmin (br (cap K k)) (l + vmul (step k) z.2))

def vRun (seed : ℕ) : ℕ → ℕ × ℕ
  | 0 => (seed,seed)
  | r+1 =>
    let z := vRun seed r
    vAdvance (r+3) z.1 z.2

end LegendreFloor.Grid

end GridPackedPart
