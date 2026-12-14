import Conjectures.Legendre.RichertWeightFloor.GridPacked
import Conjectures.Legendre.RichertWeightFloor.GridIndex

section GridVArithPart

namespace LegendreFloor.Grid
open Pack

theorem holds_br {a : ℕ} (ha : a < 2^64) : Holds 64 N (br a) (fun _ => a) := by
  have h := (holds_ones (show 0 < 64 by decide) N).const_mul a (fun _ _ => by simpa using ha)
  exact h.congr (fun _ _ => Nat.mul_one _)

theorem holds_vmin {x y : ℕ} {f g : Vec} (hx : Holds 64 N x f) (hy : Holds 64 N y g)
    (hf : ∀ i < N, f i < 2^40) (hg : ∀ i < N, g i < 2^40) :
    Holds 64 N (vmin x y) (fun i => min (f i) (g i)) :=
  hx.pmin hy (by decide : 0 < 40) (by decide) hf hg

theorem holds_vmax {x y : ℕ} {f g : Vec} (hx : Holds 64 N x f) (hy : Holds 64 N y g)
    (hf : ∀ i < N, f i < 2^40) (hg : ∀ i < N, g i < 2^40) :
    Holds 64 N (vmax x y) (fun i => max (f i) (g i)) :=
  hx.pmax hy (by decide : 0 < 40) (by decide) hf hg

theorem two_top : top K + top K < 2^40 := by decide

theorem scale_le {p x : ℕ} (hp : p < Q) (hx : x ≤ top K) : scale p x ≤ top K := by
  unfold scale
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul (show 0 < Q by decide), Nat.mul_comm (top K)]
  exact (Nat.mul_le_mul_left p hx).trans_lt
    (Nat.mul_lt_mul_of_pos_right hp (show 0 < top K by decide))

theorem holds_vmul {p x : ℕ} {f : Vec} (hx : Holds 64 N x f) (hp : p < Q)
    (hf : ∀ i < N, f i ≤ top K) :
    Holds 64 N (vmul p x) (fun i => scale p (f i)) := by
  have hm := hx.const_mul p (fun i hi => (Nat.mul_le_mul hp.le (hf i hi)).trans_lt
    (show Q * top K < 2^64 by decide))
  have hh := hm.shr (by decide) (by decide : 25 ≤ 64)
  have h : ∀ i < N, ((p * f i) >>> 25) + 1 < 2^64 := by
    intro i hi
    rw [Nat.shiftRight_eq_div_pow]
    exact (scale_le hp (hf i hi)).trans_lt (show top K < 2^64 by decide)
  exact (hh.add (holds_ones (show 0 < 64 by decide) N) h).congr
    (fun i _ => by simp only [Nat.shiftRight_eq_div_pow, scale, Q])

theorem step_lt {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ M) : step k < Q := by
  let i := k - 1
  have hi : 2 ≤ i ∧ i < M := by dsimp [i]; omega
  have hd : 0 < 6*i*(i+1)*(2*i+1) := by
    have : 0 < i := by omega
    positivity
  have h : Q * (12*i*(i+1)+1) / (6*i*(i+1)*(2*i+1)) < Q-1 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi.1
    rw [hj]
    norm_num [Q]
    ring_nf
    omega
  change Q * (12*i*(i+1)+1) / (6*i*(i+1)*(2*i+1)) + 1 < Q
  exact (Nat.succ_lt_succ h).trans_le (show Q - 1 + 1 ≤ Q by decide)

theorem halfStep_lt {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ M) : halfStep k < Q := by
  have h := step_lt hk hk'
  have hQ : 3 ≤ Q := by decide
  unfold halfStep
  omega

end LegendreFloor.Grid

end GridVArithPart

section GridShiftPart

namespace LegendreFloor.Grid

open Pack

def leftAt (k : ℕ) (f : Vec) (i : ℕ) : ℕ :=
  max (if i + (k - 1) < N then f (i + (k - 1)) else 0)
    (if i + k < N then f (i + k) else 0)

def rightAt (k : ℕ) (f : Vec) (i : ℕ) : ℕ :=
  let q := (k - 1) / 2
  max (if H ≤ i ∧ i + q * M < N then f (i + q * M) else 0)
    (if i + (q + 1) * M < N then f (i + (q + 1) * M) else 0)

private lemma shiftAt_le {f : Vec} (h : ∀ i < N, f i ≤ top K) (i t : ℕ) :
    (if i + t < N then f (i + t) else 0) ≤ top K := by
  split
  · exact h _ (by assumption)
  · exact Nat.zero_le _

private lemma shiftAtMasked_le {f : Vec} (h : ∀ i < N, f i ≤ top K) (i t : ℕ) :
    (if H ≤ i ∧ i + t < N then f (i + t) else 0) ≤ top K := by
  split
  · exact h _ (show H ≤ i ∧ i + t < N by assumption).2
  · exact Nat.zero_le _

theorem leftAt_le {k : ℕ} {f : Vec} (h : ∀ i < N, f i ≤ top K) :
    ∀ i < N, leftAt k f i ≤ top K := by
  intro i _
  exact max_le (shiftAt_le h i (k - 1)) (shiftAt_le h i k)

theorem rightAt_le {k : ℕ} {f : Vec} (h : ∀ i < N, f i ≤ top K) :
    ∀ i < N, rightAt k f i ≤ top K := by
  intro i _
  exact max_le (shiftAtMasked_le h i _) (shiftAt_le h i _)

private theorem top_lt_word : top K < (2 : ℕ) ^ 40 := by decide

theorem holds_leftMax {k x : ℕ} {f : Vec} (hf : Holds 64 N x f)
    (h : ∀ i < N, f i ≤ top K) : Holds 64 N (leftMax k x) (leftAt k f) :=
  (hf.drop (k - 1)).pmax (hf.drop k) (b := 40) (by decide) (by decide)
    (fun i _ => (shiftAt_le h i (k - 1)).trans_lt top_lt_word)
    (fun i _ => (shiftAt_le h i k).trans_lt top_lt_word)

private lemma maskLo_holds {n : ℕ} (hn : n ≤ N) :
    Holds 64 N (maskLo n) (fun i => if i < n then 2 ^ 64 - 1 else 0) := by
  apply of_digits
  · have hpow : (2 : ℕ) ^ (64 * n) ≤ 2 ^ (64 * N) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn)
    simp only [maskLo, Nat.shiftLeft_eq, one_mul]
    have hp := Nat.two_pow_pos (64 * n)
    omega
  · intro i _
    apply Nat.eq_of_testBit_eq
    intro j
    change (((maskLo n) >>> (64 * i)) % (2 ^ 64)).testBit j =
      (if i < n then 2 ^ 64 - 1 else 0).testBit j
    simp only [maskLo, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · rw [ite_eq_left hi, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 64
      · have hbit : 64 * i + j < 64 * n := by omega
        simp [hj, hbit]
      · simp [hj]
    · rw [ite_eq_right hi, Nat.zero_testBit]
      have hbit : ¬64 * i + j < 64 * n := by omega
      simp [hbit]

private lemma rightMask_holds :
    Holds 64 N (maskLo H ^^^ maskLo N) (fun i => if H ≤ i then 2 ^ 64 - 1 else 0) := by
  apply ((maskLo_holds (n := H) (by decide)).bxor (maskLo_holds (n := N) le_rfl)).congr
  intro i hi
  by_cases h : i < H
  · simp [hi, h, Nat.not_le.mpr h]
  · simp [hi, h, Nat.le_of_not_gt h]

private lemma holds_rightMask_drop {x t : ℕ} {f : Vec} (hf : Holds 64 N x f) :
    Holds 64 N ((maskLo H ^^^ maskLo N) &&& (x >>> (64 * t)))
      (fun i => if H ≤ i ∧ i + t < N then f (i + t) else 0) := by
  apply (rightMask_holds.band (hf.drop t)).congr
  intro i _
  by_cases hH : H ≤ i
  · by_cases hi : i + t < N
    · simp only [hH, hi, true_and, ite_eq_left]
      rw [Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hf.1 _ hi)]
    · simp [hH, hi]
  · simp [hH]

theorem holds_rightMax {k x : ℕ} {f : Vec} (hf : Holds 64 N x f)
    (h : ∀ i < N, f i ≤ top K) : Holds 64 N (rightMax k x) (rightAt k f) :=
  (holds_rightMask_drop (t := (k - 1) / 2 * M) hf).pmax
    (hf.drop (((k - 1) / 2 + 1) * M)) (b := 40) (by decide) (by decide)
    (fun i _ => (shiftAtMasked_le h i _).trans_lt top_lt_word)
    (fun i _ => (shiftAt_le h i _).trans_lt top_lt_word)

end LegendreFloor.Grid

end GridShiftPart

section GridMaskPart

open Finset

namespace LegendreFloor.Grid

open Pack

private theorem holds_maskLo_len {a n : ℕ} (ha : a ≤ n) :
    Holds 64 n (maskLo a) (fun i => if i < a then 2 ^ 64 - 1 else 0) := by
  apply of_digits
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.mul_le_mul_left 64 ha)
    simp only [maskLo, Nat.shiftLeft_eq, one_mul]
    have hp := Nat.two_pow_pos (64 * a)
    omega
  · intro i _
    apply Nat.eq_of_testBit_eq
    intro j
    change (((maskLo a) >>> (64 * i)) % (2 ^ 64)).testBit j =
      (if i < a then 2 ^ 64 - 1 else 0).testBit j
    simp only [maskLo, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < a
    · rw [ite_eq_left hi, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 64
      · have hbit : 64 * i + j < 64 * a := by omega
        simp [hj, hbit]
      · simp [hj]
    · rw [ite_eq_right hi, Nat.zero_testBit]
      have hbit : ¬64 * i + j < 64 * a := by omega
      simp [hbit]

theorem holds_maskLo {a : ℕ} (ha : a ≤ N) :
    Holds 64 N (maskLo a) (fun i => if i < a then 2 ^ 64 - 1 else 0) :=
  holds_maskLo_len ha

private theorem ones_succ {w : ℕ} (hw : 0 < w) (n : ℕ) :
    ones w (n + 1) = 1 + 2 ^ w * ones w n := by
  rw [(holds_ones hw (n + 1)).2, (holds_ones hw n).2, sum_range_succ', mul_sum, add_comm]
  simp only [one_mul, Nat.mul_zero, pow_zero, Nat.mul_succ, pow_add]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem holds_repeated_mask {a : ℕ} (ha : a ≤ M) (j : ℕ) :
    Holds 64 (M * j) (maskLo a * ones (64 * M) j)
      (fun i => if i % M < a then 2 ^ 64 - 1 else 0) := by
  induction j with
  | zero => simp [Holds, ones]
  | succ j ih =>
    have hlength : M * (j + 1) = M + M * j := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hlength]
    have heq : maskLo a * ones (64 * M) (j + 1) =
        glue 64 M (maskLo a) (maskLo a * ones (64 * M) j) := by
      rw [ones_succ (by decide), glue, Nat.shiftLeft_eq, mul_add, mul_one]
      rw [Nat.mul_assoc (maskLo a), Nat.mul_comm (ones (64 * M) j)]
    rw [heq]
    apply ((holds_maskLo_len ha).glue ih).congr
    intro i _
    by_cases hi : i < M
    · simp only [hi, ite_eq_left, Nat.mod_eq_of_lt hi]
    · have hm : (i - M) % M = i % M := by
        have hadd : i - M + M = i := Nat.sub_add_cancel (Nat.le_of_not_gt hi)
        nth_rw 2 [← hadd]
        exact (Nat.add_mod_right (i - M) M).symm
      simp [hi, hm]

theorem holds_leftBits {k : ℕ} (hk : k ≤ M) :
    Holds 64 N (leftBits k) (fun i => if col i + k < H then 2 ^ 64 - 1 else 0) := by
  unfold leftBits N
  apply ((holds_maskLo_len (Nat.sub_le H k)).glue
    (holds_repeated_mask (Nat.sub_le M k) J)).congr
  intro i _
  by_cases hi : i < H
  · have hcol : col i = i := by simp only [col, row, H, M] at *; omega
    have hk' : i < H - k ↔ i + k < H := by omega
    simp [hi, hcol, hk']
  · have hcol : col i = 3 * M + (i - H) % M := by
      simp only [col, row, H, M] at *
      omega
    have hH : H = 4 * M := by decide
    have htest : (i - H) % M < M - k ↔ col i + k < H := by omega
    simp [hi, htest]

private theorem holds_pad {a : ℕ} {m : ℕ} {f : Vec} (h : Holds 64 a m f) (ha : a ≤ N) :
    Holds 64 N m (fun i => if i < a then f i else 0) := by
  have hlt : m < 2 ^ (64 * N) := h.lt.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ha))
  simpa only [show Nat.mod m (1 <<< (64 * N)) = m by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt hlt] using h.take N

theorem holds_rightBits {k : ℕ} (_hk : k ≤ M) :
    Holds 64 N (rightBits k)
      (fun i => if 3 * M ≤ i ∧ i + ((k - 1) / 2 + 1) * M < N then 2 ^ 64 - 1 else 0) := by
  let a := 3 * M
  let s := ((k - 1) / 2 + 1) * M
  let b := N - (a + s)
  have ha : a ≤ N := by decide
  have hlen : a + b ≤ N := by dsimp only [b]; omega
  have hzero : Holds 64 a 0 (fun _ => 0) := by simp [Holds]
  have hfull : Holds 64 b (maskLo b) (fun i => if i < b then 2 ^ 64 - 1 else 0) :=
    holds_maskLo_len le_rfl
  have hp := holds_pad (hzero.glue hfull) hlen
  simp only [glue, zero_add] at hp
  change Holds 64 N (maskLo b <<< (64 * a)) _
  apply hp.congr
  intro i _
  change (if i < a + b then if i < a then 0 else if i - a < b then 2 ^ 64 - 1 else 0 else 0) =
    (if a ≤ i ∧ i + s < N then 2 ^ 64 - 1 else 0)
  by_cases hi : i < a
  · simp [hi, Nat.not_le_of_lt hi]
  · have hiff : i < a + b ↔ i + s < N := by dsimp only [b]; omega
    have htest : i - a < b ↔ i < a + b := by omega
    by_cases ht : i < a + b
    · simp [hi, ht, htest.mpr ht, hiff.mp ht, Nat.le_of_not_gt hi]
    · have hs : ¬ i + s < N := fun h => ht (hiff.mpr h)
      simp only [ite_eq_right ht, ite_eq_right (show ¬ (a ≤ i ∧ i + s < N) from fun h => hs h.2)]

theorem holds_chooseBits {m x y : ℕ} {f g : Vec} {P : ℕ → Prop} [DecidablePred P]
    (hm : Holds 64 N m (fun i => if P i then 2 ^ 64 - 1 else 0))
    (hx : Holds 64 N x f) (hy : Holds 64 N y g) :
    Holds 64 N (chooseBits m x y) (fun i => if P i then f i else g i) := by
  apply ((hm.band hx).bor ((hm.bxor (holds_maskLo le_rfl)).band hy)).congr
  intro i hi
  by_cases hp : P i
  · simp only [hp, hi, ite_eq_left, Nat.xor_self, Nat.zero_and, Nat.or_zero]
    rw [Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hx.1 i hi)]
  · rw [ite_eq_right hp, ite_eq_left hi, ite_eq_right hp, Nat.zero_and, Nat.zero_xor, Nat.zero_or,
      Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hy.1 i hi)]

end LegendreFloor.Grid

end GridMaskPart

section GridVSlopePart

namespace LegendreFloor.Grid

open Pack

private theorem top_lt_40 : top K < (2 : ℕ) ^ 40 := by decide

private theorem leftAt_active {k i : ℕ} {U L : Vec} (hi : i < N) (hleft : col i + k < H) :
    leftAt k U i + scale (halfStep k) (leftAt k L i) = leftVal k U L i := by
  obtain ⟨ha, hb⟩ := leftVal_indices_lt hi hleft
  simp only [leftAt, leftVal, avg, ite_eq_left ha, ite_eq_left hb, ite_eq_left hleft]

private theorem rightAt_active {k i : ℕ} {U L : Vec}
    (hright : 3 * M ≤ i ∧ i + ((k - 1) / 2 + 1) * M < N) :
    rightAt k U i + scale (halfStep k) (rightAt k L i) = rightVal k U L i := by
  obtain ⟨ha, hb⟩ := rightVal_indices_lt hright
  by_cases hi : i < H
  · simp only [rightAt, rightVal, ite_eq_left hright, ite_eq_left hi, ite_eq_left hb, avg,
      Nat.not_le_of_lt hi, false_and, ite_false, zero_max, max_self]
  · have hHi : H ≤ i := Nat.le_of_not_gt hi
    simp only [rightAt, rightVal, ite_eq_left hright, ite_eq_right hi, ite_eq_left hb,
      ite_eq_left (And.intro hHi ha), avg]

theorem holds_vSlope {u l c k : ℕ} {U L : Vec}
    (hk : 3 ≤ k) (hk' : k ≤ M) (hc : c ≤ top K)
    (hu : Holds 64 N u U) (hl : Holds 64 N l L)
    (hU : ∀ i < N, U i ≤ top K) (hL : ∀ i < N, L i ≤ top K) :
    Holds 64 N (vSlope c k u l) (slopeVal c k U L) := by
  have hp := halfStep_lt hk hk'
  have hLsum : ∀ i < N, leftAt k U i + scale (halfStep k) (leftAt k L i) < 2 ^ 40 :=
    fun i hi =>
      (Nat.add_le_add (leftAt_le hU i hi) (scale_le hp (leftAt_le hL i hi))).trans_lt two_top
  have hRsum : ∀ i < N, rightAt k U i + scale (halfStep k) (rightAt k L i) < 2 ^ 40 :=
    fun i hi =>
      (Nat.add_le_add (rightAt_le hU i hi) (scale_le hp (rightAt_le hL i hi))).trans_lt two_top
  have hLadd := (holds_leftMax (k := k) hu hU).add
    (holds_vmul (holds_leftMax (k := k) hl hL) hp (leftAt_le hL))
    (fun i hi => (hLsum i hi).trans_le (by decide))
  have hRadd := (holds_rightMax (k := k) hu hU).add
    (holds_vmul (holds_rightMax (k := k) hl hL) hp (rightAt_le hL))
    (fun i hi => (hRsum i hi).trans_le (by decide))
  have hbr := holds_br (a := top K) (top_lt_40.trans_le (by decide))
  have hleft : Holds 64 N
      (chooseBits (leftBits k) (leftMax k u + vmul (halfStep k) (leftMax k l)) (br (top K)))
      (leftVal k U L) := by
    apply (holds_chooseBits (holds_leftBits hk') hLadd hbr).congr
    intro i hi
    by_cases h : col i + k < H
    · simpa only [ite_eq_left h] using leftAt_active (U := U) (L := L) hi h
    · simp only [leftVal, ite_eq_right h]
  have hright : Holds 64 N
      (chooseBits (rightBits k) (rightMax k u + vmul (halfStep k) (rightMax k l)) (br (top K)))
      (rightVal k U L) := by
    apply (holds_chooseBits (holds_rightBits hk') hRadd hbr).congr
    intro i hi
    by_cases h : 3 * M ≤ i ∧ i + ((k - 1) / 2 + 1) * M < N
    · simpa only [ite_eq_left h] using rightAt_active (U := U) (L := L) h
    · simp only [rightVal, ite_eq_right h]
  have hleft40 : ∀ i < N, leftVal k U L i < 2 ^ 40 := by
    intro i hi
    by_cases h : col i + k < H
    · rw [← leftAt_active hi h]
      exact hLsum i hi
    · simpa only [leftVal, ite_eq_right h] using top_lt_40
  have hright40 : ∀ i < N, rightVal k U L i < 2 ^ 40 := by
    intro i hi
    by_cases h : 3 * M ≤ i ∧ i + ((k - 1) / 2 + 1) * M < N
    · rw [← rightAt_active h]
      exact hRsum i hi
    · simpa only [rightVal, ite_eq_right h] using top_lt_40
  have hc40 := hc.trans_lt top_lt_40
  exact holds_vmin (holds_br (hc40.trans_le (by decide)))
    (holds_vmin hleft hright hleft40 hright40)
    (fun _ _ => hc40) (fun i hi => (min_le_left _ _).trans_lt (hleft40 i hi))

end LegendreFloor.Grid

end GridVSlopePart

section GridVAdvancePart

namespace LegendreFloor.Grid
open Pack

private theorem top_fit40 : top K < (2 : ℕ)^40 := by decide

private theorem top_fit64 : top K < (2 : ℕ)^64 := by decide

private theorem cap_fit (k : ℕ) : cap K k ≤ top K :=
  (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (show S*K+1 ≤ top K by decide)

private theorem jump_fit (k : ℕ) : jump K k ≤ top K :=
  (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (show S*K+1 ≤ top K by decide)

private theorem slope_fit (k : ℕ) (U L : Vec) (r d : ℕ) :
    (slopes k U L r).1 d ≤ top K ∧ (slopes k U L r).2 d ≤ top K := by
  cases r with
  | zero => exact ⟨cap_fit _, le_rfl⟩
  | succ r => exact ⟨(min_le_left _ _).trans (cap_fit _), min_le_left _ _⟩

private theorem run_fit (r d : ℕ) :
    (run r).1 d ≤ top K ∧ (run r).2 d ≤ top K := by
  cases r with
  | zero => exact ⟨first_le_top d, first_le_top d⟩
  | succ r => exact ⟨min_le_left _ _, (min_le_left _ _).trans (cap_fit _)⟩

private theorem sum_fit {x y : ℕ} (hx : x ≤ top K) (hy : y ≤ top K) :
    x + y < 2^40 :=
  (Nat.add_le_add hx hy).trans_lt two_top

theorem holds_vSlopes {u l k : ℕ} {U L : Vec} (hk : 3 ≤ k) (hk' : k ≤ M)
    (hu : Holds 64 N u U) (hl : Holds 64 N l L)
    (hU : ∀ i < N, U i ≤ top K) (hL : ∀ i < N, L i ≤ top K) (r : ℕ) :
    Holds 64 N (vSlopes k u l r).1 (slopes k U L r).1 ∧
    Holds 64 N (vSlopes k u l r).2 (slopes k U L r).2 := by
  induction r with
  | zero =>
    exact ⟨holds_br ((cap_fit _).trans_lt top_fit64), holds_br top_fit64⟩
  | succ r ih =>
    exact ⟨holds_vSlope hk hk' (cap_fit _) hl ih.2 hL (fun i _ => (slope_fit k U L r i).2),
      holds_vSlope hk hk' le_rfl hu ih.1 hU (fun i _ => (slope_fit k U L r i).1)⟩

theorem holds_vAdvance {u l k : ℕ} {U L : Vec} (hk : 3 ≤ k) (hk' : k ≤ M)
    (hu : Holds 64 N u U) (hl : Holds 64 N l L)
    (hU : ∀ i < N, U i ≤ top K) (hL : ∀ i < N, L i ≤ top K) :
    Holds 64 N (vAdvance k u l).1 (advance k U L).1 ∧
    Holds 64 N (vAdvance k u l).2 (advance k U L).2 := by
  have hp := step_lt hk hk'
  obtain ⟨h₁,h₂⟩ := holds_vSlopes hk hk' hu hl hU hL (passes k)
  let Z := slopes k U L (passes k)
  have hZ (i : ℕ) := slope_fit k U L (passes k) i
  have hA := holds_vmul h₁ hp (fun i _ => (hZ i).1)
  have hB := holds_vmul h₂ hp (fun i _ => (hZ i).2)
  have hJ := holds_vmin (holds_br ((jump_fit k).trans_lt top_fit64)) hA
    (fun _ _ => (jump_fit k).trans_lt top_fit40)
    (fun i _ => (scale_le hp (hZ i).1).trans_lt top_fit40)
  have hscale (i : ℕ) (hi : i < N) :
      U i + min (jump K k) (scale (step k) (Z.1 i)) < 2^40 :=
    sum_fit (hU i hi) ((min_le_left _ _).trans (jump_fit k))
  have hlo (i : ℕ) (hi : i < N) :
      L i + scale (step k) (Z.2 i) < 2^40 :=
    sum_fit (hL i hi) (scale_le hp (hZ i).2)
  have hW : (2:ℕ)^40 ≤ 2^64 := by decide
  have h₃ := hu.add hJ (fun i hi => (hscale i hi).trans_le hW)
  have h₄ := hl.add hB (fun i hi => (hlo i hi).trans_le hW)
  exact ⟨holds_vmin (holds_br top_fit64) h₃ (fun _ _ => top_fit40) hscale,
    holds_vmin (holds_br ((cap_fit k).trans_lt top_fit64)) h₄
      (fun _ _ => (cap_fit k).trans_lt top_fit40) hlo⟩

theorem holds_vRun {r : ℕ} (hr : r+2 ≤ M) :
    Holds 64 N (vRun seed r).1 (run r).1 ∧ Holds 64 N (vRun seed r).2 (run r).2 := by
  induction r with
  | zero => exact ⟨holds_seed, holds_seed⟩
  | succ r ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    exact holds_vAdvance (by omega : 3 ≤ r+3) (by omega) h₁ h₂
      (fun i _ => (run_fit r i).1) (fun i _ => (run_fit r i).2)

end LegendreFloor.Grid

end GridVAdvancePart
