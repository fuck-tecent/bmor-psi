import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
section
namespace CutSound.HistSegRec
open CutSound.Word CutSound.SwarWord
theorem natStrict_link {α : Type} (x : ℕ) (next : ℕ → α) : Pilot.natStrict x next = strict x next := rfl
theorem lowMask_link (k : ℕ) : Pilot.lowMask k = lowMask k := rfl
theorem ones_link (w n : ℕ) : Pilot.ones w n = ones w n := rfl
theorem mask_link (w n k : ℕ) : Pilot.mask w n k = mask w n k := rfl
theorem rotr_link (p r x : ℕ) : Pilot.rotr p r x = Fold.rotr p r x := rfl
theorem barrett_link (C n x d : ℕ) : Pilot.Swar.barrett C n x d = Swar.barrett C n x d := rfl
theorem laneMin_link (C n x cap : ℕ) : Pilot.Swar.laneMin C n x cap = Swar.laneMin C n x cap := rfl
theorem dswap_link (x d m : ℕ) : Pilot.Swar.dswap x d m = Swar.dswap x d m := rfl
theorem norm_link (qn x : ℕ) : Pilot.Swar.norm qn x = Fold.norm qn x := rfl
theorem reach_link (F op addr : ℕ) : ∀ k x, Pilot.Swar.reach F op addr k x = Swar.reach F op addr k x
  | 0, _ => rfl
  | k+1, x => by
    simp only [Pilot.Swar.reach, Swar.reach, reach_link F op addr k, natStrict_link, lowMask_link] <;> rfl
theorem zeroMask_link (N : ℕ) : ∀ t, Pilot.Swar.zeroMask N t = Swar.zeroMask N t
  | 0 => rfl
  | t+1 => by
    simp only [Pilot.Swar.zeroMask, Swar.zeroMask, zeroMask_link N t, natStrict_link] <;> rfl
theorem swapMask_link (N A B : ℕ) : Pilot.Swar.swapMask N A B = Swar.swapMask N A B := by
  simp only [Pilot.Swar.swapMask, Swar.swapMask, zeroMask_link, lowMask_link] <;> rfl
theorem perm_link (N : ℕ) : ∀ (L : List (ℕ × ℕ)) (x : ℕ), Pilot.Swar.perm N L x = Swar.perm N L x
  | [], _ => rfl
  | ab :: rest, x => by
    simp only [Pilot.Swar.perm, Swar.perm, perm_link N rest, natStrict_link, dswap_link, swapMask_link] <;> rfl
theorem pattern_link (w x : ℕ) : ∀ d, Pilot.Swar.pattern w x d = pattern w x d
  | 0 => rfl
  | d+1 => by
    simp only [Pilot.Swar.pattern, SwarWord.pattern, pattern_link w x d, natStrict_link] <;> rfl
theorem spreadRows_link (n Q lv : ℕ) : ∀ k x, Pilot.Swar.spreadRows n Q lv k x = Swar.spreadRows n Q lv k x
  | 0, _ => rfl
  | k+1, x => by
    simp only [Pilot.Swar.spreadRows, Swar.spreadRows, spreadRows_link n Q lv k, pattern_link, natStrict_link,
      lowMask_link] <;> rfl
theorem halve_link (qn : ℕ) : ∀ k x, Pilot.Swar.halve qn k x = Fold.halve qn k x
  | 0, _ => rfl
  | k+1, x => by
    simp only [Pilot.Swar.halve, Fold.halve, halve_link qn k, natStrict_link, lowMask_link] <;> rfl
theorem foldTo_link (qn hu x : ℕ) : Pilot.Swar.foldTo qn hu x = Fold.foldTo qn hu x := by
  simp only [Pilot.Swar.foldTo, Fold.foldTo, halve_link, norm_link] <;> rfl
theorem scale_link : Pilot.Edge.scale = Edge.scale := rfl
theorem one_link : Pilot.Edge.one = Edge.one := rfl
theorem unit_link (s : ℕ) : Pilot.Edge.unit s = Edge.unit s := rfl
theorem mul_link (p r : ℕ × ℕ) : Pilot.Edge.mul p r = Edge.mul p r := rfl
theorem descend_link (s : ℕ) : ∀ k j, Pilot.Edge.descend s k j = Edge.descend s k j
  | 0, _ => rfl
  | k+1, j => by
    simp only [Pilot.Edge.descend, Edge.descend, descend_link s k, mul_link, one_link, unit_link] <;> rfl
theorem atIdx_link (s j : ℕ) : Pilot.Edge.atIdx s j = Edge.atIdx s j := by
  simp only [Pilot.Edge.atIdx, Edge.atIdx, descend_link] <;> rfl
theorem C_link : Pilot.Hist2.C = Hist.C := rfl
theorem C_link' : Pilot.Hist2.C = HEdge.C := rfl
theorem lmul_link (n W a : ℕ) (hi : Bool) : Pilot.Hist2.lmul n W a hi = HEdge.lmul n W a hi := rfl
theorem microPair_link (s : ℕ) : ∀ k, Pilot.Hist2.microPair s k = HEdge.microPair s k
  | 0 => rfl
  | k+1 => by
    simp only [Pilot.Hist2.microPair, HEdge.microPair, microPair_link s k, lmul_link, mul_link, C_link'] <;> rfl
theorem microX_link (s h : ℕ) : Pilot.Hist2.microX s h = HEdge.microX s h := by
  simp only [Pilot.Hist2.microX, HEdge.microX, microPair_link, C_link'] <;> rfl
theorem rounded_link (n micro x : ℕ) : Pilot.Hist2.rounded n micro x = HEdge.rounded n micro x := rfl
theorem edgesX_link (s h j0 : ℕ) : Pilot.Hist2.edgesX s h j0 = HEdge.edgesX s h j0 := by
  simp only [Pilot.Hist2.edgesX, HEdge.edgesX, microX_link, atIdx_link, rounded_link] <;> rfl
theorem wheel_link : Pilot.Hist2.wheel = Hist.wheel := rfl
theorem phasePrimes_link (q : ℕ) : Pilot.Hist2.phasePrimes q = Hist.phasePrimes q := rfl
theorem alignedPrimes_link (q : ℕ) : Pilot.Hist2.alignedPrimes q = Hist.alignedPrimes q := rfl
theorem tauAddr_link (n A beta : ℕ) : ∀ (ps : List ℕ) (j : ℕ),
    Pilot.Hist2.tauAddr n A beta ps j = Hist.tauAddr n A beta ps j
  | [], _ => rfl
  | p :: ps, j => by
    simp only [Pilot.Hist2.tauAddr, Hist.tauAddr, tauAddr_link n A beta ps, barrett_link, ones_link,
      C_link] <;> rfl
theorem fieldStarts_link : ∀ k, Pilot.Hist2.fieldStarts k = SwarWord.fieldStarts k
  | 0 => rfl
  | k+1 => by
    simp only [Pilot.Hist2.fieldStarts, SwarWord.fieldStarts, fieldStarts_link k] <;> rfl
theorem bitLen_link : ∀ f x, Pilot.Hist2.bitLen f x = Swar.bitLen f x
  | 0, _ => rfl
  | f+1, x => by
    simp only [Pilot.Hist2.bitLen, Swar.bitLen, bitLen_link f] <;> rfl
theorem tswaps_link : ∀ h, Pilot.Hist2.tswaps h = Hist.tswaps h
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl
  | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl
  | 17 => rfl | _ + 18 => rfl
theorem strikeAligned_link (n U : ℕ) : ∀ rs, Pilot.Hist2.strikeAligned n U rs = Hist.strikeAligned n U rs
  | [] => rfl
  | r :: rs => by
    simp only [Pilot.Hist2.strikeAligned, Hist.strikeAligned, strikeAligned_link n U rs, pattern_link,
      bitLen_link, lowMask_link] <;> rfl
theorem strikePhase_link (n U tr : ℕ) : ∀ (ps : List ℕ) (j : ℕ),
    Pilot.Hist2.strikePhase n U tr ps j = Hist.strikePhase n U tr ps j
  | [], _ => rfl
  | p :: ps, j => by
    simp only [Pilot.Hist2.strikePhase, Hist.strikePhase, strikePhase_link n U tr ps, pattern_link,
      bitLen_link, lowMask_link] <;> rfl
theorem compactStage_link (q s h hu cmin j0 cap : ℕ) :
    Pilot.Hist2.compactStage q s h hu cmin j0 cap = Hist.compactStage q s h hu cmin j0 cap := by
  simp only [Pilot.Hist2.compactStage, Hist.compactStage, edgesX_link, laneMin_link, barrett_link, lowMask_link,
    ones_link, mask_link, C_link, phasePrimes_link, tauAddr_link, fieldStarts_link, reach_link, perm_link,
    tswaps_link] <;> rfl
theorem batchR_link (q rb s h hu cmin j0 cap : ℕ) :
    Pilot.Hist3.batchR q rb s h hu cmin j0 cap = Hist.batchR q rb s h hu cmin j0 cap := by
  simp only [Pilot.Hist3.batchR, Hist.batchR, compactStage_link, natStrict_link, strikeAligned_link,
    strikePhase_link, alignedPrimes_link, phasePrimes_link, lowMask_link, bitLen_link, spreadRows_link, ones_link,
    rotr_link, foldTo_link] <;> rfl
theorem pre_link (q rb hu cmin cap : ℕ) : Pilot.Hist3.pre q rb hu cmin cap = Hist.pre q rb hu cmin cap := rfl
def rowB (rb n a Y : ℕ) : ℕ :=
  let seg := fun (t : ℕ) => ((Y >>> (t * rb * n + a * n)) &&& lowMask n) <<< (t * n)
  seg 0 + seg 1 + seg 2 + seg 3 + seg 4 + seg 5 + seg 6 + seg 7
def segRecM (s h hu cmin j0 cap : ℕ) : ℕ :=
  let n := 1 <<< h
  let r := Hist.batchR 9 16 s h hu cmin j0 cap
  bif r.1 && Hist.pre 9 16 hu cmin cap then
    strict r.2 fun Y =>
    strict (rowB 16 n 0 Y) fun b0 =>
    strict (rowB 16 n 5 Y) fun b1 =>
    strict (rowB 16 n 6 Y) fun b2 =>
    strict (rowB 16 n 8 Y) fun b3 =>
    strict (rowB 16 n 3 Y) fun b4 =>
    strict (rowB 16 n 2 Y) fun b5 =>
    strict (Swar.spreadRows 8 9 h h b0 + (Swar.spreadRows 8 9 h h b1 <<< (9 * n)) +
      (Swar.spreadRows 8 9 h h b2 <<< (18 * n)) + (Swar.spreadRows 8 9 h h b3 <<< (27 * n)) +
      (Swar.spreadRows 8 9 h h b4 <<< (36 * n)) + (Swar.spreadRows 8 9 h h b5 <<< (45 * n))) fun F =>
    strict (Swar.spreadRows 8 26 h h b0 + Swar.spreadRows 8 26 h h b1 + Swar.spreadRows 8 26 h h b2 +
      Swar.spreadRows 8 26 h h b3 + Swar.spreadRows 8 26 h h b4 + Swar.spreadRows 8 26 h h b5) fun G =>
    F + (G <<< (54 * n)) + (1 <<< (80 * n))
  else 0
def okSegM (h v : ℕ) : Bool := v >>> (80 * (1 <<< h)) == 1
def selCM (h c v : ℕ) : ℕ := (v >>> (9 * (1 <<< h) * c)) &&& lowMask (9 * (1 <<< h))
def selTM (h v : ℕ) : ℕ := (v >>> (54 * (1 <<< h))) &&& lowMask (26 * (1 <<< h))
theorem rowB_link (rb n a Y : ℕ) : Pilot.Seg9.rowB rb n a Y = rowB rb n a Y := rfl
theorem segRec_link (s h hu cmin j0 cap : ℕ) :
    Pilot.Seg9.segRec s h hu cmin j0 cap = segRecM s h hu cmin j0 cap := by
  simp only [Pilot.Seg9.segRec, segRecM, batchR_link, pre_link, natStrict_link, rowB_link,
    spreadRows_link] <;> rfl
theorem okSeg_link (h v : ℕ) : Pilot.Seg9.okSeg h v = okSegM h v := rfl
theorem selC_link (h c v : ℕ) : Pilot.Seg9.selC h c v = selCM h c v := rfl
theorem selT_link (h v : ℕ) : Pilot.Seg9.selT h v = selTM h v := rfl
theorem low_part {x z K i : ℕ} (hx : x < 2^K) (hi : i < K) : (x + 2^K * z).testBit i = x.testBit i := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx, if_pos hi]
theorem high_part {x z K : ℕ} (hx : x < 2^K) (i : ℕ) : (x + 2^K * z).testBit (K + i) = z.testBit i := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx, if_neg (show ¬ K + i < K by omega),
    Nat.add_sub_cancel_left]
theorem bit_of_lt {x N i : ℕ} (hx : x < 2^N) (hi : N ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
theorem lane_extract {W M : ℕ} (f : ℕ → ℕ) (hf : Fits W M f) {t s k : ℕ} (ht : t < M) (hsk : s + k ≤ W) :
    (packed W M f >>> (W * t + s)) &&& lowMask k = (f t >>> s) &&& lowMask k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, SwarSieve.lowMask_bit]
  by_cases hj : j < k
  · rw [decide_eq_true hj, Bool.and_true, Bool.and_true, show W * t + s + j = W * t + (s + j) by omega,
      word_testBit f hf ht (show s + j < W by omega)]
  · rw [decide_eq_false hj, Bool.and_false, Bool.and_false]
theorem packed_eight16 (n : ℕ) (f : ℕ → ℕ) :
    packed (16 * n) 8 f = f 0 + (f 1 <<< (16 * n)) + (f 2 <<< (2 * 16 * n)) + (f 3 <<< (3 * 16 * n)) +
      (f 4 <<< (4 * 16 * n)) + (f 5 <<< (5 * 16 * n)) + (f 6 <<< (6 * 16 * n)) + (f 7 <<< (7 * 16 * n)) := by
  simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.shiftLeft_eq]
  ring
theorem packed_eight_shift (W : ℕ) (f : ℕ → ℕ) :
    packed W 8 f = (f 0 <<< (0 * W)) + (f 1 <<< (1 * W)) + (f 2 <<< (2 * W)) + (f 3 <<< (3 * W)) +
      (f 4 <<< (4 * W)) + (f 5 <<< (5 * W)) + (f 6 <<< (6 * W)) + (f 7 <<< (7 * W)) := by
  simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.shiftLeft_eq]
  ring
theorem packed_six9 (n : ℕ) (f : ℕ → ℕ) :
    packed (9 * n) 6 f = f 0 + (f 1 <<< (9 * n)) + (f 2 <<< (18 * n)) + (f 3 <<< (27 * n)) +
      (f 4 <<< (36 * n)) + (f 5 <<< (45 * n)) := by
  simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.shiftLeft_eq]
  ring
def cwm (m : ℕ) (cnt : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  packed 8 (9 * m) (fun f => cnt (f / m) (t * m + Nat.mod f m))
def rowF (m : ℕ) (cnt : ℕ → ℕ → ℕ) (t r : ℕ) : ℕ := packed 8 m (fun v => cnt r (t * m + v))
def cw (h : ℕ) (cnt : ℕ → ℕ → ℕ) (t : ℕ) : ℕ := cwm (2^h / 8) cnt t
def Yw (h : ℕ) (cnt : ℕ → ℕ → ℕ) : ℕ :=
  cw h cnt 0 + (cw h cnt 1 <<< (16 * 2^h)) + (cw h cnt 2 <<< (2 * 16 * 2^h)) + (cw h cnt 3 <<< (3 * 16 * 2^h)) +
    (cw h cnt 4 <<< (4 * 16 * 2^h)) + (cw h cnt 5 <<< (5 * 16 * 2^h)) + (cw h cnt 6 <<< (6 * 16 * 2^h)) +
    (cw h cnt 7 <<< (7 * 16 * 2^h))
theorem cw_eq (h : ℕ) (cnt : ℕ → ℕ → ℕ) (t : ℕ) :
    cw h cnt t = packed 8 (9 * (2^h / 8)) (fun f => cnt (f / (2^h / 8)) (t * (2^h / 8) + Nat.mod f (2^h / 8))) :=
  rfl
theorem Yw_packed (h : ℕ) (cnt : ℕ → ℕ → ℕ) : Yw h cnt = packed (16 * 2^h) 8 (cw h cnt) :=
  (packed_eight16 (2^h) (cw h cnt)).symm
theorem rowF_lt (m : ℕ) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256) (t r : ℕ) : rowF m cnt t r < 2^(8 * m) :=
  packed_lt 8 m (fun v => cnt r (t * m + v)) (fun v _ => lt_of_lt_of_le (hc r (t * m + v)) (by norm_num))
theorem cwm_lt {m : ℕ} (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256) (t : ℕ) : cwm m cnt t < 2^(16 * (8 * m)) := by
  have h1 := packed_lt 8 (9 * m) (fun f => cnt (f / m) (t * m + Nat.mod f m))
    (fun f _ => lt_of_lt_of_le (hc _ _) (by norm_num))
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
theorem cwm_rows {m : ℕ} (hm : 0 < m) (cnt : ℕ → ℕ → ℕ) (t : ℕ) :
    cwm m cnt t = packed (8 * m) 9 (rowF m cnt t) :=
  (packed_blocks 8 m hm (fun r v => cnt r (t * m + v)) 9).symm
theorem cwm_row {m : ℕ} (hm : 0 < m) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256) {t a : ℕ} (ht : t < 8)
    (ha : a < 9) :
    (packed (16 * (8 * m)) 8 (cwm m cnt) >>> (t * 16 * (8 * m) + a * (8 * m))) &&& lowMask (8 * m) =
      rowF m cnt t a := by
  have hf : Fits (16 * (8 * m)) 8 (cwm m cnt) := fun t _ => cwm_lt cnt hc t
  have hr : Fits (8 * m) 9 (rowF m cnt t) := fun r _ => rowF_lt m cnt hc t r
  have hs : a * (8 * m) + 8 * m ≤ 16 * (8 * m) := by
    have := Nat.mul_le_mul_right (8 * m) (show a + 1 ≤ 16 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  rw [show t * 16 * (8 * m) + a * (8 * m) = 16 * (8 * m) * t + a * (8 * m) by ring,
    lane_extract (cwm m cnt) hf ht hs, cwm_rows hm cnt t, show a * (8 * m) = 8 * m * a + 0 by ring,
    lane_extract (s := 0) (k := 8 * m) (rowF m cnt t) hr ha (by omega), Nat.shiftRight_zero, and_lowMask,
    nmod_of_lt (rowF_lt m cnt hc t a)]
theorem rowB_eq {m : ℕ} (hm : 0 < m) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256) {a : ℕ} (ha : a < 9) :
    rowB 16 (8 * m) a (packed (16 * (8 * m)) 8 (cwm m cnt)) = packed 8 (8 * m) (cnt a) := by
  have hseg : ∀ t < 8, (packed (16 * (8 * m)) 8 (cwm m cnt) >>> (t * 16 * (8 * m) + a * (8 * m))) &&&
      lowMask (8 * m) = rowF m cnt t a := fun t ht => cwm_row hm cnt hc ht ha
  show ((packed (16 * (8 * m)) 8 (cwm m cnt) >>> (0 * 16 * (8 * m) + a * (8 * m))) &&& lowMask (8 * m)) <<<
      (0 * (8 * m)) +
    ((packed (16 * (8 * m)) 8 (cwm m cnt) >>> (1 * 16 * (8 * m) + a * (8 * m))) &&& lowMask (8 * m)) <<<
      (1 * (8 * m)) +
    ((packed (16 * (8 * m)) 8 (cwm m cnt) >>> (2 * 16 * (8 * m) + a * (8 * m))) &&& lowMask (8 * m)) <<<
      (2 * (8 * m)) +
    ((packed (16 * (8 * m)) 8 (cwm m cnt) >>> (3 * 16 * (8 * m) + a * (8 * m))) &&& lowMask (8 * m)) <<<
      (3 * (8 * m)) +
    ((packed (16 * (8 * m)) 8 (cwm m cnt) >>> (4 * 16 * (8 * m) + a * (8 * m))) &&& lowMask (8 * m)) <<<
      (4 * (8 * m)) +
    ((packed (16 * (8 * m)) 8 (cwm m cnt) >>> (5 * 16 * (8 * m) + a * (8 * m))) &&& lowMask (8 * m)) <<<
      (5 * (8 * m)) +
    ((packed (16 * (8 * m)) 8 (cwm m cnt) >>> (6 * 16 * (8 * m) + a * (8 * m))) &&& lowMask (8 * m)) <<<
      (6 * (8 * m)) +
    ((packed (16 * (8 * m)) 8 (cwm m cnt) >>> (7 * 16 * (8 * m) + a * (8 * m))) &&& lowMask (8 * m)) <<<
      (7 * (8 * m)) = packed 8 (8 * m) (cnt a)
  rw [hseg 0 (by norm_num), hseg 1 (by norm_num), hseg 2 (by norm_num), hseg 3 (by norm_num),
    hseg 4 (by norm_num), hseg 5 (by norm_num), hseg 6 (by norm_num), hseg 7 (by norm_num),
    ← packed_eight_shift (8 * m) (fun t => rowF m cnt t a)]
  exact (packed_blocks 8 m hm (fun t v => cnt a (t * m + v)) 8).trans (pack_congr _ _ (fun u _ => by
    show cnt a (u / m * m + Nat.mod u m) = cnt a u
    have e := nmod_add_div u m
    rw [show u / m * m + Nat.mod u m = u by rw [Nat.mul_comm]; omega]))
theorem two_pow_eight {h : ℕ} (h3 : 3 ≤ h) : 2^h = 8 * (2^h / 8) ∧ 0 < 2^h / 8 := by
  have e : 2^h = 8 * 2^(h-3) := by
    rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add]
    congr 1
    omega
  have e2 : 2^h / 8 = 2^(h-3) := by
    rw [e]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2]
  exact ⟨e, Nat.two_pow_pos _⟩
theorem spread_row {h Q : ℕ} (hQ : 8 ≤ Q) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256) (a : ℕ) :
    Swar.spreadRows 8 Q h h (packed 8 (2^h) (cnt a)) = packed Q (2^h) (cnt a) :=
  Swar.spreadRows_eq (by norm_num) hQ h (cnt a) (fun i _ => lt_of_lt_of_le (hc a i) (by norm_num))
theorem okSegM_cond {s h hu cmin j0 cap : ℕ} (hok : okSegM h (segRecM s h hu cmin j0 cap) = true) :
    (Hist.batchR 9 16 s h hu cmin j0 cap).1 = true ∧ Hist.pre 9 16 hu cmin cap = true := by
  cases hb : ((Hist.batchR 9 16 s h hu cmin j0 cap).1 && Hist.pre 9 16 hu cmin cap)
  · have h0 : segRecM s h hu cmin j0 cap = 0 := by
      simp only [segRecM, hb, cond_false]
    rw [h0] at hok
    simp [okSegM] at hok
  · simp only [Bool.and_eq_true] at hb
    exact hb
theorem segRecM_slices {s h hu cmin j0 cap : ℕ} (h3 : 3 ≤ h) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256)
    (hY : (Hist.batchR 9 16 s h hu cmin j0 cap).2 = Yw h cnt)
    (h1 : (Hist.batchR 9 16 s h hu cmin j0 cap).1 = true) (h2 : Hist.pre 9 16 hu cmin cap = true) :
    (∀ c < 6, selCM h c (segRecM s h hu cmin j0 cap) = packed 9 (2^h) (fun i => cnt (S1Q9.rowOf c) i)) ∧
    selTM h (segRecM s h hu cmin j0 cap) = packed 26 (2^h) (fun i => cnt (S1Q9.rowOf 0) i +
      cnt (S1Q9.rowOf 1) i + cnt (S1Q9.rowOf 2) i + cnt (S1Q9.rowOf 3) i + cnt (S1Q9.rowOf 4) i +
      cnt (S1Q9.rowOf 5) i) := by
  obtain ⟨hm8, hm⟩ := two_pow_eight h3
  have hrow : ∀ a < 9, rowB 16 (2^h) a (Yw h cnt) = packed 8 (2^h) (cnt a) := by
    intro a ha
    rw [Yw_packed]
    have e := rowB_eq hm cnt hc ha
    rw [← hm8] at e
    exact e
  have s9 := spread_row (h := h) (show 8 ≤ 9 by norm_num) cnt hc
  have s26 := spread_row (h := h) (show 8 ≤ 26 by norm_num) cnt hc
  have hv : segRecM s h hu cmin j0 cap =
      (packed 9 (2^h) (cnt 0) + (packed 9 (2^h) (cnt 5) <<< (9 * 2^h)) + (packed 9 (2^h) (cnt 6) <<< (18 * 2^h)) +
        (packed 9 (2^h) (cnt 8) <<< (27 * 2^h)) + (packed 9 (2^h) (cnt 3) <<< (36 * 2^h)) +
        (packed 9 (2^h) (cnt 2) <<< (45 * 2^h))) +
      ((packed 26 (2^h) (cnt 0) + packed 26 (2^h) (cnt 5) + packed 26 (2^h) (cnt 6) + packed 26 (2^h) (cnt 8) +
        packed 26 (2^h) (cnt 3) + packed 26 (2^h) (cnt 2)) <<< (54 * 2^h)) + 2^(80 * 2^h) := by
    simp only [segRecM, h1, h2, hY, Bool.and_self, Bool.and_true, cond_true, strict_eq, Nat.one_shiftLeft,
      hrow 0 (by norm_num), hrow 5 (by norm_num), hrow 6 (by norm_num), hrow 8 (by norm_num),
      hrow 3 (by norm_num), hrow 2 (by norm_num), s9, s26] <;> rfl
  have hP : ∀ c < 6, (fun c => packed 9 (2^h) (fun i => cnt (S1Q9.rowOf c) i)) c < 2^(9 * 2^h) := fun c _ =>
    packed_lt 9 (2^h) (fun i => cnt (S1Q9.rowOf c) i)
      (fun i _ => lt_of_lt_of_le (hc (S1Q9.rowOf c) i) (by norm_num))
  have hF : packed 9 (2^h) (cnt 0) + (packed 9 (2^h) (cnt 5) <<< (9 * 2^h)) +
      (packed 9 (2^h) (cnt 6) <<< (18 * 2^h)) + (packed 9 (2^h) (cnt 8) <<< (27 * 2^h)) +
      (packed 9 (2^h) (cnt 3) <<< (36 * 2^h)) + (packed 9 (2^h) (cnt 2) <<< (45 * 2^h)) =
      packed (9 * 2^h) 6 (fun c => packed 9 (2^h) (fun i => cnt (S1Q9.rowOf c) i)) :=
    (packed_six9 (2^h) (fun c => packed 9 (2^h) (fun i => cnt (S1Q9.rowOf c) i))).symm
  have hG : packed 26 (2^h) (cnt 0) + packed 26 (2^h) (cnt 5) + packed 26 (2^h) (cnt 6) +
      packed 26 (2^h) (cnt 8) + packed 26 (2^h) (cnt 3) + packed 26 (2^h) (cnt 2) =
      packed 26 (2^h) (fun i => cnt 0 i + cnt 5 i + cnt 6 i + cnt 8 i + cnt 3 i + cnt 2 i) := by
    rw [pack_add, pack_add, pack_add, pack_add, pack_add]
  have hFlt : packed (9 * 2^h) 6 (fun c => packed 9 (2^h) (fun i => cnt (S1Q9.rowOf c) i)) < 2^(54 * 2^h) := by
    have := packed_lt (9 * 2^h) 6 _ hP
    rwa [show 9 * 2^h * 6 = 54 * 2^h by ring] at this
  have hGlt : packed 26 (2^h) (fun i => cnt 0 i + cnt 5 i + cnt 6 i + cnt 8 i + cnt 3 i + cnt 2 i) <
      2^(26 * 2^h) := by
    apply packed_lt
    intro i _
    show cnt 0 i + cnt 5 i + cnt 6 i + cnt 8 i + cnt 3 i + cnt 2 i < 2^26
    have a0 := hc 0 i
    have a5 := hc 5 i
    have a6 := hc 6 i
    have a8 := hc 8 i
    have a3 := hc 3 i
    have a2 := hc 2 i
    have p26 : (2:ℕ)^26 = 67108864 := by norm_num
    rw [p26]
    omega
  have hv2 : segRecM s h hu cmin j0 cap =
      packed (9 * 2^h) 6 (fun c => packed 9 (2^h) (fun i => cnt (S1Q9.rowOf c) i)) +
        2^(54 * 2^h) * (packed 26 (2^h) (fun i => cnt 0 i + cnt 5 i + cnt 6 i + cnt 8 i + cnt 3 i + cnt 2 i) +
          2^(26 * 2^h) * 1) := by
    rw [hv, hF, hG, Nat.shiftLeft_eq]
    ring
  refine ⟨fun c hc6 => ?_, ?_⟩
  · rw [hv2]
    unfold selCM
    rw [Nat.one_shiftLeft]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_shiftRight, SwarSieve.lowMask_bit]
    by_cases hj : j < 9 * 2^h
    · have hc5 : 9 * 2^h * c ≤ 9 * 2^h * 5 := Nat.mul_le_mul_left (9 * 2^h) (show c ≤ 5 by omega)
      have hlt : 9 * 2^h * c + j < 54 * 2^h := by omega
      rw [decide_eq_true hj, Bool.and_true, low_part hFlt hlt, word_testBit _ hP hc6 hj]
    · rw [decide_eq_false hj, Bool.and_false]
      exact (bit_of_lt (hP c hc6) (by omega)).symm
  · rw [hv2]
    unfold selTM
    rw [Nat.one_shiftLeft]
    show _ = packed 26 (2^h) (fun i => cnt 0 i + cnt 5 i + cnt 6 i + cnt 8 i + cnt 3 i + cnt 2 i)
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_shiftRight, SwarSieve.lowMask_bit]
    by_cases hj : j < 26 * 2^h
    · rw [decide_eq_true hj, Bool.and_true, high_part hFlt j, low_part hGlt hj]
    · rw [decide_eq_false hj, Bool.and_false]
      exact (bit_of_lt hGlt (by omega)).symm
theorem okSeg_cond {s h hu cmin j0 cap : ℕ}
    (hok : Pilot.Seg9.okSeg h (Pilot.Seg9.segRec s h hu cmin j0 cap) = true) :
    (Hist.batchR 9 16 s h hu cmin j0 cap).1 = true ∧ Hist.pre 9 16 hu cmin cap = true := by
  rw [okSeg_link, segRec_link] at hok
  exact okSegM_cond hok
theorem segRec_slices {s h hu cmin j0 cap : ℕ} (h3 : 3 ≤ h) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256)
    (hY : (Hist.batchR 9 16 s h hu cmin j0 cap).2 = Yw h cnt)
    (h1 : (Hist.batchR 9 16 s h hu cmin j0 cap).1 = true) (h2 : Hist.pre 9 16 hu cmin cap = true) :
    (∀ c < 6, Pilot.Seg9.selC h c (Pilot.Seg9.segRec s h hu cmin j0 cap) =
      packed 9 (2^h) (fun i => cnt (S1Q9.rowOf c) i)) ∧
    Pilot.Seg9.selT h (Pilot.Seg9.segRec s h hu cmin j0 cap) = packed 26 (2^h) (fun i => cnt (S1Q9.rowOf 0) i +
      cnt (S1Q9.rowOf 1) i + cnt (S1Q9.rowOf 2) i + cnt (S1Q9.rowOf 3) i + cnt (S1Q9.rowOf 4) i +
      cnt (S1Q9.rowOf 5) i) := by
  rw [segRec_link]
  exact segRecM_slices h3 cnt hc hY h1 h2
end CutSound.HistSegRec
end
section
namespace CutSound.PWordLeaf
open CutSound.Word
theorem nl_eq (h : ℕ) : Pilot.SegP.nl h = SegQ.nlQ h := by
  unfold Pilot.SegP.nl SegQ.nlQ
  rw [Nat.one_shiftLeft]
theorem nl_le {h : ℕ} (h2 : 2 ≤ h) : SegQ.nlQ h ≤ 2 ^ (h - 1) := by
  unfold SegQ.nlQ
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [Nat.add_sub_cancel, Nat.pow_succ]
  omega
theorem leaf_eq {h hs w : ℕ} (h2 : 2 ≤ h) (hw : 0 < hs * w) {f : ℕ → ℕ} (fit : Fits (hs * w) (SegQ.nlQ h) f) :
    Pilot.Swar.spreadRows (hs * w) (2 * hs * w) (h - 1) (h - 1) (packed (hs * w) (SegQ.nlQ h) f) <<< (hs * w) =
      packed (2 * hs * w) (SegQ.nlQ h) f * 2 ^ (hs * w) := by
  have hn := nl_le h2
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (h - 1) = SegQ.nlQ h + m := ⟨2 ^ (h - 1) - SegQ.nlQ h, by omega⟩
  have hle : hs * w ≤ 2 * hs * w := by
    rw [Nat.mul_assoc]
    omega
  have fitE : Fits (hs * w) (2 ^ (h - 1)) (fun i => if i < SegQ.nlQ h then f i else 0) := by
    intro i _
    by_cases hi : i < SegQ.nlQ h
    · simp only [if_pos hi]
      exact fit i hi
    · simp only [if_neg hi]
      exact Nat.two_pow_pos _
  have e1 : packed (hs * w) (SegQ.nlQ h) f =
      packed (hs * w) (2 ^ (h - 1)) (fun i => if i < SegQ.nlQ h then f i else 0) := by
    rw [hm]
    exact packed_extend (hs * w) (SegQ.nlQ h) m f
  have e2 : packed (2 * hs * w) (2 ^ (h - 1)) (fun i => if i < SegQ.nlQ h then f i else 0) =
      packed (2 * hs * w) (SegQ.nlQ h) f := by
    rw [hm]
    exact (packed_extend (2 * hs * w) (SegQ.nlQ h) m f).symm
  rw [HistSegRec.spreadRows_link, e1, Swar.spreadRows_eq hw hle (h - 1) _ fitE, e2, Nat.shiftLeft_eq]
end CutSound.PWordLeaf
end
section
namespace CutSound.HistField
open CutSound.Word CutSound.SwarWord CutSound.Hist
theorem zero_word (w n : ℕ) : packed w n (fun _ => 0) = 0 := by simp [packed, word]
theorem concat_lt {x y a c : ℕ} (hx : x < 2^a) (hy : y < 2^c) : x + 2^a * y < 2^(a + c) := by
  have h1 : 2^a * (y + 1) ≤ 2^a * 2^c := Nat.mul_le_mul_left _ (show y + 1 ≤ 2^c by omega)
  rw [Nat.mul_add, Nat.mul_one] at h1
  rw [pow_add]
  omega
theorem single_lane (w N t v : ℕ) (ht : t < N) :
    v * 2^(w*t) = packed w N (fun k => if k = t then v else 0) := by
  have h1 := packed_shift w 1 t (fun _ => v)
  rw [packed_one] at h1
  rw [h1, packed_extend w (t+1) (N - (t+1)), show t + 1 + (N - (t+1)) = N by omega]
  apply pack_congr
  intro k _
  show (if k < t + 1 then (if t ≤ k then v else 0) else 0) = if k = t then v else 0
  by_cases hk : k = t
  · rw [if_pos (show k < t + 1 by omega), if_pos (show t ≤ k by omega), if_pos hk]
  · rw [if_neg hk]
    by_cases h2 : k < t + 1
    · rw [if_pos h2, if_neg (show ¬ t ≤ k by omega)]
    · rw [if_neg h2]
theorem single_one (w N t : ℕ) (ht : t < N) :
    2^(w*t) = packed w N (fun k => if k = t then 1 else 0) := by
  rw [← Nat.one_mul (2^(w*t))]
  exact single_lane w N t 1 ht
theorem two_part (w L N t v : ℕ) (f : ℕ → ℕ) (hL : L ≤ t) (ht : t < N) :
    packed w L f + v * 2^(w*t) =
      packed w N (fun k => if k < L then f k else if k = t then v else 0) := by
  rw [single_lane w N t v ht, packed_extend w L (N - L) f, show L + (N - L) = N by omega, pack_add]
  apply pack_congr
  intro k _
  show ((if k < L then f k else 0) + if k = t then v else 0) =
    if k < L then f k else if k = t then v else 0
  by_cases h1 : k < L
  · rw [if_pos h1, if_pos h1, if_neg (show ¬ k = t by omega), Nat.add_zero]
  · rw [if_neg h1, if_neg h1, Nat.zero_add]
theorem ite_one (x y : ℕ) : (if x = 1 then x * y else x) = (if x = 1 then y else x) := by
  by_cases h : x = 1
  · rw [if_pos h, if_pos h, h, Nat.one_mul]
  · rw [if_neg h, if_neg h]
def tauV (A b p : ℕ) : ℕ := Nat.mod (b * Swar.kap p A + Swar.dlt p) p
def tauW (A b : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, j => tauV A b p * 2^(64 * j) + tauW A b ps (j + 1)
theorem tauAddr_eq {n A : ℕ} (β : ℕ → ℕ) : ∀ (ps : List ℕ) (j : ℕ),
    (∀ p ∈ ps, 0 < p ∧ p < 2^32) → (∀ i < n, ∀ p ∈ ps, β i * Swar.kap p A + Swar.dlt p < 2^32) →
    tauAddr n A (packed C n β) ps j = packed C n (fun i => tauW A (β i) ps j)
  | [], j, _, _ => by
    show 0 = packed C n (fun _ => 0)
    rw [zero_word]
  | p :: ps, j, hp, hb => by
    have ih := tauAddr_eq β ps (j+1) (fun r hr => hp r (List.mem_cons_of_mem _ hr))
      (fun i hi r hr => hb i hi r (List.mem_cons_of_mem _ hr))
    obtain ⟨p0, p32⟩ := hp p List.mem_cons_self
    have Cp : 0 < C := by decide
    have C104 : 104 ≤ C := by decide
    have e : tauAddr n A (packed C n β) (p :: ps) j =
        ((packed C n β * Swar.kap p A + ones C n * Swar.dlt p -
          p * Swar.barrett C n (packed C n β * Swar.kap p A + ones C n * Swar.dlt p) p) <<< (64 * j)) +
          tauAddr n A (packed C n β) ps (j + 1) := rfl
    have ht : packed C n β * Swar.kap p A + ones C n * Swar.dlt p =
        packed C n (fun i => β i * Swar.kap p A + Swar.dlt p) := by
      rw [pack_scale, constant_eq C n _ Cp, pack_add]
    rw [e, ih, ht, Swar.barrett_eq C104 p0 p32 (fun i => β i * Swar.kap p A + Swar.dlt p)
        (fun i hi => hb i hi p List.mem_cons_self),
      scale_pack, pack_sub C n (fun i => β i * Swar.kap p A + Swar.dlt p)
        (fun i => p * ((β i * Swar.kap p A + Swar.dlt p) / p))
        (fun i _ => Nat.mul_div_le (β i * Swar.kap p A + Swar.dlt p) p),
      Nat.shiftLeft_eq, pack_scale, pack_add]
    apply pack_congr
    intro i _
    have h1 := nmod_add_div (β i * Swar.kap p A + Swar.dlt p) p
    show (β i * Swar.kap p A + Swar.dlt p - p * ((β i * Swar.kap p A + Swar.dlt p) / p)) * 2^(64 * j) +
        tauW A (β i) ps (j + 1) = tauV A (β i) p * 2^(64 * j) + tauW A (β i) ps (j + 1)
    rw [tauV, show β i * Swar.kap p A + Swar.dlt p - p * ((β i * Swar.kap p A + Swar.dlt p) / p) =
      Nat.mod (β i * Swar.kap p A + Swar.dlt p) p by omega]
theorem tauW_eq (A b : ℕ) : ∀ (ps : List ℕ) (j : ℕ),
    tauW A b ps j = 2^(64*j) * packed 64 ps.length (fun k => tauV A b (ps.getD k 0))
  | [], j => by
    show 0 = 2^(64*j) * packed 64 0 (fun k => tauV A b (List.getD [] k 0))
    rw [packed_zero, Nat.mul_zero]
  | p :: ps, j => by
    have ih := tauW_eq A b ps (j+1)
    have hw : packed 64 (p :: ps).length (fun k => tauV A b ((p :: ps).getD k 0)) =
        tauV A b p + 2^64 * packed 64 ps.length (fun k => tauV A b (ps.getD k 0)) := by
      rw [List.length_cons, Nat.add_comm ps.length 1]
      simp only [packed]
      rw [word_split, pow_one]
      congr 1
      · simp [word]
      · congr 1
        apply Finset.sum_congr rfl
        intro k _
        show tauV A b ((p :: ps).getD (1 + k) 0) * (2^64)^k = tauV A b (ps.getD k 0) * (2^64)^k
        rw [Nat.add_comm 1 k, List.getD_cons_succ]
    show tauV A b p * 2^(64 * j) + tauW A b ps (j + 1) = _
    rw [ih, hw]
    ring
theorem getD_mem : ∀ (ps : List ℕ) (k : ℕ), k < ps.length → ps.getD k 0 ∈ ps
  | [], k, h => absurd h (Nat.not_lt_zero k)
  | p :: ps, 0, _ => by rw [List.getD_cons_zero]; exact List.mem_cons_self
  | p :: ps, k+1, h => by
    rw [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (getD_mem ps k (by rw [List.length_cons] at h; omega))
theorem reach_blocks {p b n K : ℕ} (hp : 0 < p) (hb : 0 < b) (hK : K ≤ p) (hK2 : 2^K ≤ p)
    (o : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (ho : ∀ k < b, o k ≤ 1) (ha : ∀ i < n, ∀ k < b, a i k < 2^p) :
    Swar.reach p (packed (p*b) n (fun _ => packed p b o)) (packed (p*b) n (fun i => packed p b (a i))) K
        (packed (p*b) n (fun _ => packed p b o)) =
      packed (p*b) n (fun i => packed p b (fun k => if o k = 1 then 2^(Nat.mod (a i k) (2^K)) else o k)) := by
  have e1 : packed (p*b) n (fun _ => packed p b o) = packed p (n*b) (fun u => o (Nat.mod u b)) :=
    packed_blocks p b hb (fun _ k => o k) n
  have e2 : packed (p*b) n (fun i => packed p b (a i)) =
      packed p (n*b) (fun u => a (u / b) (Nat.mod u b)) :=
    packed_blocks p b hb a n
  have e3 : packed (p*b) n (fun i => packed p b (fun k => if o k = 1 then 2^(Nat.mod (a i k) (2^K)) else o k)) =
      packed p (n*b) (fun u => if o (Nat.mod u b) = 1 then 2^(Nat.mod (a (u / b) (Nat.mod u b)) (2^K))
        else o (Nat.mod u b)) :=
    packed_blocks p b hb (fun i k => if o k = 1 then 2^(Nat.mod (a i k) (2^K)) else o k) n
  have hub : ∀ u < n*b, u / b < n ∧ Nat.mod u b < b := fun u hu =>
    ⟨(Nat.div_lt_iff_lt_mul hb).mpr hu, nmod_lt u hb⟩
  have one_lt : 1 < 2^p := Nat.one_lt_two_pow_iff.mpr hp.ne'
  have ho' : ∀ u < n*b, o (Nat.mod u b) ≤ 1 := fun u hu => ho _ (hub u hu).2
  have af : Fits p (n*b) (fun u => a (u / b) (Nat.mod u b)) := fun u hu =>
    ha _ (hub u hu).1 _ (hub u hu).2
  have ff : Fits p (n*b) (fun u => o (Nat.mod u b)) := fun u hu => lt_of_le_of_lt (ho' u hu) one_lt
  have fit : ∀ u < n*b, o (Nat.mod u b) = 1 →
      o (Nat.mod u b) * 2^(Nat.mod (a (u / b) (Nat.mod u b)) (2^K)) < 2^p := fun u _ h1 => by
    rw [h1, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le (nmod_lt _ (Nat.two_pow_pos K)) hK2)
  rw [e1, e2, e3, Swar.reach_eq hp (fun u => o (Nat.mod u b)) (fun u => a (u / b) (Nat.mod u b)) ho' af K hK
    (fun u => o (Nat.mod u b)) ff fit]
  exact pack_congr _ _ (fun u _ => ite_one _ _)
theorem field_hot (L k t d : ℕ) (ht : k < L → t < 64) (hd : d < 64) :
    (if (if k < L then (1:ℕ) else if k = 11 then 1 else 0) = 1 then
        2^(Nat.mod (if k < L then t else if k = 11 then d else 0) (2^6))
      else (if k < L then (1:ℕ) else if k = 11 then 1 else 0)) =
      (if k < L then (2:ℕ)^t else if k = 11 then 2^d else 0) := by
  have h64 : (64:ℕ) ≤ 2^6 := by norm_num
  by_cases h1 : k < L
  · have a1 : (if k < L then (1:ℕ) else if k = 11 then 1 else 0) = 1 := if_pos h1
    have a2 : (if k < L then t else if k = 11 then d else 0) = t := if_pos h1
    have a3 : (if k < L then (2:ℕ)^t else if k = 11 then 2^d else 0) = 2^t := if_pos h1
    rw [a1, a2, a3, if_pos (rfl : (1:ℕ) = 1), nmod_of_lt (lt_of_lt_of_le (ht h1) h64)]
  · by_cases h2 : k = 11
    · have a1 : (if k < L then (1:ℕ) else if k = 11 then 1 else 0) = 1 := by rw [if_neg h1, if_pos h2]
      have a2 : (if k < L then t else if k = 11 then d else 0) = d := by rw [if_neg h1, if_pos h2]
      have a3 : (if k < L then (2:ℕ)^t else if k = 11 then 2^d else 0) = 2^d := by
        rw [if_neg h1, if_pos h2]
      rw [a1, a2, a3, if_pos (rfl : (1:ℕ) = 1), nmod_of_lt (lt_of_lt_of_le hd h64)]
    · have a1 : (if k < L then (1:ℕ) else if k = 11 then 1 else 0) = 0 := by rw [if_neg h1, if_neg h2]
      have a3 : (if k < L then (2:ℕ)^t else if k = 11 then 2^d else 0) = 0 := by
        rw [if_neg h1, if_neg h2]
      rw [a1, a3, if_neg (by decide : ¬ ((0:ℕ) = 1))]
theorem field_hot2 (k l : ℕ) (hl : l < 128) :
    (if (if k = 6 then (1:ℕ) else 0) = 1 then 2^(Nat.mod (if k = 6 then l else 0) (2^7))
      else (if k = 6 then (1:ℕ) else 0)) = (if k = 6 then (2:ℕ)^l else 0) := by
  by_cases h : k = 6
  · have a1 : (if k = 6 then (1:ℕ) else 0) = 1 := if_pos h
    have a2 : (if k = 6 then l else 0) = l := if_pos h
    have a3 : (if k = 6 then (2:ℕ)^l else 0) = 2^l := if_pos h
    rw [a1, a2, a3, if_pos (rfl : (1:ℕ) = 1), nmod_of_lt (lt_of_lt_of_le hl (by norm_num))]
  · have a1 : (if k = 6 then (1:ℕ) else 0) = 0 := if_neg h
    have a3 : (if k = 6 then (2:ℕ)^l else 0) = 0 := if_neg h
    rw [a1, a3, if_neg (by decide : ¬ ((0:ℕ) = 1))]
theorem op1_eq (n L : ℕ) (hL : L ≤ 11) :
    ones C n * (fieldStarts L + (1 <<< 704)) =
      packed (64*16) n (fun _ => packed 64 16 (fun k => if k < L then 1 else if k = 11 then 1 else 0)) := by
  have h : fieldStarts L + (1 <<< 704) =
      packed 64 16 (fun k => if k < L then 1 else if k = 11 then 1 else 0) := by
    rw [fieldStarts_eq, Nat.one_shiftLeft, show (2:ℕ)^704 = 1 * 2^(64*11) by norm_num]
    exact two_part 64 L 16 11 1 (fun _ => 1) hL (by norm_num)
  show ones (64*16) n * (fieldStarts L + (1 <<< 704)) = _
  rw [h, constant_eq (64*16) n _ (by norm_num)]
theorem addr_eq {n A : ℕ} (ps : List ℕ) (hL : ps.length ≤ 11) (hp : ∀ p ∈ ps, 0 < p ∧ p < 2^32)
    (β dl : ℕ → ℕ) (hb : ∀ i < n, ∀ p ∈ ps, β i * Swar.kap p A + Swar.dlt p < 2^32) :
    tauAddr n A (packed C n β) ps 0 + (packed C n dl <<< 704) =
      packed (64*16) n (fun i => packed 64 16 (fun k =>
        if k < ps.length then tauV A (β i) (ps.getD k 0) else if k = 11 then dl i else 0)) := by
  have e704 : (2:ℕ)^704 = 2^(64*11) := by norm_num
  rw [tauAddr_eq β ps 0 hp hb, Nat.shiftLeft_eq, pack_scale, pack_add]
  refine pack_congr _ _ (fun i _ => ?_)
  show tauW A (β i) ps 0 + dl i * 2^704 = _
  rw [tauW_eq, Nat.mul_zero, pow_zero, Nat.one_mul, e704]
  exact two_part 64 ps.length 16 11 (dl i) _ hL (by norm_num)
theorem oh1_eq {n A : ℕ} (ps : List ℕ) (hL : ps.length ≤ 11) (hp : ∀ p ∈ ps, 0 < p ∧ p ≤ 64)
    (β dl : ℕ → ℕ) (hb : ∀ i < n, ∀ p ∈ ps, β i * Swar.kap p A + Swar.dlt p < 2^32)
    (hd : ∀ i < n, dl i < 64) :
    Swar.reach 64 (ones C n * (fieldStarts ps.length + (1 <<< 704)))
        (tauAddr n A (packed C n β) ps 0 + (packed C n dl <<< 704)) 6
        (ones C n * (fieldStarts ps.length + (1 <<< 704))) =
      packed C n (fun i => packed 64 ps.length (fun k => 2^(tauV A (β i) (ps.getD k 0))) + 2^(704 + dl i)) := by
  have hp32 : ∀ p ∈ ps, 0 < p ∧ p < 2^32 := fun p hm =>
    ⟨(hp p hm).1, lt_of_le_of_lt (hp p hm).2 (by norm_num)⟩
  have hτ : ∀ i, ∀ k < ps.length, tauV A (β i) (ps.getD k 0) < 64 := fun i k hk =>
    lt_of_lt_of_le (nmod_lt _ (hp _ (getD_mem ps k hk)).1) (hp _ (getD_mem ps k hk)).2
  have ho : ∀ k < 16, (if k < ps.length then (1:ℕ) else if k = 11 then 1 else 0) ≤ 1 := fun k _ => by
    split_ifs <;> omega
  have ha : ∀ i < n, ∀ k < 16,
      (if k < ps.length then tauV A (β i) (ps.getD k 0) else if k = 11 then dl i else 0) < 2^64 :=
    fun i hi k _ => by
      split_ifs with h1 h2
      · exact lt_of_lt_of_le (hτ i k h1) (by norm_num)
      · exact lt_of_lt_of_le (hd i hi) (by norm_num)
      · exact Nat.two_pow_pos 64
  have e704 : (2:ℕ)^704 = 2^(64*11) := by norm_num
  have lane : ∀ i < n, packed 64 16 (fun k =>
      if (if k < ps.length then (1:ℕ) else if k = 11 then 1 else 0) = 1 then
        2^(Nat.mod (if k < ps.length then tauV A (β i) (ps.getD k 0) else if k = 11 then dl i else 0) (2^6))
      else (if k < ps.length then (1:ℕ) else if k = 11 then 1 else 0)) =
      packed 64 ps.length (fun k => 2^(tauV A (β i) (ps.getD k 0))) + 2^(704 + dl i) := by
    intro i hi
    rw [pow_add (2:ℕ) 704 (dl i), e704, Nat.mul_comm (2^(64*11)) (2^(dl i)),
      two_part 64 ps.length 16 11 (2^(dl i)) (fun k => 2^(tauV A (β i) (ps.getD k 0))) hL (by norm_num)]
    exact pack_congr _ _ (fun k _ => field_hot ps.length k _ (dl i) (fun hk => hτ i k hk) (hd i hi))
  rw [op1_eq n ps.length hL, addr_eq ps hL hp32 β dl hb,
    reach_blocks (p := 64) (b := 16) (n := n) (K := 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun k => if k < ps.length then 1 else if k = 11 then 1 else 0)
      (fun i k => if k < ps.length then tauV A (β i) (ps.getD k 0) else if k = 11 then dl i else 0) ho ha]
  exact pack_congr _ _ lane
theorem oh2_eq {n : ℕ} (la : ℕ → ℕ) (hla : ∀ i < n, la i < 128) :
    Swar.reach 128 (ones C n <<< 768) (packed C n la <<< 768) 7 (ones C n <<< 768) =
      packed C n (fun i => 2^(768 + la i)) := by
  have e768 : (2:ℕ)^768 = 2^(128*6) := by norm_num
  have h1 : ones C n <<< 768 =
      packed (128*8) n (fun _ => packed 128 8 (fun k => if k = 6 then 1 else 0)) := by
    show ones (128*8) n <<< 768 = _
    rw [Nat.shiftLeft_eq, constant_eq (128*8) n _ (by norm_num), e768, single_one 128 8 6 (by norm_num)]
  have h2 : packed C n la <<< 768 =
      packed (128*8) n (fun i => packed 128 8 (fun k => if k = 6 then la i else 0)) := by
    rw [Nat.shiftLeft_eq, pack_scale, e768]
    exact pack_congr _ _ (fun i _ => single_lane 128 8 6 (la i) (by norm_num))
  have ho : ∀ k < 8, (if k = 6 then (1:ℕ) else 0) ≤ 1 := fun k _ => by split_ifs <;> omega
  have ha : ∀ i < n, ∀ k < 8, (if k = 6 then la i else 0) < 2^128 := fun i hi k _ => by
    split_ifs
    · exact lt_of_lt_of_le (hla i hi) (by norm_num)
    · exact Nat.two_pow_pos 128
  have lane : ∀ i < n, packed 128 8 (fun k =>
      if (if k = 6 then (1:ℕ) else 0) = 1 then 2^(Nat.mod (if k = 6 then la i else 0) (2^7))
      else (if k = 6 then (1:ℕ) else 0)) = 2^(768 + la i) := by
    intro i hi
    rw [pow_add (2:ℕ) 768 (la i), e768, Nat.mul_comm (2^(128*6)) (2^(la i)),
      single_lane 128 8 6 (2^(la i)) (by norm_num)]
    exact pack_congr _ _ (fun k _ => field_hot2 k (la i) (hla i hi))
  rw [h1, h2, reach_blocks (p := 128) (b := 8) (n := n) (K := 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun k => if k = 6 then 1 else 0) (fun i k => if k = 6 then la i else 0) ho ha]
  exact pack_congr _ _ lane
def cwdL (T : ℕ → ℕ) (L d l : ℕ) : ℕ :=
  packed 64 L (fun k => 2^(T k)) + 2^704 * (2^d - 1 + 2^64 * (2^l - 1))
theorem cwd_lane (P d l : ℕ) :
    P + 2^(704 + d) + 2^(768 + l) - (2^704 + 2^768) = P + 2^704 * (2^d - 1 + 2^64 * (2^l - 1)) := by
  obtain ⟨X, hX⟩ : ∃ X, 2^d = X + 1 := ⟨2^d - 1, by have := Nat.two_pow_pos d; omega⟩
  obtain ⟨Y, hY⟩ : ∃ Y, 2^l = Y + 1 := ⟨2^l - 1, by have := Nat.two_pow_pos l; omega⟩
  have eX : 2^d - 1 = X := by omega
  have eY : 2^l - 1 = Y := by omega
  have e768 : (2:ℕ)^768 = 2^704 * 2^64 := pow_add 2 704 64
  rw [pow_add (2:ℕ) 704 d, pow_add (2:ℕ) 768 l, eX, eY, hX, hY]
  apply Nat.sub_eq_of_eq_add
  rw [e768]
  ring
theorem cwd_eq {n : ℕ} (P dl la : ℕ → ℕ) :
    packed C n (fun i => P i + 2^(704 + dl i)) + packed C n (fun i => 2^(768 + la i)) -
        ones C n * ((1 <<< 704) + (1 <<< 768)) =
      packed C n (fun i => P i + 2^704 * (2^(dl i) - 1 + 2^64 * (2^(la i) - 1))) := by
  have Cp : 0 < C := by decide
  rw [pack_add, constant_eq C n _ Cp, Nat.one_shiftLeft, Nat.one_shiftLeft,
    pack_sub C n (fun i => P i + 2^(704 + dl i) + 2^(768 + la i)) (fun _ => 2^704 + 2^768)
      (fun i _ => by
        have a := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_add_right 704 (dl i))
        have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_add_right 768 (la i))
        show 2^704 + 2^768 ≤ P i + 2^(704 + dl i) + 2^(768 + la i)
        omega)]
  exact pack_congr _ _ (fun i _ => cwd_lane (P i) (dl i) (la i))
theorem compact_cwd {n A : ℕ} (ps : List ℕ) (hL : ps.length ≤ 11) (hp : ∀ p ∈ ps, 0 < p ∧ p ≤ 64)
    (β dl la : ℕ → ℕ) (hb : ∀ i < n, ∀ p ∈ ps, β i * Swar.kap p A + Swar.dlt p < 2^32)
    (hd : ∀ i < n, dl i < 64) (hla : ∀ i < n, la i < 128) :
    Swar.reach 64 (ones C n * (fieldStarts ps.length + (1 <<< 704)))
        (tauAddr n A (packed C n β) ps 0 + (packed C n dl <<< 704)) 6
        (ones C n * (fieldStarts ps.length + (1 <<< 704))) +
      Swar.reach 128 (ones C n <<< 768) (packed C n la <<< 768) 7 (ones C n <<< 768) -
        ones C n * ((1 <<< 704) + (1 <<< 768)) =
      packed C n (fun i => cwdL (fun k => tauV A (β i) (ps.getD k 0)) ps.length (dl i) (la i)) := by
  rw [oh1_eq ps hL hp β dl hb hd, oh2_eq la hla]
  exact cwd_eq (fun i => packed 64 ps.length (fun k => 2^(tauV A (β i) (ps.getD k 0)))) dl la
theorem tauBits (T : ℕ → ℕ) (L : ℕ) (hT : ∀ k < L, T k < 64) (b : ℕ) :
    (packed 64 L (fun k => 2^(T k))).testBit b =
      (decide (b / 64 < L) && decide (T (b / 64) = Nat.mod b 64)) := by
  have hf : ∀ k < L, (fun k => 2^(T k)) k < 2^64 := fun k hk =>
    Nat.pow_lt_pow_right (by decide) (hT k hk)
  by_cases hb : b / 64 < L
  · have e : 64 * (b / 64) + Nat.mod b 64 = b := Nat.div_add_mod b 64
    have h1 := word_testBit (fun k => 2^(T k)) hf hb (nmod_lt b (show 0 < 64 by decide))
    rw [e] at h1
    have h2 : (packed 64 L (fun k => 2^(T k))).testBit b = decide (T (b / 64) = Nat.mod b 64) := by
      rw [← Nat.testBit_two_pow]
      exact h1
    rw [h2, decide_eq_true hb, Bool.true_and]
  · have h3 : 64 * L ≤ b := by omega
    rw [high_bit _ hf h3, decide_eq_false hb, Bool.false_and]
theorem cwd_bit (T : ℕ → ℕ) (L d l : ℕ) (hL : L ≤ 11) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64) (b : ℕ) :
    (cwdL T L d l).testBit b =
      if b < 704 then (decide (b / 64 < L) && decide (T (b / 64) = Nat.mod b 64))
      else if b < 768 then decide (b - 704 < d) else decide (b - 768 < l) := by
  have hf : ∀ k < L, (fun k => 2^(T k)) k < 2^64 := fun k hk =>
    Nat.pow_lt_pow_right (by decide) (hT k hk)
  have hP : packed 64 L (fun k => 2^(T k)) < 2^704 :=
    lt_of_lt_of_le (packed_lt 64 L _ hf) (Nat.pow_le_pow_right (by decide) (by omega))
  have hD : 2^d - 1 < 2^64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
    have := Nat.two_pow_pos d
    omega
  rw [cwdL, Nat.add_comm (packed 64 L _), Nat.testBit_two_pow_mul_add _ hP, Nat.add_comm (2^d - 1),
    Nat.testBit_two_pow_mul_add _ hD, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    tauBits T L hT]
  by_cases h1 : b < 704
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : b < 768
    · rw [if_pos (show b - 704 < 64 by omega), if_pos h2]
    · rw [if_neg (show ¬ b - 704 < 64 by omega), if_neg h2, show b - 704 - 64 = b - 768 by omega]
theorem cwdL_tau {T : ℕ → ℕ} {L : ℕ} (d l : ℕ) (hL : L ≤ 11) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64)
    {j t : ℕ} (hj : j < L) (ht : t < 64) : (cwdL T L d l).testBit (64*j + t) = decide (T j = t) := by
  have e1 : (64*j + t) / 64 = j := by omega
  have e2 : Nat.mod (64*j + t) 64 = t := by rw [Nat.add_comm, nmod_add_mul, nmod_of_lt ht]
  rw [cwd_bit T L d l hL hT hd, if_pos (show 64*j + t < 704 by omega), e1, e2, decide_eq_true hj,
    Bool.true_and]
theorem cwdL_d {T : ℕ → ℕ} {L : ℕ} (d l : ℕ) (hL : L ≤ 11) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64)
    {r : ℕ} (hr : r < 64) : (cwdL T L d l).testBit (704 + r) = decide (r < d) := by
  rw [cwd_bit T L d l hL hT hd, if_neg (show ¬ 704 + r < 704 by omega),
    if_pos (show 704 + r < 768 by omega), show 704 + r - 704 = r by omega]
theorem cwdL_lam {T : ℕ → ℕ} {L : ℕ} (d l : ℕ) (hL : L ≤ 11) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64)
    (r : ℕ) : (cwdL T L d l).testBit (768 + r) = decide (r < l) := by
  rw [cwd_bit T L d l hL hT hd, if_neg (show ¬ 768 + r < 704 by omega),
    if_neg (show ¬ 768 + r < 768 by omega), show 768 + r - 768 = r by omega]
theorem cwdL_lt (T : ℕ → ℕ) (L d l : ℕ) (hL : L ≤ 11) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64)
    (hl : l ≤ 128) : cwdL T L d l < 2^C := by
  have hf : ∀ k < L, (fun k => 2^(T k)) k < 2^64 := fun k hk =>
    Nat.pow_lt_pow_right (by decide) (hT k hk)
  have hP : packed 64 L (fun k => 2^(T k)) < 2^704 :=
    lt_of_lt_of_le (packed_lt 64 L _ hf) (Nat.pow_le_pow_right (by decide) (by omega))
  have hD : 2^d - 1 < 2^64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
    have := Nat.two_pow_pos d
    omega
  have hE : 2^l - 1 < 2^128 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hl
    have := Nat.two_pow_pos l
    omega
  have h1 := concat_lt hP (concat_lt hD hE)
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by decide))
end CutSound.HistField
end
section
namespace CutSound.HistData
open CutSound.Word CutSound.SwarWord CutSound.Hist
def sig (n x : ℕ) : ℕ := x / 8 + n / 8 * Nat.mod x 8
def dataY (q rb h hu cmin tr : ℕ) : ℕ :=
  let n := 1 <<< h
  let U := q <<< hu
  let Un := U * n
  let S := strikeAligned n U (alignedPrimes q) ||| strikePhase n U tr (phasePrimes q) 0
  strict (lowMask Un - (S &&& lowMask Un)) fun X =>
  let lv := Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)
  let hiRows := (tr >>> (704 * n)) &&& lowMask ((1 <<< lv) * n)
  let valid := (lowMask (q * cmin * n) |||
    ((Swar.spreadRows n (q * n) lv lv hiRows * ones n q) <<< (q * cmin * n))) &&& lowMask Un
  let invLo := (tr >>> (768 * n)) &&& lowMask (q * n)
  strict (X &&& valid) fun Lw =>
  strict (X &&& invLo) fun Dw =>
  let qn := q * n
  let notLast := lowMask qn - ((ones n q * 255) <<< (n - 8))
  let zl := fun (t : ℕ) => Fold.rotr qn t (Fold.foldTo qn hu (Lw &&& (ones 8 (Un / 8) <<< t)))
  let zd := fun (t : ℕ) => (Dw &&& (ones 8 (qn / 8) <<< t)) >>> t
  let cnt := fun (t : ℕ) =>
    if t = 7 then ((zl 7 &&& notLast) + ((zd 7 >>> 8) &&& notLast)) - (zd 7 &&& notLast)
    else (zl t + (((zd t >>> 8) &&& notLast) + ((zd (t + 1) &&& ones n q) <<< (n - 8)))) - zd t
  cnt 0 + (cnt 1 <<< (rb * n)) + (cnt 2 <<< (2 * rb * n)) + (cnt 3 <<< (3 * rb * n)) +
    (cnt 4 <<< (4 * rb * n)) + (cnt 5 <<< (5 * rb * n)) + (cnt 6 <<< (6 * rb * n)) + (cnt 7 <<< (7 * rb * n))
theorem batchR_fst (q rb s h hu cmin j0 cap : ℕ) :
    (batchR q rb s h hu cmin j0 cap).1 = (compactStage q s h hu cmin j0 cap).1 := by
  simp only [batchR, strict_eq]
theorem batchR_snd (q rb s h hu cmin j0 cap : ℕ) :
    (batchR q rb s h hu cmin j0 cap).2 = dataY q rb h hu cmin (compactStage q s h hu cmin j0 cap).2 := by
  simp only [batchR, dataY, strict_eq]
theorem toNat_bit0 (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> rfl
def bw (N : ℕ) (f : ℕ → Bool) : ℕ := packed 1 N (fun i => (f i).toNat)
theorem bw_fits (N : ℕ) (f : ℕ → Bool) : Fits 1 N (fun i => (f i).toNat) := fun i _ => by
  show (f i).toNat < 2^1
  rw [pow_one]
  exact Bool.toNat_lt (f i)
theorem p1_bit {N : ℕ} (g : ℕ → ℕ) (hg : Fits 1 N g) {i : ℕ} (hi : i < N) :
    (packed 1 N g).testBit i = (g i).testBit 0 := by
  have h1 := word_testBit (w := 1) g hg hi (show 0 < 1 by decide)
  rwa [Nat.one_mul, Nat.add_zero] at h1
theorem bw_bit (N : ℕ) (f : ℕ → Bool) (i : ℕ) : (bw N f).testBit i = (decide (i < N) && f i) := by
  by_cases hi : i < N
  · rw [bw, p1_bit _ (bw_fits N f) hi, toNat_bit0, decide_eq_true hi, Bool.true_and]
  · rw [bw, high_bit (t := i) _ (bw_fits N f) (by omega), decide_eq_false hi, Bool.false_and]
theorem bw_lt (N : ℕ) (f : ℕ → Bool) : bw N f < 2^N := by
  have := packed_lt 1 N _ (bw_fits N f)
  rwa [Nat.one_mul] at this
theorem bit_of_lt {x N i : ℕ} (hx : x < 2^N) (hi : N ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
theorem eq_bw {x N : ℕ} (f : ℕ → Bool) (hx : x < 2^N) (h : ∀ i < N, x.testBit i = f i) : x = bw N f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bw_bit]
  by_cases hi : i < N
  · rw [h i hi, decide_eq_true hi, Bool.true_and]
  · rw [decide_eq_false hi, Bool.false_and]
    exact bit_of_lt hx (by omega)
theorem row_lt {n u x U : ℕ} (hu : u < U) (hx : x < n) : u * n + x < U * n := by
  have h1 : (u + 1) * n ≤ U * n := Nat.mul_le_mul_right n hu
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega
theorem row_ge {n u x U : ℕ} (hu : U ≤ u) : U * n ≤ u * n + x := by
  have := Nat.mul_le_mul_right n hu
  omega
theorem row_mod {n p u x : ℕ} (hp : 0 < p) (hx : x < n) :
    Nat.mod (u * n + x) (p * n) = Nat.mod u p * n + x := by
  have e1 := nmod_add_div u p
  have hlt : Nat.mod u p * n + x < p * n := row_lt (nmod_lt u hp) hx
  have e2 : u * n + x = (Nat.mod u p * n + x) + p * n * (u / p) := by
    conv_lhs => rw [← e1]
    ring
  rw [e2, nmod_add_mul, nmod_of_lt hlt]
theorem field_bit (tr k m y : ℕ) (hy : y < m) : ((tr >>> k) &&& lowMask m).testBit y = tr.testBit (k + y) := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight, SwarSieve.lowMask_bit, decide_eq_true hy, Bool.and_true]
theorem lowMask_lt (k : ℕ) : lowMask k < 2^k := by
  rw [lowMask_eq]
  exact Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos
theorem const_bit {w M y : ℕ} (wp : 0 < w) (hy : y < 2^w) (i : ℕ) :
    (packed w M (fun _ => y)).testBit i = (decide (i < w * M) && y.testBit (Nat.mod i w)) := by
  by_cases hi : i < w * M
  · have hj : i / w < M := (Nat.div_lt_iff_lt_mul wp).mpr (by rw [Nat.mul_comm]; exact hi)
    have e : w * (i / w) + Nat.mod i w = i := Nat.div_add_mod i w
    have h1 := word_testBit (fun _ => y) (fun _ _ => hy) hj (nmod_lt i wp)
    rw [e] at h1
    rw [h1, decide_eq_true hi, Bool.true_and]
  · rw [high_bit (t := i) (fun _ => y) (fun _ _ => hy) (by omega), decide_eq_false hi, Bool.false_and]
theorem bitLen_cover {U p : ℕ} (hp : 0 < p) (hU : U < 2^39) :
    U < p * 2^(Swar.bitLen 40 (U / p + 1)) := by
  have h0 := Nat.div_le_self U p
  have h1 : U / p + 1 < 2^40 := by
    have : (2:ℕ)^39 < 2^40 := by norm_num
    omega
  have h2 := Swar.lt_two_pow_bitLen 40 (U / p + 1) h1
  have h3 := nmod_add_div U p
  have h4 := nmod_lt U hp
  have h5 : p * (U / p + 1) ≤ p * 2^(Swar.bitLen 40 (U / p + 1)) := Nat.mul_le_mul_left p (le_of_lt h2)
  rw [Nat.mul_add, Nat.mul_one] at h5
  omega
theorem exists_cons_iff {P : ℕ → Prop} (p : ℕ) (ps : List ℕ) :
    (∃ r ∈ p :: ps, P r) ↔ P p ∨ ∃ r ∈ ps, P r := by
  constructor
  · rintro ⟨r, hr, h⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact Or.inl h
    · exact Or.inr ⟨r, hr', h⟩
  · rintro (h | ⟨r, hr, h⟩)
    · exact ⟨p, List.mem_cons_self, h⟩
    · exact ⟨r, List.mem_cons_of_mem _ hr, h⟩
theorem strikePhase_bit {n U tr A : ℕ} (β : ℕ → ℕ) (np : 0 < n) (hU : U < 2^39) :
    ∀ (ps : List ℕ) (j : ℕ), (∀ p ∈ ps, p / 2 * 2 + 1 = p ∧ p ≤ 64) →
    (∀ k < ps.length, ∀ t < 64, ∀ x < n, tr.testBit ((64 * (j + k) + t) * n + x) =
      decide (HistField.tauV A (β (sig n x)) (ps.getD k 0) = t)) →
    ∀ u < U, ∀ x < n, (strikePhase n U tr ps j).testBit (u * n + x) =
      decide (∃ p ∈ ps, p ∣ A * β (sig n x) + 2 * u + 1)
  | [], j, _, _, u, _, x, _ => by
    show (0:ℕ).testBit (u * n + x) = _
    rw [Nat.zero_testBit]
    simp
  | p :: ps, j, hps, hT, u, hu, x, hx => by
    obtain ⟨hodd, hp64⟩ := hps p List.mem_cons_self
    have hp0 : 0 < p := by omega
    have ih := strikePhase_bit β np hU ps (j+1) (fun r hr => hps r (List.mem_cons_of_mem _ hr))
      (fun k hk t ht x hx => by
        have h1 := hT (k+1) (by rw [List.length_cons]; omega) t ht x hx
        rw [show j + 1 + k = j + (k + 1) by omega, h1, List.getD_cons_succ]) u hu x hx
    have e : strikePhase n U tr (p :: ps) j =
        pattern (p * n) ((tr >>> (64 * j * n)) &&& lowMask (p * n)) (Swar.bitLen 40 (U / p + 1)) |||
          strikePhase n U tr ps (j + 1) := rfl
    have hB : (tr >>> (64 * j * n)) &&& lowMask (p * n) < 2^(p * n) :=
      lt_of_le_of_lt Nat.and_le_right (lowMask_lt _)
    have hK := bitLen_cover hp0 hU
    have hin : u * n + x < p * n * 2^(Swar.bitLen 40 (U / p + 1)) := by
      have h2 : p * n * 2^(Swar.bitLen 40 (U / p + 1)) = (p * 2^(Swar.bitLen 40 (U / p + 1))) * n := by ring
      rw [h2]
      exact row_lt (by omega) hx
    have hpm := nmod_lt u hp0
    have hlt : Nat.mod u p * n + x < p * n := row_lt hpm hx
    have hfield : tr.testBit (64 * j * n + (Nat.mod u p * n + x)) =
        decide (HistField.tauV A (β (sig n x)) p = Nat.mod u p) := by
      have h1 := hT 0 (by rw [List.length_cons]; omega) (Nat.mod u p) (by omega) x hx
      rw [Nat.add_zero, List.getD_cons_zero] at h1
      rw [← h1]
      congr 1
      ring
    rw [e, Nat.testBit_or, pattern_eq, const_bit (Nat.mul_pos hp0 np) hB, decide_eq_true hin, Bool.true_and,
      row_mod hp0 hx, field_bit _ _ _ _ hlt, hfield, ih, ← Bool.decide_or]
    apply decide_eq_decide.mpr
    rw [exists_cons_iff, Swar.phase_iff hodd]
    exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl
theorem strikeAligned_bit {n U : ℕ} (np : 0 < n) (hU : U < 2^39) : ∀ (rs : List ℕ),
    (∀ r ∈ rs, r / 2 * 2 + 1 = r) →
    ∀ u < U, ∀ x < n, (strikeAligned n U rs).testBit (u * n + x) = decide (∃ r ∈ rs, r ∣ 2 * u + 1)
  | [], _, u, _, x, _ => by
    show (0:ℕ).testBit (u * n + x) = _
    rw [Nat.zero_testBit]
    simp
  | r :: rs, hrs, u, hu, x, hx => by
    have hodd := hrs r List.mem_cons_self
    have hr0 : 0 < r := by omega
    have ih := strikeAligned_bit np hU rs (fun r' h' => hrs r' (List.mem_cons_of_mem _ h')) u hu x hx
    have e : strikeAligned n U (r :: rs) =
        pattern (r * n) (lowMask n <<< (((r - 1) / 2) * n)) (Swar.bitLen 40 (U / r + 1)) |||
          strikeAligned n U rs := rfl
    have hK := bitLen_cover hr0 hU
    have hur : u < 2^(Swar.bitLen 40 (U / r + 1)) * r := by rw [Nat.mul_comm]; omega
    have hg : ∀ v < 2^(Swar.bitLen 40 (U / r + 1)) * r,
        (if r ∣ 2 * v + 1 then 2^n - 1 else 0) < 2^n := fun v _ => by
      split_ifs
      · exact Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
      · exact Nat.two_pow_pos n
    have h1 : (packed n (2^(Swar.bitLen 40 (U / r + 1)) * r)
        (fun v => if r ∣ 2 * v + 1 then 2^n - 1 else 0)).testBit (u * n + x) =
        (if r ∣ 2 * u + 1 then 2^n - 1 else 0).testBit x := by
      rw [Nat.mul_comm u n]
      exact word_testBit (fun v => if r ∣ 2 * v + 1 then 2^n - 1 else 0) hg hur hx
    have h2 : (if r ∣ 2 * u + 1 then 2^n - 1 else 0).testBit x = decide (r ∣ 2 * u + 1) := by
      by_cases hd : r ∣ 2 * u + 1
      · rw [if_pos hd, Nat.testBit_two_pow_sub_one, decide_eq_true hx, decide_eq_true hd]
      · rw [if_neg hd, Nat.zero_testBit, decide_eq_false hd]
    rw [e, Nat.testBit_or, ih, Swar.strike_aligned_rows n r _ hodd, h1, h2, ← Bool.decide_or]
    exact decide_eq_decide.mpr (exists_cons_iff (P := fun r' => r' ∣ 2 * u + 1) r rs).symm
theorem X_bit {n U tr A : ℕ} (β : ℕ → ℕ) (np : 0 < n) (hU : U < 2^39) (ap pp : List ℕ)
    (hap : ∀ r ∈ ap, r / 2 * 2 + 1 = r) (hpp : ∀ p ∈ pp, p / 2 * 2 + 1 = p ∧ p ≤ 64)
    (hT : ∀ k < pp.length, ∀ t < 64, ∀ x < n, tr.testBit ((64 * k + t) * n + x) =
      decide (HistField.tauV A (β (sig n x)) (pp.getD k 0) = t))
    {u x : ℕ} (hu : u < U) (hx : x < n) :
    (lowMask (U * n) - ((strikeAligned n U ap ||| strikePhase n U tr pp 0) &&& lowMask (U * n))).testBit
        (u * n + x) =
      decide ((¬ ∃ r ∈ ap, r ∣ 2 * u + 1) ∧ ¬ ∃ p ∈ pp, p ∣ A * β (sig n x) + 2 * u + 1) := by
  have hT0 : ∀ k < pp.length, ∀ t < 64, ∀ x < n, tr.testBit ((64 * (0 + k) + t) * n + x) =
      decide (HistField.tauV A (β (sig n x)) (pp.getD k 0) = t) := fun k hk t ht x hx => by
    rw [Nat.zero_add]
    exact hT k hk t ht x hx
  rw [Nat.land_comm, SwarSieve.strike_bit, SwarSieve.lowMask_bit, decide_eq_true (row_lt hu hx), Bool.true_and,
    Nat.testBit_or, strikeAligned_bit np hU ap hap u hu x hx, strikePhase_bit β np hU pp 0 hpp hT0 u hu x hx,
    ← Bool.decide_or, ← decide_not]
  exact decide_eq_decide.mpr not_or
theorem X_high {n U S i : ℕ} (hi : U * n ≤ i) :
    (lowMask (U * n) - (S &&& lowMask (U * n))).testBit i = false := by
  rw [Nat.land_comm, SwarSieve.strike_bit, SwarSieve.lowMask_bit, decide_eq_false (show ¬ i < U * n by omega),
    Bool.false_and]
def thermo (n : ℕ) (d : ℕ → ℕ) (r : ℕ) : ℕ := bw n (fun x => decide (r < d (sig n x)))
theorem hiRows_eq {n lv tr : ℕ} (d : ℕ → ℕ) (np : 0 < n) (hlv : 2^lv ≤ 64)
    (hT2 : ∀ r < 64, ∀ x < n, tr.testBit ((704 + r) * n + x) = decide (r < d (sig n x))) :
    (tr >>> (704 * n)) &&& lowMask (2^lv * n) = packed n (2^lv) (thermo n d) := by
  apply word_eq_of_testBit np _ (fun r _ => bw_lt n _)
  · intro r hr j hj
    have hlt : n * r + j < 2^lv * n := by
      rw [Nat.mul_comm n r]
      exact row_lt hr hj
    rw [field_bit _ _ _ _ hlt, show 704 * n + (n * r + j) = (704 + r) * n + j by ring,
      hT2 r (by omega) j hj]
    show decide (r < d (sig n j)) = (bw n (fun x => decide (r < d (sig n x)))).testBit j
    rw [bw_bit, decide_eq_true hj, Bool.true_and]
  · intro t ht
    have hc := Nat.mul_comm n (2^lv)
    rw [Nat.testBit_and, SwarSieve.lowMask_bit, decide_eq_false (show ¬ t < 2^lv * n by omega), Bool.and_false]
theorem valid_bit {n q U cmin lv tr : ℕ} (d : ℕ → ℕ) (np : 0 < n) (hq : 0 < q) (hlv : 2^lv ≤ 64)
    (hT2 : ∀ r < 64, ∀ x < n, tr.testBit ((704 + r) * n + x) = decide (r < d (sig n x)))
    (hd : ∀ x < n, d (sig n x) ≤ 2^lv) {u x : ℕ} (hu : u < U) (hx : x < n) :
    ((lowMask (q * cmin * n) |||
        ((Swar.spreadRows n (q * n) lv lv ((tr >>> (704 * n)) &&& lowMask ((1 <<< lv) * n)) * ones n q) <<<
          (q * cmin * n))) &&& lowMask (U * n)).testBit (u * n + x) =
      decide (u < q * cmin + q * d (sig n x)) := by
  have hle : n ≤ q * n := Nat.le_mul_of_pos_left n hq
  have hfit : Fits n (2^lv) (thermo n d) := fun r _ => bw_lt n _
  have hrep := replicate_rows n q (2^lv) np hq (thermo n d)
  rw [Nat.mul_comm n q] at hrep
  rw [Nat.one_shiftLeft, hiRows_eq d np hlv hT2, Swar.spreadRows_eq np hle lv (thermo n d) hfit, hrep,
    Nat.testBit_and, Nat.testBit_or, SwarSieve.lowMask_bit, SwarSieve.lowMask_bit, decide_eq_true (row_lt hu hx),
    Bool.and_true, Nat.testBit_shiftLeft]
  have hW : ∀ u' < 2^lv * q, (packed n (2^lv * q) (fun v => thermo n d (v / q))).testBit (u' * n + x) =
      decide (u' / q < d (sig n x)) := fun u' hu' => by
    have hf : ∀ v < 2^lv * q, (fun v => thermo n d (v / q)) v < 2^n := fun v _ => bw_lt n _
    rw [Nat.mul_comm u' n, word_testBit _ hf hu' hx, thermo, bw_bit, decide_eq_true hx, Bool.true_and]
  by_cases h1 : u < q * cmin
  · have a1 : u * n + x < q * cmin * n := row_lt h1 hx
    rw [decide_eq_true a1, Bool.true_or, decide_eq_true (show u < q * cmin + q * d (sig n x) by omega)]
  · have a1 : ¬ u * n + x < q * cmin * n := fun h => by
      have := row_ge (n := n) (x := x) (Nat.le_of_not_lt h1)
      omega
    have e1 : u * n + x - q * cmin * n = (u - q * cmin) * n + x := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right n (Nat.le_of_not_lt h1)
      omega
    rw [decide_eq_false a1, Bool.false_or, decide_eq_true (show u * n + x ≥ q * cmin * n by omega), Bool.true_and, e1]
    have hdx := hd x hx
    have hqd : q * d (sig n x) ≤ q * 2^lv := Nat.mul_le_mul_left q hdx
    have hdiv : (u - q * cmin) / q < d (sig n x) ↔ u - q * cmin < d (sig n x) * q := Nat.div_lt_iff_lt_mul hq
    by_cases h2 : u - q * cmin < 2^lv * q
    · rw [hW _ h2]
      apply decide_eq_decide.mpr
      rw [hdiv, Nat.mul_comm (d (sig n x)) q]
      omega
    · have hz : (packed n (2^lv * q) (fun v => thermo n d (v / q))).testBit ((u - q * cmin) * n + x) = false :=
        high_bit _ (fun v _ => bw_lt n _) (by rw [Nat.mul_comm n]; exact row_ge (Nat.le_of_not_lt h2))
      rw [hz, decide_eq_false]
      rw [Nat.mul_comm (2^lv) q] at h2
      omega
theorem invLo_bit {n q tr : ℕ} (lam : ℕ → ℕ)
    (hT3 : ∀ r < q, ∀ x < n, tr.testBit ((768 + r) * n + x) = decide (r < lam (sig n x)))
    {u x : ℕ} (hx : x < n) :
    ((tr >>> (768 * n)) &&& lowMask (q * n)).testBit (u * n + x) = decide (u < q ∧ u < lam (sig n x)) := by
  by_cases hu : u < q
  · rw [field_bit _ _ _ _ (row_lt hu hx), show 768 * n + (u * n + x) = (768 + u) * n + x by ring, hT3 u hu x hx]
    exact decide_eq_decide.mpr ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · have hge : ¬ u * n + x < q * n := fun h => by
      have := row_ge (n := n) (x := x) (Nat.le_of_not_lt hu)
      omega
    rw [Nat.testBit_and, SwarSieve.lowMask_bit, decide_eq_false hge, Bool.and_false]
    exact (decide_eq_false (fun h => hu h.1)).symm
end CutSound.HistData
end
section
namespace CutSound.HistPerm
open CutSound.Word CutSound.SwarWord CutSound.Hist
def tgt (h i : ℕ) : ℕ := if i < 10 then h + i else if i < h + 7 then i - 7 else i - h - 7
set_option maxRecDepth 100000 in
theorem tswaps_table : ∀ h < 18, 3 ≤ h →
    (∀ p ∈ tswaps h, p.2 < p.1 ∧ p.1 < h + 10) ∧ ∀ i < h + 10, Swar.rho (tswaps h) i = tgt h i := by
  decide +kernel
theorem tswaps_valid {h : ℕ} (h3 : 3 ≤ h) (h17 : h ≤ 17) : Swar.ValidL (h + 10) (tswaps h) :=
  (tswaps_table h (by omega) h3).1
theorem rho_tswaps {h : ℕ} (h3 : 3 ≤ h) (h17 : h ≤ 17) {i : ℕ} (hi : i < h + 10) :
    Swar.rho (tswaps h) i = tgt h i :=
  (tswaps_table h (by omega) h3).2 i hi
theorem bits3 {x y a c : ℕ} (z : ℕ) (hx : x < 2^a) (hy : y < 2^c) (t : ℕ) :
    (x + 2^a * (y + 2^c * z)).testBit t =
      if t < a then x.testBit t else if t < a + c then y.testBit (t - a) else z.testBit (t - a - c) := by
  rw [Nat.add_comm x, Nat.testBit_two_pow_mul_add _ hx, Nat.add_comm y, Nat.testBit_two_pow_mul_add _ hy]
  by_cases h1 : t < a
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : t < a + c
    · rw [if_pos (show t - a < c by omega), if_pos h2]
    · rw [if_neg (show ¬ t - a < c by omega), if_neg h2]
theorem idx_tswaps {h : ℕ} (h3 : 3 ≤ h) (h17 : h ≤ 17) {r v s : ℕ} (hr : r < 2^10) (hv : v < 2^(h-3))
    (hs : s < 2^3) :
    Swar.idxPerm (tswaps h) (s + 2^3 * (v + 2^(h-3) * r)) = r + 2^10 * (v + 2^(h-3) * s) := by
  have hL := tswaps_valid h3 h17
  have hj : s + 2^3 * (v + 2^(h-3) * r) < 2^(h+10) := by
    have := HistField.concat_lt hs (HistField.concat_lt hv hr)
    rwa [show 3 + (h - 3 + 10) = h + 10 by omega] at this
  have hk : r + 2^10 * (v + 2^(h-3) * s) < 2^(h+10) := by
    have := HistField.concat_lt hr (HistField.concat_lt hv hs)
    rwa [show 10 + (h - 3 + 3) = h + 10 by omega] at this
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Swar.idxPerm_bit (h+10) _ hL]
  by_cases hi : i < h + 10
  · rw [rho_tswaps h3 h17 hi, bits3 r hs hv, bits3 s hr hv, tgt]
    by_cases c1 : i < 10
    · rw [if_pos c1, if_pos c1, if_neg (show ¬ h + i < 3 by omega),
        if_neg (show ¬ h + i < 3 + (h - 3) by omega), show h + i - 3 - (h - 3) = i by omega]
    · rw [if_neg c1, if_neg c1]
      by_cases c2 : i < h + 7
      · rw [if_pos c2, if_neg (show ¬ i - 7 < 3 by omega), if_pos (show i - 7 < 3 + (h - 3) by omega),
          if_pos (show i < 10 + (h - 3) by omega), show i - 7 - 3 = i - 10 by omega]
      · rw [if_neg c2, if_pos (show i - h - 7 < 3 by omega),
          if_neg (show ¬ i < 10 + (h - 3) by omega), show i - 10 - (h - 3) = i - h - 7 by omega]
  · have hpow : 2^(h+10) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Swar.rho_high (h+10) _ hL i (by omega), Nat.testBit_lt_two_pow (lt_of_lt_of_le hj hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hk hpow)]
theorem cwd_lt {h : ℕ} (cl : ℕ → ℕ) (fit : Fits C (2^h) cl) : packed C (2^h) cl < 2^(2^(h+10)) := by
  have hC : C = 2^10 := rfl
  exact lt_of_lt_of_eq (packed_lt C (2^h) cl fit) (by rw [hC, ← pow_add, Nat.add_comm])
theorem tr_lt {h : ℕ} (h3 : 3 ≤ h) (h17 : h ≤ 17) (cl : ℕ → ℕ) (fit : Fits C (2^h) cl) :
    Swar.perm (h + 10) (tswaps h) (packed C (2^h) cl) < 2^(2^(h+10)) :=
  (Swar.perm_spec (h+10) _ (tswaps_valid h3 h17) _ (cwd_lt cl fit)).1
theorem tr_bit {h : ℕ} (h3 : 3 ≤ h) (h17 : h ≤ 17) (cl : ℕ → ℕ) (fit : Fits C (2^h) cl)
    {r v s : ℕ} (hr : r < 2^10) (hv : v < 2^(h-3)) (hs : s < 2^3) :
    (Swar.perm (h + 10) (tswaps h) (packed C (2^h) cl)).testBit (s + 2^3 * (v + 2^(h-3) * r)) =
      (cl (v + 2^(h-3) * s)).testBit r := by
  have hC : C = 2^10 := rfl
  have hl : v + 2^(h-3) * s < 2^h := by
    have := HistField.concat_lt hv hs
    rwa [show h - 3 + 3 = h by omega] at this
  have hw := word_testBit (w := C) cl fit hl (show r < C by rw [hC]; exact hr)
  rw [(Swar.perm_spec (h+10) _ (tswaps_valid h3 h17) _ (cwd_lt cl fit)).2, idx_tswaps h3 h17 hr hv hs,
    show r + 2^10 * (v + 2^(h-3) * s) = C * (v + 2^(h-3) * s) + r by rw [hC]; ring]
  exact hw
theorem tr_bit_rows {h : ℕ} (h3 : 3 ≤ h) (h17 : h ≤ 17) (cl : ℕ → ℕ) (fit : Fits C (2^h) cl)
    {r v s : ℕ} (hr : r < 1024) (hv : v < 2^(h-3)) (hs : s < 8) :
    (Swar.perm (h + 10) (tswaps h) (packed C (2^h) cl)).testBit (r * 2^h + (s + 8 * v)) =
      (cl (v + 2^(h-3) * s)).testBit r := by
  have e2 : (2:ℕ)^h = 2^3 * 2^(h-3) := by
    rw [← pow_add]
    congr 1
    omega
  have e : r * 2^h + (s + 8 * v) = s + 2^3 * (v + 2^(h-3) * r) := by
    rw [e2]
    ring
  rw [e]
  exact tr_bit h3 h17 cl fit (lt_of_lt_of_eq hr (by norm_num)) hv (lt_of_lt_of_eq hs (by norm_num))
end CutSound.HistPerm
end
section
namespace CutSound.HistCompact
open CutSound.Word CutSound.SwarWord CutSound.Hist
theorem C0 : 0 < C := by decide
theorem C8 : 8 ≤ C := by decide
theorem C9 : 9 ≤ C := by decide
theorem C34 : 34 ≤ C := by decide
theorem C62 : 62 ≤ C := by decide
theorem C104 : 104 ≤ C := by decide
theorem lt_C {v : ℕ} (hv : v < 2^48) : v < 2^C :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by decide))
theorem tile_fit {R W n j : ℕ} (hW : 368 ≤ W) (b : ℕ → ℕ × ℕ)
    (hb : ∀ i < n, Edge.Covers R i (b i)) (hcap : ∀ i < n, (b i).2 ≤ 2^161)
    {p : ℕ × ℕ} (cp : Edge.Covers R j p) (hp : p.2 ≤ 2^205)
    (same : Edge.roundW W n (packed W n (fun i => (b i).1)) p.1 =
      Edge.roundW W n (packed W n (fun i => (b i).2)) p.2) :
    ∀ i < n, Edge.ideal R (j + i) < 2^48 := by
  intro i hi
  have ordp : p.1 ≤ p.2 := Edge.covers_le cp
  have ord (t : ℕ) (ht : t < n) : (b t).1 ≤ (b t).2 := Edge.covers_le (hb t ht)
  have a := Edge.rounded_gen hW (fun i => (b i).1) (ordp.trans hp) (fun t ht => (ord t ht).trans (hcap t ht))
  have c := Edge.rounded_gen hW (fun i => (b i).2) hp hcap
  have eqw := (a.symm.trans same).trans c
  have fitA : Fits W n (fun i => Edge.ceilProd p.1 (b i).1) := fun t ht =>
    (Edge.ceilProd_lt (ordp.trans hp) ((ord t ht).trans (hcap t ht))).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have fitC : Fits W n (fun i => Edge.ceilProd p.2 (b i).2) := fun t ht =>
    (Edge.ceilProd_lt hp (hcap t ht)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have eqi := congrArg (lane W i) eqw
  rw [lane_word _ _ _ fitA hi, lane_word _ _ _ fitC hi] at eqi
  rw [← Edge.tight_product cp (hb i hi) eqi]
  exact Edge.ceilProd_lt (ordp.trans hp) ((ord i hi).trans (hcap i hi))
theorem edgesX_fit {R s h j0 : ℕ} (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (ok : (HEdge.edgesX s h j0).1 = true) :
    ∀ i < 2^h + 1, Edge.ideal R (j0 + i) < 2^48 := by
  have hcap : ∀ i < 2^h + 1, (HEdge.mext s h i).2 ≤ 2^161 := by
    intro i hi
    unfold HEdge.mext
    split_ifs with h1
    · exact ((HEdge.mhi_spec s h).2 i h1).trans hb.1
    · exact (HEdge.mhi_spec s h).1.trans hb.2
  simp only [HEdge.edgesX, HEdge.microX_eq hs hb.1, Nat.one_shiftLeft, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq] at ok
  have hp : (Edge.atIdx s j0).2 ≤ 2^205 := ok.1
  exact tile_fit (W := HEdge.C) (by rw [HEdge.C_eq]; omega) (HEdge.mext s h)
    (fun i hi => HEdge.mext_covers hs i hi) hcap (Edge.atIdx_covers hs hj) hp ok.2
def eW (s h j0 : ℕ) : ℕ := (HEdge.edgesX s h j0).2
def EW (s h j0 cap : ℕ) : ℕ := Swar.laneMin C (1 <<< h) (eW s h j0 &&& lowMask (C * (1 <<< h))) cap
def EnW (s h j0 cap : ℕ) : ℕ := Swar.laneMin C (1 <<< h) (eW s h j0 >>> C) cap
def betaW (q s h j0 cap : ℕ) : ℕ := Swar.barrett C (1 <<< h) (EW s h j0 cap) (2 * q)
def betanW (q s h j0 cap : ℕ) : ℕ := Swar.barrett C (1 <<< h) (EnW s h j0 cap) (2 * q)
def loW (q s h j0 cap : ℕ) : ℕ := EW s h j0 cap - 2 * q * betaW q s h j0 cap
def lamW (q s h j0 cap : ℕ) : ℕ := (loW q s h j0 cap >>> 1) &&& mask C (1 <<< h) 8
def c0W (q s h j0 cap : ℕ) : ℕ := betanW q s h j0 cap - betaW q s h j0 cap
def cW (q s h cmin j0 cap : ℕ) : ℕ :=
  c0W q s h j0 cap - (c0W q s h j0 cap &&& (lowMask C <<< (C * ((1 <<< h) - 1)))) +
    (cmin <<< (C * ((1 <<< h) - 1)))
def ddW (q s h cmin j0 cap : ℕ) : ℕ :=
  cW q s h cmin j0 cap + ones C (1 <<< h) * 64 - ones C (1 <<< h) * cmin
def okDW (q s h cmin j0 cap : ℕ) : Bool :=
  (ddW q s h cmin j0 cap &&& (ones C (1 <<< h) * 192)) == ones C (1 <<< h) * 64
def dW (q s h cmin j0 cap : ℕ) : ℕ := ddW q s h cmin j0 cap - ones C (1 <<< h) * 64
def okCW (q s h hu cmin j0 cap : ℕ) : Bool :=
  (cW q s h cmin j0 cap + ones C (1 <<< h) * ((1 <<< 32) - (1 <<< hu) - 1)) &&& (ones C (1 <<< h) <<< 32) == 0
def cwdW (q s h cmin j0 cap : ℕ) : ℕ :=
  Swar.reach 64 (ones C (1 <<< h) * (fieldStarts (phasePrimes q).length + (1 <<< 704)))
      (tauAddr (1 <<< h) (2 * q) (betaW q s h j0 cap) (phasePrimes q) 0 + (dW q s h cmin j0 cap <<< 704)) 6
      (ones C (1 <<< h) * (fieldStarts (phasePrimes q).length + (1 <<< 704))) +
    Swar.reach 128 (ones C (1 <<< h) <<< 768) (lamW q s h j0 cap <<< 768) 7 (ones C (1 <<< h) <<< 768) -
    ones C (1 <<< h) * ((1 <<< 704) + (1 <<< 768))
theorem cs_eq (q s h hu cmin j0 cap : ℕ) : compactStage q s h hu cmin j0 cap =
    ((HEdge.edgesX s h j0).1 && okDW q s h cmin j0 cap && okCW q s h hu cmin j0 cap,
      Swar.perm (h + 10) (tswaps h) (cwdW q s h cmin j0 cap)) := rfl
noncomputable def Ef (R j0 cap i : ℕ) : ℕ := min (Edge.ideal R (j0 + i)) cap
noncomputable def bf (R q j0 cap i : ℕ) : ℕ := Ef R j0 cap i / (2 * q)
noncomputable def cf (R q h cmin j0 cap i : ℕ) : ℕ := if i < 2^h - 1 then bf R q j0 cap (i + 1) - bf R q j0 cap i else cmin
noncomputable def laf (R q j0 cap i : ℕ) : ℕ := Nat.mod (Ef R j0 cap i) (2 * q) / 2
noncomputable def clW (R q h cmin j0 cap i : ℕ) : ℕ :=
  HistField.cwdL (fun k => HistField.tauV (2 * q) (bf R q j0 cap i) ((phasePrimes q).getD k 0))
    (phasePrimes q).length (cf R q h cmin j0 cap i - cmin) (laf R q j0 cap i)
theorem Ef_le (R j0 cap i : ℕ) : Ef R j0 cap i ≤ cap := min_le_right _ _
theorem Ef_mono (R j0 cap i : ℕ) : Ef R j0 cap i ≤ Ef R j0 cap (i + 1) := by
  unfold Ef
  have := Edge.ideal_mono R (show j0 + i ≤ j0 + (i + 1) by omega)
  omega
theorem bf_le (R q j0 cap i : ℕ) : bf R q j0 cap i ≤ cap / (2 * q) := Nat.div_le_div_right (Ef_le R j0 cap i)
theorem bf_mono (R q j0 cap i : ℕ) : bf R q j0 cap i ≤ bf R q j0 cap (i + 1) :=
  Nat.div_le_div_right (Ef_mono R j0 cap i)
section Words
variable {R s h j0 cap : ℕ} (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
  (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (he : (HEdge.edgesX s h j0).1 = true)
  (hcap : cap < 2^32)
include hs hj hb he
theorem eW_eq : eW s h j0 = packed C (2^h + 1) (fun i => Edge.ideal R (j0 + i)) :=
  HEdge.edgesX_eq hs hj hb he
theorem fitE : Fits C (2^h + 1) (fun i => Edge.ideal R (j0 + i)) := fun i hi =>
  lt_C (edgesX_fit hs hj hb he i hi)
include hcap
theorem EW_eq : EW s h j0 cap = packed C (2^h) (Ef R j0 cap) := by
  have hg := edgesX_fit hs hj hb he
  have hf : ∀ i < 2^h, (fun i => Edge.ideal R (j0 + i)) i < 2^59 := fun i hi =>
    lt_of_lt_of_le (hg i (by omega)) (by norm_num)
  have h59 : cap < 2^59 := by omega
  rw [EW, eW_eq hs hj hb he, Nat.one_shiftLeft h, HistLane.low_lanes _ (fitE hs hj hb he)]
  exact Swar.laneMin_eq C62 h59 _ hf
theorem EnW_eq : EnW s h j0 cap = packed C (2^h) (fun i => Ef R j0 cap (i + 1)) := by
  have hg := edgesX_fit hs hj hb he
  have hf : ∀ i < 2^h, (fun i => Edge.ideal R (j0 + (i + 1))) i < 2^59 := fun i hi =>
    lt_of_lt_of_le (hg (i + 1) (by omega)) (by norm_num)
  have h59 : cap < 2^59 := by omega
  rw [EnW, eW_eq hs hj hb he, Nat.one_shiftLeft h, HistLane.high_lanes _ (fitE hs hj hb he)]
  exact Swar.laneMin_eq C62 h59 _ hf
variable {q : ℕ} (hq0 : 0 < q) (hq64 : q ≤ 128)
include hq0 hq64
theorem hA0 : 0 < 2 * q := by omega
theorem hA32 : 2 * q < 2^32 := by
  have h32 : (2:ℕ)^32 = 4294967296 := by norm_num
  omega
theorem betaW_eq : betaW q s h j0 cap = packed C (2^h) (bf R q j0 cap) := by
  have hf : ∀ i < 2^h, Ef R j0 cap i < 2^32 := fun i _ => lt_of_le_of_lt (Ef_le R j0 cap i) hcap
  rw [betaW, EW_eq hs hj hb he hcap, Nat.one_shiftLeft h]
  exact Swar.barrett_eq C104 (hA0 hs hj hb he hcap hq0 hq64) (hA32 hs hj hb he hcap hq0 hq64) _ hf
theorem betanW_eq : betanW q s h j0 cap = packed C (2^h) (fun i => bf R q j0 cap (i + 1)) := by
  have hf : ∀ i < 2^h, Ef R j0 cap (i + 1) < 2^32 := fun i _ => lt_of_le_of_lt (Ef_le R j0 cap (i + 1)) hcap
  rw [betanW, EnW_eq hs hj hb he hcap, Nat.one_shiftLeft h]
  exact Swar.barrett_eq C104 (hA0 hs hj hb he hcap hq0 hq64) (hA32 hs hj hb he hcap hq0 hq64) _ hf
theorem loW_eq : loW q s h j0 cap = packed C (2^h) (fun i => Nat.mod (Ef R j0 cap i) (2 * q)) := by
  rw [loW, EW_eq hs hj hb he hcap, betaW_eq hs hj hb he hcap hq0 hq64]
  exact HistLane.lane_mod (2 * q) (Ef R j0 cap)
theorem lamW_eq : lamW q s h j0 cap = packed C (2^h) (laf R q j0 cap) := by
  have hA := hA0 hs hj hb he hcap hq0 hq64
  have h128 : (256:ℕ) < 2^C := lt_C (by norm_num)
  have fit : Fits C (2^h) (fun i => Nat.mod (Ef R j0 cap i) (2 * q)) := fun i _ => by
    have := nmod_lt (Ef R j0 cap i) hA
    show Nat.mod (Ef R j0 cap i) (2 * q) < 2^C
    omega
  have small : ∀ i < 2^h, (fun i => Nat.mod (Ef R j0 cap i) (2 * q)) i < 512 := fun i _ => by
    have := nmod_lt (Ef R j0 cap i) hA
    show Nat.mod (Ef R j0 cap i) (2 * q) < 512
    omega
  rw [lamW, loW_eq hs hj hb he hcap hq0 hq64, Nat.one_shiftLeft h]
  exact HistLane.lane_half C9 _ fit small
theorem c0W_eq : c0W q s h j0 cap = packed C (2^h) (fun i => bf R q j0 cap (i + 1) - bf R q j0 cap i) := by
  rw [c0W, betanW_eq hs hj hb he hcap hq0 hq64, betaW_eq hs hj hb he hcap hq0 hq64]
  exact pack_sub _ _ _ _ (fun i _ => bf_mono R q j0 cap i)
theorem bf_lt (i : ℕ) : bf R q j0 cap i < 2^C :=
  lt_C (lt_of_le_of_lt (le_trans (Nat.div_le_self (Ef R j0 cap i) (2 * q)) (Ef_le R j0 cap i)) (by omega))
theorem cW_eq {cmin : ℕ} : cW q s h cmin j0 cap = packed C (2^h) (cf R q h cmin j0 cap) := by
  have fit : Fits C (2^h) (fun i => bf R q j0 cap (i + 1) - bf R q j0 cap i) := fun i _ =>
    lt_of_le_of_lt (Nat.sub_le _ _) (bf_lt hs hj hb he hcap hq0 hq64 (i + 1))
  rw [cW, c0W_eq hs hj hb he hcap hq0 hq64, Nat.one_shiftLeft h]
  exact HistLane.set_last (Nat.two_pow_pos h) _ fit cmin
theorem cf_lt32 {cmin : ℕ} (hc64 : cmin ≤ 64) (i : ℕ) : cf R q h cmin j0 cap i < 2^32 := by
  have h1 := le_trans (Nat.div_le_self (Ef R j0 cap (i + 1)) (2 * q)) (Ef_le R j0 cap (i + 1))
  unfold cf
  split_ifs
  · have : bf R q j0 cap (i + 1) ≤ cap := h1
    omega
  · omega
theorem ddW_eq {cmin : ℕ} (hc64 : cmin ≤ 64) :
    ddW q s h cmin j0 cap = packed C (2^h) (fun i => cf R q h cmin j0 cap i + 64 - cmin) := by
  rw [ddW, cW_eq hs hj hb he hcap hq0 hq64, Nat.one_shiftLeft h]
  exact HistLane.lane_dd C0 _ hc64
theorem dW_eq {cmin : ℕ} (hc64 : cmin ≤ 64) (hcm : ∀ i < 2^h, cmin ≤ cf R q h cmin j0 cap i) :
    dW q s h cmin j0 cap = packed C (2^h) (fun i => cf R q h cmin j0 cap i - cmin) := by
  rw [dW, ddW_eq hs hj hb he hcap hq0 hq64 hc64, Nat.one_shiftLeft h]
  exact HistLane.lane_d C0 _ hcm
theorem okC_facts {hu cmin : ℕ} (hc64 : cmin ≤ 64) (hu32 : hu ≤ 32) (hC : okCW q s h hu cmin j0 cap = true) :
    ∀ i < 2^h, cf R q h cmin j0 cap i ≤ 2^hu := by
  rw [okCW, cW_eq hs hj hb he hcap hq0 hq64, Nat.one_shiftLeft h] at hC
  exact (HistLane.okC_iff C34 hu32 _ (fun i _ => cf_lt32 hs hj hb he hcap hq0 hq64 hc64 i)).mp hC
end Words
theorem okD_iff' {w n cmin : ℕ} (hw : 8 ≤ w) (c : ℕ → ℕ) (hc : cmin ≤ 64)
    (hcu : ∀ i < n, c i + 64 - cmin < 256) :
    (packed w n (fun i => c i + 64 - cmin) &&& (ones w n * 192) == ones w n * 64) = true ↔
      ∀ i < n, cmin ≤ c i ∧ c i < cmin + 64 := by
  have wp : 0 < w := by omega
  have h256 : 256 ≤ 2^w := by
    have := HistLane.pow_ge (k := 8) hw
    norm_num at this
    exact this
  have f1 : Fits w n (fun i => c i + 64 - cmin) := fun i hi => by
    have := hcu i hi
    show c i + 64 - cmin < 2^w
    omega
  have f2 : Fits w n (fun _ => 192) := fun i _ => by show 192 < 2^w; omega
  have f3 : Fits w n (fun i => (c i + 64 - cmin) &&& 192) := fun i hi =>
    lt_of_le_of_lt Nat.and_le_right (f2 i hi)
  have f4 : Fits w n (fun _ => 64) := fun i _ => by show 64 < 2^w; omega
  rw [constant_eq _ _ _ wp, constant_eq _ _ _ wp, beq_iff_eq]
  rw [show packed w n (fun i => c i + 64 - cmin) &&& packed w n (fun _ => 192) =
      packed w n (fun i => (c i + 64 - cmin) &&& 192) from word_and wp _ _ f1 f2]
  rw [HistLane.packed_inj f3 f4]
  constructor
  · intro h i hi
    have := (HistLane.byte_192 (c i + 64 - cmin) (hcu i hi)).mp (h i hi)
    omega
  · intro h i hi
    have := h i hi
    exact (HistLane.byte_192 (c i + 64 - cmin) (hcu i hi)).mpr (by omega)
theorem okD_facts {R s h j0 cap q cmin : ℕ} (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (he : (HEdge.edgesX s h j0).1 = true)
    (hcap : cap < 2^32) (hq0 : 0 < q) (hq64 : q ≤ 128) (hc64 : cmin ≤ 64)
    (hsmall : ∀ i < 2^h, cf R q h cmin j0 cap i + 64 - cmin < 256) (hD : okDW q s h cmin j0 cap = true) :
    ∀ i < 2^h, cmin ≤ cf R q h cmin j0 cap i ∧ cf R q h cmin j0 cap i < cmin + 64 := by
  rw [okDW, ddW_eq hs hj hb he hcap hq0 hq64 hc64, Nat.one_shiftLeft h] at hD
  exact (okD_iff' C8 _ hc64 hsmall).mp hD
theorem pre_facts {q rb hu cmin cap : ℕ} (h : pre q rb hu cmin cap = true) :
    hu ≤ 7 ∧ cmin ≤ 64 ∧ 2^hu + 64 ≤ cmin + 255 ∧ cap / (2 * q) * 41 + 41 ≤ 2^32 - 1 := by
  simp only [pre, Bool.and_eq_true, Nat.ble_eq, Nat.one_shiftLeft] at h
  refine ⟨by omega, by omega, by omega, by omega⟩
theorem wheel_small : ∀ p ∈ wheel, 0 < p ∧ p ≤ 41 := by decide
theorem phase_small {q p : ℕ} (hp : p ∈ phasePrimes q) : 0 < p ∧ p ≤ 41 :=
  wheel_small p (List.mem_filter.mp hp).1
theorem tau_lt (q b : ℕ) {k : ℕ} (hk : k < (phasePrimes q).length) :
    HistField.tauV (2 * q) b ((phasePrimes q).getD k 0) < 64 := by
  obtain ⟨hp0, hp41⟩ := phase_small (HistField.getD_mem (phasePrimes q) k hk)
  exact lt_of_lt_of_le (nmod_lt _ hp0) (by omega)
theorem cwdW_eq {R s h j0 cap q cmin : ℕ} (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (he : (HEdge.edgesX s h j0).1 = true)
    (hcap : cap < 2^32) (hq0 : 0 < q) (hq64 : q ≤ 128) (hc64 : cmin ≤ 64)
    (hqL : (phasePrimes q).length ≤ 11) (hcapq : cap / (2 * q) * 41 + 41 ≤ 2^32 - 1)
    (hD : ∀ i < 2^h, cmin ≤ cf R q h cmin j0 cap i ∧ cf R q h cmin j0 cap i < cmin + 64) :
    cwdW q s h cmin j0 cap = packed C (2^h) (clW R q h cmin j0 cap) := by
  have hcm : ∀ i < 2^h, cmin ≤ cf R q h cmin j0 cap i := fun i hi => (hD i hi).1
  have hpp : ∀ p ∈ phasePrimes q, 0 < p ∧ p ≤ 64 := fun p hp => by
    have := phase_small hp
    omega
  have hbk : ∀ i < 2^h, ∀ p ∈ phasePrimes q,
      bf R q j0 cap i * Swar.kap p (2 * q) + Swar.dlt p < 2^32 := by
    intro i _ p hp
    obtain ⟨hp0, hp41⟩ := phase_small hp
    have hk : Swar.kap p (2 * q) < p := nmod_lt _ hp0
    have hd : Swar.dlt p < p := nmod_lt _ hp0
    have hbi := bf_le R q j0 cap i
    have hm : bf R q j0 cap i * Swar.kap p (2 * q) ≤ cap / (2 * q) * 40 := Nat.mul_le_mul hbi (by omega)
    omega
  have hdl : ∀ i < 2^h, (fun i => cf R q h cmin j0 cap i - cmin) i < 64 := fun i hi => by
    have := hD i hi
    show cf R q h cmin j0 cap i - cmin < 64
    omega
  have hla : ∀ i < 2^h, laf R q j0 cap i < 128 := fun i _ => by
    have := nmod_lt (Ef R j0 cap i) (show 0 < 2 * q by omega)
    show Nat.mod (Ef R j0 cap i) (2 * q) / 2 < 128
    omega
  rw [cwdW, betaW_eq hs hj hb he hcap hq0 hq64, dW_eq hs hj hb he hcap hq0 hq64 hc64 hcm,
    lamW_eq hs hj hb he hcap hq0 hq64, Nat.one_shiftLeft h]
  exact HistField.compact_cwd (phasePrimes q) hqL hpp (bf R q j0 cap) (fun i => cf R q h cmin j0 cap i - cmin)
    (laf R q j0 cap) hbk hdl hla
theorem pow_split {h : ℕ} (h3 : 3 ≤ h) : (2:ℕ)^h = 8 * 2^(h-3) := by
  rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add]
  congr 1
  omega
theorem sig_eq {h x : ℕ} (h3 : 3 ≤ h) : HistData.sig (2^h) x = x / 8 + 2^(h-3) * Nat.mod x 8 := by
  unfold HistData.sig
  rw [pow_split h3, Nat.mul_div_cancel_left _ (by norm_num : 0 < 8)]
theorem sig_lt {h x : ℕ} (h3 : 3 ≤ h) (hx : x < 2^h) : HistData.sig (2^h) x < 2^h := by
  rw [sig_eq h3]
  have e8 := pow_split h3
  have hv : x / 8 < 2^(h-3) := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)
  have hs : Nat.mod x 8 ≤ 7 := Nat.le_of_lt_succ (nmod_lt x (by norm_num))
  have hm : 2^(h-3) * Nat.mod x 8 ≤ 2^(h-3) * 7 := Nat.mul_le_mul_left _ hs
  omega
theorem tr_sig {h : ℕ} (h3 : 3 ≤ h) (h17 : h ≤ 17) (cl : ℕ → ℕ) (fit : Fits C (2^h) cl) {r x : ℕ}
    (hr : r < 1024) (hx : x < 2^h) :
    (Swar.perm (h + 10) (tswaps h) (packed C (2^h) cl)).testBit (r * 2^h + x) =
      (cl (HistData.sig (2^h) x)).testBit r := by
  have e8 := pow_split h3
  have hv : x / 8 < 2^(h-3) := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)
  have hs : Nat.mod x 8 < 8 := nmod_lt x (by norm_num)
  have ex : Nat.mod x 8 + 8 * (x / 8) = x := nmod_add_div x 8
  have h1 := HistPerm.tr_bit_rows h3 h17 cl fit hr hv hs
  rw [ex] at h1
  rw [h1, sig_eq h3]
theorem compact_sem' {R s h hu cmin j0 cap q rb : ℕ} (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq3 : 3 ≤ q) (hqL : (phasePrimes q).length ≤ 11) (hq64 : q ≤ 128) (hcap : cap < 2^32)
    (hpre : pre q rb hu cmin cap = true) (hok : (compactStage q s h hu cmin j0 cap).1 = true) :
    (∀ k < (phasePrimes q).length, ∀ t < 64, ∀ x < 2^h,
      (compactStage q s h hu cmin j0 cap).2.testBit ((64 * k + t) * 2^h + x) =
        decide (HistField.tauV (2 * q) (bf R q j0 cap (HistData.sig (2^h) x)) ((phasePrimes q).getD k 0) = t)) ∧
    (∀ r < 64, ∀ x < 2^h, (compactStage q s h hu cmin j0 cap).2.testBit ((704 + r) * 2^h + x) =
        decide (r < cf R q h cmin j0 cap (HistData.sig (2^h) x) - cmin)) ∧
    (∀ r < q, ∀ x < 2^h, (compactStage q s h hu cmin j0 cap).2.testBit ((768 + r) * 2^h + x) =
        decide (r < laf R q j0 cap (HistData.sig (2^h) x))) ∧
    (∀ i < 2^h, cmin ≤ cf R q h cmin j0 cap i ∧ cf R q h cmin j0 cap i < cmin + 64 ∧
        cf R q h cmin j0 cap i ≤ 2^hu) := by
  obtain ⟨hu7, hc64, _, hcapq⟩ := pre_facts hpre
  have hq0 : 0 < q := by omega
  have hok' : ((HEdge.edgesX s h j0).1 && okDW q s h cmin j0 cap && okCW q s h hu cmin j0 cap) = true := by
    rw [cs_eq] at hok
    exact hok
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨⟨he, hD⟩, hC⟩ := hok'
  have hcle := okC_facts hs hj hb he hcap hq0 hq64 hc64 (by omega) hC
  have h7 : (2:ℕ)^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
  have h128 : (2:ℕ)^7 = 128 := by norm_num
  have hsmall : ∀ i < 2^h, cf R q h cmin j0 cap i + 64 - cmin < 256 := fun i hi => by
    have := hcle i hi
    omega
  have hDf := okD_facts hs hj hb he hcap hq0 hq64 hc64 hsmall hD
  have hcw := cwdW_eq hs hj hb he hcap hq0 hq64 hc64 hqL hcapq hDf
  have hdle : ∀ i < 2^h, cf R q h cmin j0 cap i - cmin ≤ 64 := fun i hi => by
    have := hDf i hi
    omega
  have hlam : ∀ i, laf R q j0 cap i ≤ 128 := fun i => by
    have := nmod_lt (Ef R j0 cap i) (show 0 < 2 * q by omega)
    show Nat.mod (Ef R j0 cap i) (2 * q) / 2 ≤ 128
    omega
  have hT : ∀ i, ∀ k < (phasePrimes q).length,
      HistField.tauV (2 * q) (bf R q j0 cap i) ((phasePrimes q).getD k 0) < 64 := fun i k hk =>
    tau_lt q (bf R q j0 cap i) hk
  have hfit : Fits C (2^h) (clW R q h cmin j0 cap) := fun i hi =>
    HistField.cwdL_lt _ _ _ _ hqL (hT i) (hdle i hi) (hlam i)
  have htr : (compactStage q s h hu cmin j0 cap).2 =
      Swar.perm (h + 10) (tswaps h) (packed C (2^h) (clW R q h cmin j0 cap)) := by
    rw [cs_eq, hcw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk t ht x hx
    have hr : 64 * k + t < 1024 := by omega
    rw [htr]
    exact (tr_sig h3 h17 _ hfit hr hx).trans
      (HistField.cwdL_tau _ _ hqL (hT _) (hdle _ (sig_lt h3 hx)) hk ht)
  · intro r hr64 x hx
    have hr : 704 + r < 1024 := by omega
    rw [htr]
    exact (tr_sig h3 h17 _ hfit hr hx).trans
      (HistField.cwdL_d _ _ hqL (hT _) (hdle _ (sig_lt h3 hx)) hr64)
  · intro r hrq x hx
    have hr : 768 + r < 1024 := by omega
    rw [htr]
    exact (tr_sig h3 h17 _ hfit hr hx).trans
      (HistField.cwdL_lam _ _ hqL (hT _) (hdle _ (sig_lt h3 hx)) r)
  · intro i hi
    exact ⟨(hDf i hi).1, (hDf i hi).2, hcle i hi⟩
theorem compact_sem {R s h hu cmin j0 cap q rb : ℕ} (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (phasePrimes q).length ≤ 11) (hq64 : q ≤ 128)
    (hcap : cap < 2^32) (hpre : pre q rb hu cmin cap = true)
    (hok : (compactStage q s h hu cmin j0 cap).1 = true) :
    let n := 2^h
    let E := fun i => min (Edge.ideal R (j0 + i)) cap
    let β := fun i => E i / (2 * q)
    let c := fun i => if i < n - 1 then β (i + 1) - β i else cmin
    let lam := fun i => Nat.mod (E i) (2 * q) / 2
    let tr := (compactStage q s h hu cmin j0 cap).2
    (∀ k < (phasePrimes q).length, ∀ t < 64, ∀ x < n, tr.testBit ((64 * k + t) * n + x) =
        decide (HistField.tauV (2 * q) (β (HistData.sig n x)) ((phasePrimes q).getD k 0) = t)) ∧
    (∀ r < 64, ∀ x < n, tr.testBit ((704 + r) * n + x) = decide (r < c (HistData.sig n x) - cmin)) ∧
    (∀ r < q, ∀ x < n, tr.testBit ((768 + r) * n + x) = decide (r < lam (HistData.sig n x))) ∧
    (∀ i < n, cmin ≤ c i ∧ c i < cmin + 64 ∧ c i ≤ 2^hu) :=
  compact_sem' hs hj hb h3 h17 hq3 hqL hq64 hcap hpre hok
end CutSound.HistCompact
end
section
namespace CutSound.HistFold
open CutSound.Word CutSound.SwarWord CutSound.HistData
def colCnt (x Q hu o : ℕ) : ℕ := ∑ k ∈ Finset.range (2^hu), (x.testBit (Q * k + o)).toNat
theorem toNat_bit (b : Bool) (j : ℕ) : (b.toNat).testBit j = (decide (j = 0) && b) := by
  cases b
  · show (0:ℕ).testBit j = _
    rw [Nat.zero_testBit]
    simp
  · show (1:ℕ).testBit j = _
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rfl
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (1:ℕ) < 2^1 by norm_num)
        (Nat.pow_le_pow_right (by decide) h)), decide_eq_false (show ¬ j = 0 by omega)]
      rfl
theorem sum_toNat_le (b : ℕ → Bool) : ∀ K, (∑ k ∈ Finset.range K, (b k).toNat) ≤ K
  | 0 => by simp
  | K+1 => by
    rw [Finset.sum_range_succ]
    have := sum_toNat_le b K
    have := Bool.toNat_le (b K)
    omega
theorem sum_toNat_zero (b : ℕ → Bool) : ∀ K, (∑ k ∈ Finset.range K, (b k).toNat) = 0 → ∀ k < K, b k = false
  | 0 => fun _ k hk => absurd hk (Nat.not_lt_zero k)
  | K+1 => fun h k hk => by
    rw [Finset.sum_range_succ] at h
    have h1 : (∑ k ∈ Finset.range K, (b k).toNat) = 0 := by omega
    have h2 : (b K).toNat = 0 := by omega
    by_cases hkK : k < K
    · exact sum_toNat_zero b K h1 k hkK
    · have e : k = K := by omega
      subst e
      cases hb : b k
      · rfl
      · rw [hb] at h2; exact absurd h2 (by decide)
theorem pack_sum (w n : ℕ) (g : ℕ → ℕ → ℕ) : ∀ K,
    (∑ k ∈ Finset.range K, packed w n (g k)) = packed w n (fun i => ∑ k ∈ Finset.range K, g k i)
  | 0 => by simp [packed, word]
  | K+1 => by
    rw [Finset.sum_range_succ, pack_sum w n g K, pack_add]
    apply pack_congr
    intro i _
    simp only [Finset.sum_range_succ]
theorem pack_le (w n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i ≤ g i) : packed w n f ≤ packed w n g := by
  simp only [packed, word]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_right _ (h i (Finset.mem_range.mp hi))
theorem ones255 : ∀ M, 255 * packed 8 M (fun _ => 1) = 2^(8 * M) - 1
  | 0 => by simp [packed, word]
  | M+1 => by
    have ih := ones255 M
    have e : packed 8 (M+1) (fun _ => 1) = packed 8 M (fun _ => 1) + 2^(8 * M) := by
      show word (2^8) (M+1) (fun _ => 1) = word (2^8) M (fun _ => 1) + 2^(8 * M)
      unfold word
      rw [Finset.sum_range_succ, Nat.one_mul, pow_mul]
    have e2 : (2:ℕ)^(8 * (M+1)) = 2^(8 * M) * 256 := by rw [Nat.mul_succ, pow_add]; norm_num
    have hp := Nat.two_pow_pos (8 * M)
    rw [e, e2]
    omega
theorem ones_pos (M : ℕ) (hM : 0 < M) : 1 ≤ packed 8 M (fun _ => 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have e : packed 8 (m+1) (fun _ => 1) = packed 8 m (fun _ => 1) + 2^(8 * m) := by
    show word (2^8) (m+1) (fun _ => 1) = word (2^8) m (fun _ => 1) + 2^(8 * m)
    unfold word
    rw [Finset.sum_range_succ, Nat.one_mul, pow_mul]
  rw [e]
  have := Nat.two_pow_pos (8 * m)
  omega
theorem small_lt (M : ℕ) (hM : 0 < M) (F : ℕ → ℕ) (hF : ∀ f < M, F f ≤ 128) :
    packed 8 M F < 2^(8 * M) - 1 := by
  have h1 : packed 8 M F ≤ packed 8 M (fun _ => 128) := pack_le 8 M hF
  have h2 : packed 8 M (fun _ => 128) = 128 * packed 8 M (fun _ => 1) := by
    rw [scale_pack, Nat.mul_one]
  have h3 := ones255 M
  have h4 := ones_pos M hM
  omega
theorem rotr_lt {Q t F : ℕ} (ht : t ≤ Q) (hF : F < 2^Q) : Fold.rotr Q t F < 2^Q := by
  rw [Fold.rotr_eq Q t F ht hF]
  have hQ : (2:ℕ)^Q = 2^t * 2^(Q - t) := by rw [← pow_add, Nat.add_sub_cancel' ht]
  have h1 : F / 2^t < 2^(Q - t) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr (by rw [Nat.mul_comm, ← hQ]; exact hF)
  have h2 : Nat.mod F (2^t) + 1 ≤ 2^t := nmod_lt F (Nat.two_pow_pos t)
  have h3 : (Nat.mod F (2^t) + 1) * 2^(Q - t) ≤ 2^t * 2^(Q - t) := Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul] at h3
  rw [hQ]
  omega
theorem fold_sel {M hu t x : ℕ} (hM : 0 < M) (hu7 : hu ≤ 7) (ht : t < 8)
    (hx : x < 2^(8 * M * 2^hu)) (hsel : ∀ i, x.testBit i = true → Nat.mod i 8 = t) :
    Fold.rotr (8 * M) t (Fold.foldTo (8 * M) hu x) = packed 8 M (fun f => colCnt x (8 * M) hu (8 * f + t)) := by
  have hQ : 0 < 8 * M := by omega
  have hbits : x = packed (8 * M) (2^hu) (fun k => bw (8 * M) (fun i => x.testBit (8 * M * k + i))) := by
    have e1 := packed_blocks 1 (8 * M) hQ (fun k i => (x.testBit (8 * M * k + i)).toNat) (2^hu)
    rw [Nat.one_mul] at e1
    have e2 : packed 1 (2^hu * (8 * M)) (fun u => (x.testBit (8 * M * (u / (8 * M)) + Nat.mod u (8 * M))).toNat) =
        bw (2^hu * (8 * M)) (fun i => x.testBit i) := by
      apply pack_congr
      intro u _
      exact congrArg (fun v => (x.testBit v).toNat) (Nat.div_add_mod u (8 * M))
    have e3 : x = bw (2^hu * (8 * M)) (fun i => x.testBit i) :=
      eq_bw _ (by rw [Nat.mul_comm (2^hu)]; exact hx) (fun i _ => rfl)
    calc x = bw (2^hu * (8 * M)) (fun i => x.testBit i) := e3
      _ = packed 1 (2^hu * (8 * M))
            (fun u => (x.testBit (8 * M * (u / (8 * M)) + Nat.mod u (8 * M))).toNat) := e2.symm
      _ = packed (8 * M) (2^hu) (fun k => packed 1 (8 * M) (fun i => (x.testBit (8 * M * k + i)).toNat)) :=
            e1.symm
      _ = packed (8 * M) (2^hu) (fun k => bw (8 * M) (fun i => x.testBit (8 * M * k + i))) := rfl
  have htot : total (fun k => bw (8 * M) (fun i => x.testBit (8 * M * k + i))) (2^hu) =
      packed 8 M (fun f => colCnt x (8 * M) hu (8 * f + t)) * 2^t := by
    have s1 : total (fun k => bw (8 * M) (fun i => x.testBit (8 * M * k + i))) (2^hu) =
        packed 1 (8 * M) (fun i => colCnt x (8 * M) hu i) := by
      unfold total
      simp only [bw]
      rw [pack_sum 1 (8 * M) (fun k i => (x.testBit (8 * M * k + i)).toNat) (2^hu)]
      rfl
    have s2 : packed 1 (8 * M) (fun i => colCnt x (8 * M) hu i) =
        packed (1 * 8) M (fun f => packed 1 8 (fun s => if s = t then colCnt x (8 * M) hu (8 * f + t) else 0)) := by
      rw [packed_blocks 1 8 (by norm_num) (fun f s => if s = t then colCnt x (8 * M) hu (8 * f + t) else 0) M,
        Nat.mul_comm M 8]
      apply pack_congr
      intro i _
      show colCnt x (8 * M) hu i = if Nat.mod i 8 = t then colCnt x (8 * M) hu (8 * (i / 8) + t) else 0
      have ei : 8 * (i / 8) + Nat.mod i 8 = i := Nat.div_add_mod i 8
      by_cases hs : Nat.mod i 8 = t
      · rw [if_pos hs, ← hs, ei]
      · rw [if_neg hs]
        unfold colCnt
        apply Finset.sum_eq_zero
        intro k _
        have hb : x.testBit (8 * M * k + i) = false := by
          by_contra hc
          have h1 := hsel _ (Bool.eq_true_of_not_eq_false hc)
          have h2 : Nat.mod (8 * M * k + i) 8 = Nat.mod i 8 := by
            rw [show 8 * M * k + i = i + 8 * (M * k) by ring, nmod_add_mul]
          rw [h2] at h1
          exact hs h1
        simp [hb]
    have s3 : ∀ f, packed 1 8 (fun s => if s = t then colCnt x (8 * M) hu (8 * f + t) else 0) =
        colCnt x (8 * M) hu (8 * f + t) * 2^t := fun f => by
      rw [← HistField.single_lane 1 8 t _ ht, Nat.one_mul]
    rw [s1, s2]
    simp only [s3]
    rw [Nat.one_mul, ← pack_scale]
  have hcnt : ∀ f < M, colCnt x (8 * M) hu (8 * f + t) ≤ 128 := fun f _ => by
    have h1 : colCnt x (8 * M) hu (8 * f + t) ≤ 2^hu :=
      sum_toNat_le (fun k => x.testBit (8 * M * k + (8 * f + t))) (2^hu)
    have h2 : 2^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
    have : (2:ℕ)^7 = 128 := by norm_num
    omega
  set Z := packed 8 M (fun f => colCnt x (8 * M) hu (8 * f + t)) with hZ
  have hZlt : Z < 2^(8 * M) - 1 := small_lt M hM _ hcnt
  by_cases hZ0 : Z = 0
  · have hall : ∀ f < M, colCnt x (8 * M) hu (8 * f + t) = 0 := by
      have hfit : Fits 8 M (fun f => colCnt x (8 * M) hu (8 * f + t)) := fun f hf =>
        lt_of_le_of_lt (hcnt f hf) (by norm_num)
      exact (HistLane.packed_zero_iff hfit).mp hZ0
    have hx0 : x = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_contra hc
      have hb := Bool.eq_true_of_not_eq_false hc
      have hi : i < 8 * M * 2^hu := by
        by_contra hge
        rw [bit_of_lt hx (Nat.le_of_not_lt hge)] at hb
        exact absurd hb (by decide)
      have hm := hsel i hb
      have ek : 8 * M * (i / (8 * M)) + Nat.mod i (8 * M) = i := Nat.div_add_mod i (8 * M)
      have hk : i / (8 * M) < 2^hu := (Nat.div_lt_iff_lt_mul hQ).mpr (by rw [Nat.mul_comm]; exact hi)
      have ho := nmod_lt i hQ
      have eo : 8 * (Nat.mod i (8 * M) / 8) + Nat.mod (Nat.mod i (8 * M)) 8 = Nat.mod i (8 * M) :=
        Nat.div_add_mod _ 8
      have h8 : Nat.mod (Nat.mod i (8 * M)) 8 = t := by
        rw [← hm]
        conv_rhs => rw [← ek]
        rw [show 8 * M * (i / (8 * M)) + Nat.mod i (8 * M) = Nat.mod i (8 * M) + 8 * (M * (i / (8 * M))) by ring,
          nmod_add_mul]
      have hf : Nat.mod i (8 * M) / 8 < M := by omega
      have hz : x.testBit (8 * M * (i / (8 * M)) + (8 * (Nat.mod i (8 * M) / 8) + t)) = false :=
        sum_toNat_zero (fun k => x.testBit (8 * M * k + (8 * (Nat.mod i (8 * M) / 8) + t))) (2^hu)
          (hall _ hf) _ hk
      rw [h8] at eo
      rw [eo, ek] at hz
      rw [hz] at hb
      exact absurd hb (by decide)
    rw [hx0, Fold.foldTo_zero, hZ0]
    simp [Fold.rotr]
  · have hxm : x ≡ Z * 2^t [MOD 2^(8 * M) - 1] := by
      have := Fold.blocks_modEq (8 * M) hu (fun k => bw (8 * M) (fun i => x.testBit (8 * M * k + i)))
      rw [← hbits, htot] at this
      exact this
    have hF := Fold.foldTo_lt (8 * M) hu x (by
      have h256 : 2^8 ≤ 2^(8 * M) := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2:ℕ)^8 = 256 := by norm_num
      omega) hx
    have hFm := Fold.foldTo_modEq (8 * M) hu x
    have hR := Fold.rotr_modEq (8 * M) t _ (by omega) hF
    have hRZ : Fold.rotr (8 * M) t (Fold.foldTo (8 * M) hu x) ≡ Z [MOD 2^(8 * M) - 1] := by
      have e1 : Z * 2^t * 2^(8 * M - t) = Z * 2^(8 * M) := by
        rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' (show t ≤ 8 * M by omega)]
      have h1 := (hFm.trans hxm).mul_right (2^(8 * M - t))
      rw [e1] at h1
      have h2 : Z * 2^(8 * M) ≡ Z * 1 [MOD 2^(8 * M) - 1] := (Fold.two_pow_modEq_one (8 * M)).mul_left Z
      rw [Nat.mul_one] at h2
      exact hR.trans (h1.trans h2)
    have hRlt := rotr_lt (show t ≤ 8 * M by omega) hF
    by_cases hR1 : Fold.rotr (8 * M) t (Fold.foldTo (8 * M) hu x) < 2^(8 * M) - 1
    · exact Nat.ModEq.eq_of_lt_of_lt hRZ hR1 hZlt
    · exfalso
      have hReq : Fold.rotr (8 * M) t (Fold.foldTo (8 * M) hu x) = 2^(8 * M) - 1 := by omega
      rw [hReq] at hRZ
      have h0 : 2^(8 * M) - 1 ≡ 0 [MOD 2^(8 * M) - 1] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
      have h3 := (h0.symm.trans hRZ)
      have h4 : (0:ℕ) = Z := Nat.ModEq.eq_of_lt_of_lt h3 (by omega) hZlt
      exact hZ0 h4.symm
theorem zd_eq {M t D : ℕ} (ht : t < 8) (hD : D < 2^(8 * M)) :
    (D &&& (ones 8 M <<< t)) >>> t = packed 8 M (fun f => (D.testBit (8 * f + t)).toNat) := by
  have hf : ∀ f < M, (fun f => (D.testBit (8 * f + t)).toNat) f < 2^8 := fun f _ =>
    lt_of_le_of_lt (Bool.toNat_le _) (by norm_num)
  apply word_eq_of_testBit (by norm_num) _ hf
  · intro f hfM j hj
    show ((D &&& (ones 8 M <<< t)) >>> t).testBit (8 * f + j) = ((D.testBit (8 * f + t)).toNat).testBit j
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft, toNat_bit,
      decide_eq_true (show t + (8 * f + j) ≥ t by omega), Bool.true_and,
      show t + (8 * f + j) - t = 8 * f + j by omega]
    have hob : (ones 8 M).testBit (8 * f + j) = decide (j = 0) := by
      have e := SwarSieve.ones_bit 8 M (8 * f + j)
      have hm : Nat.mod (8 * f + j) 8 = j := by
        rw [show 8 * f + j = j + 8 * f by ring, nmod_add_mul, nmod_of_lt hj]
      rw [hm] at e
      by_cases hj0 : j = 0
      · rw [decide_eq_true hj0]
        exact e.mpr ⟨by omega, hj0⟩
      · rw [decide_eq_false hj0]
        cases hb : (ones 8 M).testBit (8 * f + j)
        · rfl
        · exact absurd (e.mp hb).2 hj0
    rw [hob]
    by_cases hj0 : j = 0
    · subst hj0
      rw [decide_eq_true rfl, Bool.and_true, Bool.true_and, Nat.add_zero, Nat.add_comm]
    · rw [decide_eq_false hj0, Bool.and_false, Bool.false_and]
  · intro i hi
    rw [Nat.testBit_shiftRight, Nat.testBit_and, bit_of_lt (i := t + i) hD (by omega), Bool.false_and]
end CutSound.HistFold
end
section
namespace CutSound.HistCnt
open CutSound.Word CutSound.SwarWord CutSound.Hist CutSound.HistData
abbrev Xp (β : ℕ → ℕ) (u i : ℕ) : Prop :=
  (¬ ∃ r ∈ alignedPrimes 9, r ∣ 2 * u + 1) ∧ ¬ ∃ p ∈ phasePrimes 9, p ∣ 2 * 9 * β i + 2 * u + 1
def Lc (β c : ℕ → ℕ) (hu cmin a i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2^hu), (decide (Xp β (9 * k + a) i ∧ 9 * k + a < 9 * cmin + 9 * (c i - cmin))).toNat
def Dc (β lam : ℕ → ℕ) (a i : ℕ) : ℕ := (decide (Xp β a i ∧ a < 9 ∧ a < lam i)).toNat
def cntF (β c lam : ℕ → ℕ) (h hu cmin a i : ℕ) : ℕ :=
  if i < 2^h - 1 then Lc β c hu cmin a i + Dc β lam a (i + 1) - Dc β lam a i else 0
def cntG (β c lam : ℕ → ℕ) (n hu cmin a i : ℕ) : ℕ :=
  if i < n - 1 then Lc β c hu cmin a i + Dc β lam a (i + 1) - Dc β lam a i else 0
def nlW (n : ℕ) : ℕ := lowMask (9 * n) - ((ones n 9 * 255) <<< (n - 8))
def zlW (n hu Un Lw t : ℕ) : ℕ := Fold.rotr (9 * n) t (Fold.foldTo (9 * n) hu (Lw &&& (ones 8 (Un / 8) <<< t)))
def zdW (n Dw t : ℕ) : ℕ := (Dw &&& (ones 8 (9 * n / 8) <<< t)) >>> t
def cntW (n hu Un Lw Dw t : ℕ) : ℕ :=
  if t = 7 then ((zlW n hu Un Lw 7 &&& nlW n) + ((zdW n Dw 7 >>> 8) &&& nlW n)) - (zdW n Dw 7 &&& nlW n)
  else (zlW n hu Un Lw t + (((zdW n Dw t >>> 8) &&& nlW n) + ((zdW n Dw (t + 1) &&& ones n 9) <<< (n - 8)))) -
    zdW n Dw t
def tailY (n hu Un Lw Dw : ℕ) : ℕ :=
  cntW n hu Un Lw Dw 0 + (cntW n hu Un Lw Dw 1 <<< (16 * n)) + (cntW n hu Un Lw Dw 2 <<< (2 * 16 * n)) +
    (cntW n hu Un Lw Dw 3 <<< (3 * 16 * n)) + (cntW n hu Un Lw Dw 4 <<< (4 * 16 * n)) +
    (cntW n hu Un Lw Dw 5 <<< (5 * 16 * n)) + (cntW n hu Un Lw Dw 6 <<< (6 * 16 * n)) +
    (cntW n hu Un Lw Dw 7 <<< (7 * 16 * n))
theorem dataY_tail (h hu cmin tr : ℕ) :
    HistData.dataY 9 16 h hu cmin tr =
      tailY (1 <<< h) hu ((9 <<< hu) * (1 <<< h))
        ((lowMask ((9 <<< hu) * (1 <<< h)) - ((strikeAligned (1 <<< h) (9 <<< hu) (alignedPrimes 9) |||
            strikePhase (1 <<< h) (9 <<< hu) tr (phasePrimes 9) 0) &&& lowMask ((9 <<< hu) * (1 <<< h)))) &&&
          ((lowMask (9 * cmin * (1 <<< h)) ||| ((Swar.spreadRows (1 <<< h) (9 * (1 <<< h))
              (Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) (Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1))
              ((tr >>> (704 * (1 <<< h))) &&&
                lowMask ((1 <<< Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) * (1 <<< h))) *
              ones (1 <<< h) 9) <<< (9 * cmin * (1 <<< h)))) &&& lowMask ((9 <<< hu) * (1 <<< h))))
        ((lowMask ((9 <<< hu) * (1 <<< h)) - ((strikeAligned (1 <<< h) (9 <<< hu) (alignedPrimes 9) |||
            strikePhase (1 <<< h) (9 <<< hu) tr (phasePrimes 9) 0) &&& lowMask ((9 <<< hu) * (1 <<< h)))) &&&
          ((tr >>> (768 * (1 <<< h))) &&& lowMask (9 * (1 <<< h)))) := by
  simp only [HistData.dataY, tailY, cntW, zlW, zdW, nlW, strict_eq]
theorem sig_eq {m v t : ℕ} (ht : t < 8) : sig (8 * m) (8 * v + t) = t * m + v := by
  have e1 : (8 * v + t) / 8 = v := by omega
  have e2 : (8 * m) / 8 = m := by omega
  have e3 : Nat.mod (8 * v + t) 8 = t := by
    rw [show 8 * v + t = t + 8 * v by ring, nmod_add_mul, nmod_of_lt ht]
  rw [sig, e1, e2, e3]
  ring
theorem sig_lt {m x : ℕ} (hx : x < 8 * m) : sig (8 * m) x < 8 * m := by
  have e2 : (8 * m) / 8 = m := by omega
  have h1 : x / 8 < m := by omega
  have h2 : Nat.mod x 8 < 8 := nmod_lt x (by norm_num)
  have h3 : m * Nat.mod x 8 ≤ m * 7 := Nat.mul_le_mul_left m (by omega)
  rw [sig, e2]
  omega
theorem ndm (a b : ℕ) : b * (a / b) + Nat.mod a b = a := Nat.div_add_mod a b
theorem pos_eq (m f t : ℕ) : 8 * f + t = f / m * (8 * m) + (8 * Nat.mod f m + t) := by
  have e := ndm f m
  conv_lhs => rw [← e]
  ring
theorem succ_div_mod {f m : ℕ} (hm : 0 < m) (h : Nat.mod f m ≠ m - 1) :
    (f + 1) / m = f / m ∧ Nat.mod (f + 1) m = Nat.mod f m + 1 := by
  have e := ndm f m
  have hv := nmod_lt f hm
  have hv1 : Nat.mod f m + 1 < m := by omega
  have ef : f + 1 = (Nat.mod f m + 1) + m * (f / m) := by omega
  constructor
  · rw [ef, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hv1, Nat.zero_add]
  · rw [ef, nmod_add_mul, nmod_of_lt hv1]
theorem ones_bit' (w n t : ℕ) : (ones w n).testBit t = decide (t < w * n ∧ Nat.mod t w = 0) := by
  by_cases h : t < w * n ∧ Nat.mod t w = 0
  · rw [decide_eq_true h]
    exact (SwarSieve.ones_bit w n t).mpr h
  · rw [decide_eq_false h]
    cases hb : (ones w n).testBit t
    · rfl
    · exact absurd ((SwarSieve.ones_bit w n t).mp hb) h
theorem and255 {x : ℕ} (hx : x < 256) : x &&& 255 = x := by
  have e : (255:ℕ) = lowMask 8 := by decide
  rw [e, and_lowMask, nmod_of_lt (show x < 2^8 from lt_of_lt_of_eq hx (by norm_num))]
theorem bitLen_le : ∀ (f k x : ℕ), x < 2^k → Swar.bitLen f x ≤ k
  | 0, k, _, _ => Nat.zero_le k
  | f+1, k, x, hx => by
    show (if x = 0 then 0 else Swar.bitLen f (x >>> 1) + 1) ≤ k
    split_ifs with h0
    · exact Nat.zero_le k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          rw [pow_zero] at hx
          omega
        · omega⟩
      have h1 : x >>> 1 < 2^k' := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        rw [pow_succ] at hx
        omega
      have := bitLen_le f k' (x >>> 1) h1
      omega
theorem lv_bounds (hu cmin : ℕ) :
    2^(Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) ≤ 64 ∧
      min 64 (2^hu - cmin) ≤ 2^(Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) := by
  rw [Nat.one_shiftLeft]
  have hy : min 64 (2^hu - cmin) - 1 < 2^6 := by
    have : min 64 (2^hu - cmin) ≤ 64 := min_le_left _ _
    have : (2:ℕ)^6 = 64 := by norm_num
    omega
  constructor
  · have h1 := bitLen_le 7 6 _ hy
    calc 2^(Swar.bitLen 7 (min 64 (2^hu - cmin) - 1)) ≤ 2^6 := Nat.pow_le_pow_right (by decide) h1
      _ = 64 := by norm_num
  · have h2 := Swar.lt_two_pow_bitLen 7 (min 64 (2^hu - cmin) - 1) (lt_of_lt_of_le hy (by norm_num))
    omega
theorem Lc_le (β c : ℕ → ℕ) (hu cmin a i : ℕ) : Lc β c hu cmin a i ≤ 2^hu :=
  HistFold.sum_toNat_le (fun k => decide (Xp β (9 * k + a) i ∧ 9 * k + a < 9 * cmin + 9 * (c i - cmin))) (2^hu)
theorem Dc_le (β lam : ℕ → ℕ) (a i : ℕ) : Dc β lam a i ≤ 1 := Bool.toNat_le _
def NLF (m f : ℕ) : ℕ := if Nat.mod f m = m - 1 then 0 else 255
def MaskF (G : ℕ → ℕ) (m f : ℕ) : ℕ := if Nat.mod f m = m - 1 then 0 else G f
def A1F (Dz : ℕ → ℕ) (m f : ℕ) : ℕ := if Nat.mod f m = m - 1 then 0 else Dz (f + 1)
def A2F (Dz : ℕ → ℕ) (m f : ℕ) : ℕ := if Nat.mod f m = m - 1 then Dz (m * (f / m)) else 0
theorem NLF_fit (m : ℕ) : Fits 8 (9 * m) (NLF m) := fun f _ => by
  show (if Nat.mod f m = m - 1 then 0 else 255) < 2^8
  split_ifs <;> norm_num
theorem nl_eq {n m : ℕ} (hn : n = 8 * m) (hm : 0 < m) : nlW n = packed 8 (9 * m) (NLF m) := by
  subst hn
  have hlow : lowMask (9 * (8 * m)) = packed 8 (9 * m) (fun _ => 255) := by
    have e1 := HistFold.ones255 (9 * m)
    rw [lowMask_eq, show 9 * (8 * m) = 8 * (9 * m) by ring, ← e1, scale_pack, Nat.mul_one]
  have e2 : (255:ℕ) * 2^(8 * m - 8) = packed 8 m (fun v => if v = m - 1 then 255 else 0) := by
    rw [show 8 * m - 8 = 8 * (m - 1) by omega]
    exact HistField.single_lane 8 m (m - 1) 255 (by omega)
  have hsh : (ones (8 * m) 9 * 255) <<< (8 * m - 8) =
      packed 8 (9 * m) (fun f => if Nat.mod f m = m - 1 then 255 else 0) := by
    rw [constant_eq (8 * m) 9 255 (by omega), Nat.shiftLeft_eq, pack_scale]
    simp only [e2]
    exact packed_blocks 8 m hm (fun _ v => if v = m - 1 then 255 else 0) 9
  unfold nlW
  rw [hlow, hsh, pack_sub 8 (9 * m) (fun _ => 255) (fun f => if Nat.mod f m = m - 1 then 255 else 0)
    (fun f _ => by
      show (if Nat.mod f m = m - 1 then 255 else 0) ≤ 255
      split_ifs <;> omega)]
  apply pack_congr
  intro f _
  show 255 - (if Nat.mod f m = m - 1 then 255 else 0) = if Nat.mod f m = m - 1 then 0 else 255
  split_ifs <;> rfl
theorem and_nl {m : ℕ} (G : ℕ → ℕ) (hG : ∀ f, G f < 256) :
    packed 8 (9 * m) G &&& packed 8 (9 * m) (NLF m) = packed 8 (9 * m) (MaskF G m) := by
  have hGf : Fits 8 (9 * m) G := fun f _ => lt_of_lt_of_eq (hG f) (by norm_num)
  rw [word_and (by norm_num) G (NLF m) hGf (NLF_fit m)]
  apply pack_congr
  intro f _
  show G f &&& NLF m f = MaskF G m f
  unfold NLF MaskF
  by_cases hv : Nat.mod f m = m - 1
  · rw [if_pos hv, if_pos hv, Nat.and_zero]
  · rw [if_neg hv, if_neg hv, and255 (hG f)]
theorem shr8 {M : ℕ} (F : ℕ → ℕ) (hF : Fits 8 M F) (hM : 0 < M) :
    packed 8 M F >>> 8 = packed 8 M (fun f => if f + 1 < M then F (f + 1) else 0) := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [HistLane.high_lanes F hF, packed_extend 8 M' 1 (fun i => F (i + 1))]
  apply pack_congr
  intro f _
  show (if f < M' then F (f + 1) else 0) = if f + 1 < M' + 1 then F (f + 1) else 0
  by_cases h : f < M'
  · rw [if_pos h, if_pos (show f + 1 < M' + 1 by omega)]
  · rw [if_neg h, if_neg (show ¬ f + 1 < M' + 1 by omega)]
theorem A1_eq {m : ℕ} (hm : 0 < m) (Dz : ℕ → ℕ) (hDz : ∀ f, Dz f ≤ 1) :
    (packed 8 (9 * m) Dz >>> 8) &&& packed 8 (9 * m) (NLF m) = packed 8 (9 * m) (A1F Dz m) := by
  have hfit : Fits 8 (9 * m) Dz := fun f _ => lt_of_le_of_lt (hDz f) (by norm_num)
  have hsh : Fits 8 (9 * m) (fun f => if f + 1 < 9 * m then Dz (f + 1) else 0) := fun f _ => by
    show (if f + 1 < 9 * m then Dz (f + 1) else 0) < 2^8
    split_ifs
    · exact lt_of_le_of_lt (hDz _) (by norm_num)
    · norm_num
  rw [shr8 Dz hfit (by omega), word_and (by norm_num) _ (NLF m) hsh (NLF_fit m)]
  apply pack_congr
  intro f hf
  show (if f + 1 < 9 * m then Dz (f + 1) else 0) &&& NLF m f = A1F Dz m f
  unfold NLF A1F
  by_cases h1 : Nat.mod f m = m - 1
  · rw [if_pos h1, if_pos h1, Nat.and_zero]
  · have h2 : f + 1 < 9 * m := by
      by_contra hc
      have hf9 : f = (m - 1) + m * 8 := by omega
      apply h1
      rw [hf9, nmod_add_mul, nmod_of_lt (show m - 1 < m by omega)]
    rw [if_neg h1, if_neg h1, if_pos h2, and255 (show Dz (f + 1) < 256 by have := hDz (f + 1); omega)]
theorem A2_eq {m : ℕ} (hm : 0 < m) (Dz : ℕ → ℕ) (hDz : ∀ f, Dz f ≤ 1) :
    (packed 8 (9 * m) Dz &&& ones (8 * m) 9) <<< (8 * m - 8) = packed 8 (9 * m) (A2F Dz m) := by
  have hrows : packed 8 (9 * m) Dz = packed (8 * m) 9 (fun a => packed 8 m (fun v => Dz (m * a + v))) := by
    rw [packed_blocks 8 m hm (fun a v => Dz (m * a + v)) 9]
    apply pack_congr
    intro f _
    show Dz f = Dz (m * (f / m) + Nat.mod f m)
    rw [ndm]
  have hone : ones (8 * m) 9 = packed (8 * m) 9 (fun _ => 1) := ones_eq (8 * m) 9 (by omega)
  have hrowfit : ∀ a < 9, packed 8 m (fun v => Dz (m * a + v)) < 2^(8 * m) := fun a _ =>
    packed_lt 8 m _ (fun v _ => lt_of_le_of_lt (hDz _) (by norm_num))
  have hone_fit : ∀ a < 9, (1:ℕ) < 2^(8 * m) := fun _ _ => Nat.one_lt_two_pow_iff.mpr (by omega)
  have hrow1 : ∀ a, packed 8 m (fun v => Dz (m * a + v)) &&& 1 = Dz (m * a) := fun a => by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have h1 := word_testBit (w := 8) (fun v => Dz (m * a + v))
        (fun v _ => lt_of_le_of_lt (hDz _) (by norm_num)) hm (show 0 < 8 by norm_num)
      rw [Nat.mul_zero, Nat.zero_add] at h1
      rw [h1]
      simp
    · have h2 : (1:ℕ).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : (1:ℕ) < 2^1) (Nat.pow_le_pow_right (by decide) hj))
      have h3 : (Dz (m * a)).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_le_of_lt (hDz _)
          (lt_of_lt_of_le (by norm_num : (1:ℕ) < 2^1) (Nat.pow_le_pow_right (by decide) hj)))
      rw [h2, h3, Bool.and_false]
  have e3 : ∀ a, Dz (m * a) * 2^(8 * m - 8) = packed 8 m (fun v => if v = m - 1 then Dz (m * a) else 0) :=
    fun a => by
      rw [show 8 * m - 8 = 8 * (m - 1) by omega]
      exact HistField.single_lane 8 m (m - 1) (Dz (m * a)) (by omega)
  rw [hrows, hone, word_and (by omega) _ _ hrowfit hone_fit]
  simp only [hrow1]
  rw [Nat.shiftLeft_eq, pack_scale]
  simp only [e3]
  exact packed_blocks 8 m hm (fun a v => if v = m - 1 then Dz (m * a) else 0) 9
theorem A12 {m t f : ℕ} (β lam : ℕ → ℕ) (hm : 0 < m) :
    A1F (fun g => Dc β lam (g / m) (t * m + Nat.mod g m)) m f +
        A2F (fun g => Dc β lam (g / m) ((t + 1) * m + Nat.mod g m)) m f =
      Dc β lam (f / m) (t * m + Nat.mod f m + 1) := by
  unfold A1F A2F
  by_cases hv : Nat.mod f m = m - 1
  · rw [if_pos hv, if_pos hv, Nat.zero_add]
    show Dc β lam (m * (f / m) / m) ((t + 1) * m + Nat.mod (m * (f / m)) m) =
      Dc β lam (f / m) (t * m + Nat.mod f m + 1)
    have hz : Nat.mod (m * (f / m)) m = 0 := by
      rw [show m * (f / m) = 0 + m * (f / m) by omega, nmod_add_mul, nmod_of_lt hm]
    rw [Nat.mul_div_cancel_left _ hm, hz, hv,
      show (t + 1) * m + 0 = t * m + (m - 1) + 1 by rw [Nat.add_mul, Nat.one_mul]; omega]
  · rw [if_neg hv, if_neg hv, Nat.add_zero]
    show Dc β lam ((f + 1) / m) (t * m + Nat.mod (f + 1) m) = Dc β lam (f / m) (t * m + Nat.mod f m + 1)
    obtain ⟨e1, e2⟩ := succ_div_mod hm hv
    rw [e1, e2, ← Nat.add_assoc]
theorem zl_eq {n m hu t Lw : ℕ} (hn : n = 8 * m) (hm : 0 < m) (hu7 : hu ≤ 7) (ht : t < 8)
    (hL : Lw < 2^(9 * 2^hu * n)) (P : ℕ → ℕ → Bool)
    (hLb : ∀ u < 9 * 2^hu, ∀ x < n, Lw.testBit (u * n + x) = P u x) :
    zlW n hu (9 * 2^hu * n) Lw t =
      packed 8 (9 * m) (fun f => ∑ k ∈ Finset.range (2^hu), (P (9 * k + f / m) (8 * Nat.mod f m + t)).toNat) := by
  subst hn
  have eK : 9 * 2^hu * (8 * m) / 8 = 9 * 2^hu * m := by
    rw [show 9 * 2^hu * (8 * m) = 8 * (9 * 2^hu * m) by ring, Nat.mul_div_cancel_left _ (by norm_num : 0 < 8)]
  have eQ : 9 * (8 * m) = 8 * (9 * m) := by ring
  unfold zlW
  rw [eK, eQ]
  set x := Lw &&& (ones 8 (9 * 2^hu * m) <<< t) with hxdef
  have hx : x < 2^(8 * (9 * m) * 2^hu) :=
    lt_of_le_of_lt Nat.and_le_left (by rw [show 8 * (9 * m) * 2^hu = 9 * 2^hu * (8 * m) by ring]; exact hL)
  have hsel : ∀ i, x.testBit i = true → Nat.mod i 8 = t := fun i hi => by
    simp only [hxdef, Nat.testBit_and, Nat.testBit_shiftLeft, ones_bit', Bool.and_eq_true,
      decide_eq_true_eq] at hi
    obtain ⟨_, hge, _, hmod⟩ := hi
    have e := ndm (i - t) 8
    rw [hmod, Nat.add_zero] at e
    have hi2 : i = t + 8 * ((i - t) / 8) := by omega
    rw [hi2, nmod_add_mul, nmod_of_lt ht]
  rw [HistFold.fold_sel (M := 9 * m) (by omega) hu7 ht hx hsel]
  apply pack_congr
  intro f hf
  show HistFold.colCnt x (8 * (9 * m)) hu (8 * f + t) = _
  unfold HistFold.colCnt
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  congr 1
  have ha : f / m < 9 := (Nat.div_lt_iff_lt_mul hm).mpr hf
  have hv := nmod_lt f hm
  have hpos : 8 * (9 * m) * k + (8 * f + t) = (9 * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) := by
    have e := ndm f m
    conv_lhs => rw [← e]
    ring
  have hu' : 9 * k + f / m < 9 * 2^hu := by omega
  have hx' : 8 * Nat.mod f m + t < 8 * m := by omega
  have hge' : (9 * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) ≥ t := by omega
  have hlt : (9 * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) - t < 8 * (9 * 2^hu * m) := by
    have h1 : (9 * k + f / m + 1) * (8 * m) ≤ (9 * 2^hu) * (8 * m) := Nat.mul_le_mul_right _ hu'
    have h2 : (9 * 2^hu) * (8 * m) = 8 * (9 * 2^hu * m) := by ring
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hmod0 : Nat.mod ((9 * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) - t) 8 = 0 := by
    rw [show (9 * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) - t =
        0 + 8 * ((9 * k + f / m) * m + Nat.mod f m) by
      have : (9 * k + f / m) * (8 * m) = 8 * ((9 * k + f / m) * m) := by ring
      omega, nmod_add_mul, nmod_of_lt (show 0 < 8 by norm_num)]
  rw [hpos, hxdef, Nat.testBit_and, hLb _ hu' _ hx', Nat.testBit_shiftLeft, ones_bit']
  simp only [decide_eq_true hge', decide_eq_true (show _ ∧ _ from ⟨hlt, hmod0⟩), Bool.and_true]
theorem zd_eq' {n m t Dw : ℕ} (hn : n = 8 * m) (hm : 0 < m) (ht : t < 8) (hD : Dw < 2^(9 * n))
    (P : ℕ → ℕ → Bool) (hDb : ∀ u < 9, ∀ x < n, Dw.testBit (u * n + x) = P u x) :
    zdW n Dw t = packed 8 (9 * m) (fun f => (P (f / m) (8 * Nat.mod f m + t)).toNat) := by
  subst hn
  have eK : 9 * (8 * m) / 8 = 9 * m := by omega
  unfold zdW
  rw [eK, HistFold.zd_eq (M := 9 * m) (D := Dw) ht (by rw [show 8 * (9 * m) = 9 * (8 * m) by ring]; exact hD)]
  apply pack_congr
  intro f hf
  show (Dw.testBit (8 * f + t)).toNat = (P (f / m) (8 * Nat.mod f m + t)).toNat
  have ha : f / m < 9 := (Nat.div_lt_iff_lt_mul hm).mpr hf
  have hv := nmod_lt f hm
  rw [pos_eq m f t, hDb (f / m) ha (8 * Nat.mod f m + t) (by omega)]
theorem cntW_eq {n m hu cmin Lw Dw : ℕ} (β c lam : ℕ → ℕ) (hn : n = 8 * m) (hm : 0 < m) (hu7 : hu ≤ 7)
    (hL : Lw < 2^(9 * 2^hu * n)) (hD : Dw < 2^(9 * n))
    (hLb : ∀ u < 9 * 2^hu, ∀ x < n, Lw.testBit (u * n + x) =
      decide (Xp β u (sig n x) ∧ u < 9 * cmin + 9 * (c (sig n x) - cmin)))
    (hDb : ∀ u < 9, ∀ x < n, Dw.testBit (u * n + x) = decide (Xp β u (sig n x) ∧ u < 9 ∧ u < lam (sig n x)))
    (hle : ∀ a < 9, ∀ i < n - 1, Dc β lam a i ≤ Lc β c hu cmin a i + Dc β lam a (i + 1))
    {t : ℕ} (ht : t < 8) :
    cntW n hu (9 * 2^hu * n) Lw Dw t =
      packed 8 (9 * m) (fun f => cntG β c lam n hu cmin (f / m) (t * m + Nat.mod f m)) := by
  subst hn
  have hZl : ∀ t' < 8, zlW (8 * m) hu (9 * 2^hu * (8 * m)) Lw t' =
      packed 8 (9 * m) (fun f => Lc β c hu cmin (f / m) (t' * m + Nat.mod f m)) := fun t' ht' => by
    rw [zl_eq rfl hm hu7 ht' hL _ hLb]
    apply pack_congr
    intro f _
    simp only [sig_eq ht']
    rfl
  have hZd : ∀ t' < 8, zdW (8 * m) Dw t' =
      packed 8 (9 * m) (fun f => Dc β lam (f / m) (t' * m + Nat.mod f m)) := fun t' ht' => by
    rw [zd_eq' rfl hm ht' hD _ hDb]
    apply pack_congr
    intro f _
    simp only [sig_eq ht']
    rfl
  have hZlfit : ∀ t', ∀ f, Lc β c hu cmin (f / m) (t' * m + Nat.mod f m) < 256 := fun t' f => by
    have h1 := Lc_le β c hu cmin (f / m) (t' * m + Nat.mod f m)
    have h2 : 2^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
    have : (2:ℕ)^7 = 128 := by norm_num
    omega
  have hDz1 : ∀ t', ∀ f, Dc β lam (f / m) (t' * m + Nat.mod f m) ≤ 1 := fun _ _ => Dc_le _ _ _ _
  have hNL := nl_eq (n := 8 * m) rfl hm
  unfold cntW
  by_cases ht7 : t = 7
  · subst ht7
    rw [if_pos (rfl : (7:ℕ) = 7), hZl 7 (by norm_num), hZd 7 (by norm_num), hNL, and_nl _ (hZlfit 7),
      A1_eq hm _ (hDz1 7), and_nl _ (fun f => lt_of_le_of_lt (hDz1 7 f) (by norm_num))]
    apply Nat.sub_eq_of_eq_add
    simp only [pack_add]
    apply pack_congr
    intro f hf
    have ha : f / m < 9 := (Nat.div_lt_iff_lt_mul hm).mpr hf
    have hv := nmod_lt f hm
    unfold MaskF A1F cntG
    by_cases h1 : Nat.mod f m = m - 1
    · rw [if_pos h1, if_pos h1, if_pos h1,
        if_neg (show ¬ (7 * m + Nat.mod f m < 8 * m - 1) by omega)]
    · rw [if_neg h1, if_neg h1, if_neg h1]
      have hi : 7 * m + Nat.mod f m < 8 * m - 1 := by omega
      rw [if_pos hi]
      show Lc β c hu cmin (f / m) (7 * m + Nat.mod f m) +
          Dc β lam ((f + 1) / m) (7 * m + Nat.mod (f + 1) m) =
        Lc β c hu cmin (f / m) (7 * m + Nat.mod f m) + Dc β lam (f / m) (7 * m + Nat.mod f m + 1) -
          Dc β lam (f / m) (7 * m + Nat.mod f m) + Dc β lam (f / m) (7 * m + Nat.mod f m)
      obtain ⟨e1, e2⟩ := succ_div_mod hm h1
      rw [e1, e2, ← Nat.add_assoc]
      have := hle (f / m) ha (7 * m + Nat.mod f m) hi
      omega
  · have ht6 : t ≤ 6 := by omega
    rw [if_neg ht7, hZl t ht, hZd t ht, hZd (t + 1) (by omega), hNL, A1_eq hm _ (hDz1 t),
      A2_eq hm _ (hDz1 (t + 1))]
    apply Nat.sub_eq_of_eq_add
    simp only [pack_add]
    apply pack_congr
    intro f hf
    have ha : f / m < 9 := (Nat.div_lt_iff_lt_mul hm).mpr hf
    have hv := nmod_lt f hm
    rw [A12 β lam hm]
    have htm : t * m ≤ 6 * m := Nat.mul_le_mul_right m ht6
    have hi : t * m + Nat.mod f m < 8 * m - 1 := by omega
    unfold cntG
    rw [if_pos hi]
    have := hle (f / m) ha (t * m + Nat.mod f m) hi
    omega
theorem tail_eq {h m hu cmin Lw Dw : ℕ} (β c lam : ℕ → ℕ) (hn : 2^h = 8 * m) (hm : 0 < m) (hu7 : hu ≤ 7)
    (hL : Lw < 2^(9 * 2^hu * 2^h)) (hD : Dw < 2^(9 * 2^h))
    (hLb : ∀ u < 9 * 2^hu, ∀ x < 2^h, Lw.testBit (u * 2^h + x) =
      decide (Xp β u (sig (2^h) x) ∧ u < 9 * cmin + 9 * (c (sig (2^h) x) - cmin)))
    (hDb : ∀ u < 9, ∀ x < 2^h, Dw.testBit (u * 2^h + x) =
      decide (Xp β u (sig (2^h) x) ∧ u < 9 ∧ u < lam (sig (2^h) x)))
    (hle : ∀ a < 9, ∀ i < 2^h - 1, Dc β lam a i ≤ Lc β c hu cmin a i + Dc β lam a (i + 1)) :
    tailY (2^h) hu (9 * 2^hu * 2^h) Lw Dw = HistSegRec.Yw h (cntF β c lam h hu cmin) := by
  have hm8 : 2^h / 8 = m := by omega
  have hcw : ∀ t < 8, cntW (2^h) hu (9 * 2^hu * 2^h) Lw Dw t = HistSegRec.cw h (cntF β c lam h hu cmin) t :=
    fun t ht => by
      rw [cntW_eq β c lam hn hm hu7 hL hD hLb hDb hle ht, HistSegRec.cw_eq, hm8]
      rfl
  unfold tailY HistSegRec.Yw
  rw [hcw 0 (by norm_num), hcw 1 (by norm_num), hcw 2 (by norm_num), hcw 3 (by norm_num),
    hcw 4 (by norm_num), hcw 5 (by norm_num), hcw 6 (by norm_num), hcw 7 (by norm_num)]
theorem dataY_eq {h hu cmin tr : ℕ} (β c lam : ℕ → ℕ) (h3 : 3 ≤ h) (h17 : h ≤ 17) (hu7 : hu ≤ 7)
    (hcmin : cmin ≤ 64)
    (hT1 : ∀ k < (phasePrimes 9).length, ∀ t < 64, ∀ x < 2^h, tr.testBit ((64 * k + t) * 2^h + x) =
      decide (HistField.tauV (2 * 9) (β (HistData.sig (2^h) x)) ((phasePrimes 9).getD k 0) = t))
    (hT2 : ∀ r < 64, ∀ x < 2^h, tr.testBit ((704 + r) * 2^h + x) = decide (r < c (HistData.sig (2^h) x) - cmin))
    (hT3 : ∀ r < 9, ∀ x < 2^h, tr.testBit ((768 + r) * 2^h + x) = decide (r < lam (HistData.sig (2^h) x)))
    (hc : ∀ i < 2^h, cmin ≤ c i ∧ c i < cmin + 64 ∧ c i ≤ 2^hu)
    (hle : ∀ a < 9, ∀ i < 2^h - 1, Dc β lam a i ≤ Lc β c hu cmin a i + Dc β lam a (i + 1)) :
    HistData.dataY 9 16 h hu cmin tr = HistSegRec.Yw h (cntF β c lam h hu cmin) ∧
      ∀ a i, cntF β c lam h hu cmin a i < 256 := by
  refine ⟨?_, fun a i => ?_⟩
  · have np : 0 < 2^h := Nat.two_pow_pos h
    obtain ⟨m, hn⟩ : ∃ m, 2^h = 8 * m :=
      ⟨2^(h - 3), by rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add, Nat.add_sub_cancel' h3]⟩
    have hm : 0 < m := by omega
    have hU : 9 * 2^hu < 2^39 := by
      have h1 : 2^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
      have : (2:ℕ)^7 = 128 := by norm_num
      have : (2:ℕ)^39 = 549755813888 := by norm_num
      omega
    have hap : ∀ r ∈ alignedPrimes 9, r / 2 * 2 + 1 = r := by decide
    have hpp : ∀ p ∈ phasePrimes 9, p / 2 * 2 + 1 = p ∧ p ≤ 64 := by decide
    have hlv := lv_bounds hu cmin
    have hT2' : ∀ r < 64, ∀ x < 2^h, tr.testBit ((704 + r) * 2^h + x) =
        decide (r < (fun i => c i - cmin) (HistData.sig (2^h) x)) := hT2
    have hd : ∀ x < 2^h, (fun i => c i - cmin) (HistData.sig (2^h) x) ≤
        2^(Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) := fun x hx => by
      have hs : HistData.sig (2^h) x < 2^h := by
        rw [hn] at hx ⊢
        exact sig_lt hx
      obtain ⟨c1, c2, c3⟩ := hc _ hs
      have h2 := hlv.2
      show c (HistData.sig (2^h) x) - cmin ≤ _
      omega
    have e1 : (1:ℕ) <<< h = 2^h := by rw [Nat.one_shiftLeft]
    have e2 : (9:ℕ) <<< hu = 9 * 2^hu := by rw [Nat.shiftLeft_eq]
    rw [dataY_tail, e1, e2]
    refine tail_eq β c lam hn hm hu7 ?_ ?_ ?_ ?_ hle
    · exact lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt (Nat.sub_le _ _) (lowMask_lt _))
    · exact lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt Nat.and_le_right (lowMask_lt _))
    · intro u hu x hx
      rw [Nat.testBit_and, X_bit β np hU (alignedPrimes 9) (phasePrimes 9) hap hpp hT1 hu hx,
        valid_bit (q := 9) (fun i => c i - cmin) np (by norm_num) hlv.1 hT2' hd hu hx, ← Bool.decide_and]
      all_goals exact decide_eq_decide.mpr Iff.rfl
    · intro u hu9 x hx
      have hu' : u < 9 * 2^hu := by
        have := Nat.two_pow_pos hu
        omega
      rw [Nat.testBit_and, X_bit β np hU (alignedPrimes 9) (phasePrimes 9) hap hpp hT1 hu' hx,
        invLo_bit lam hT3 hx, ← Bool.decide_and]
      all_goals exact decide_eq_decide.mpr Iff.rfl
  · unfold cntF
    split_ifs
    · have h1 := Lc_le β c hu cmin a i
      have h2 := Dc_le β lam a (i + 1)
      have h3 : 2^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
      have : (2:ℕ)^7 = 128 := by norm_num
      omega
    · norm_num
end CutSound.HistCnt
end
section
namespace CutSound.LinQG95
def kd : List ℕ := [0, 1, 2, 0, 1, 2, 0, 0]
def gs : List ℕ := [1, 5]
def pa : List ℕ := [51, 0, 11, 1, 21, 0, 3, 31, 62, 42, 22, 1, 6, 12, 63, 2, 53, 33, 13, 43, 23, 3, 54, 14, 12, 48, 24, 55, 49, 65, 25, 4, 56, 35, 66, 45, 26, 5, 36, 15, 56, 46, 6, 37, 16, 47, 27, 7, 24, 25, 68, 48, 28, 58, 38, 18, 28, 8, 59, 39, 70, 49, 29, 9, 40, 19, 71, 50, 10, 60, 41, 20]
def pg : List ℕ := [1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def dp : List ℕ := [7, 0, 2, 1, 3, 0, 2, 5, 7, 4, 10, 1, 3, 4, 6, 3, 8, 10, 5, 3, 8, 2, 9, 7, 4, 6, 5, 7, 8, 5, 7, 4, 10, 9, 11, 8, 6, 1, 7, 4, 10, 9, 3, 2, 9, 7, 8, 6, 5, 7, 12, 6, 9, 7, 8, 6, 9, 8, 6, 5, 11, 8, 6, 5, 11, 4, 10, 13, 11, 12, 10, 9]
def dvd : 95 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t95 95 = true := by decide +kernel
def gen : MulGen.genB Pilot.LinT.t95 95 9 kd gs pa pg dp = true := by decide +kernel
def mul : ClassQ.mulB Pilot.LinT.t95 95 9 kd = true := MulGen.mulB_of_gen res gen
def kds : ClassQ.kdB kd Pilot.LinT.t95.J = true := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t95 kd = true := by decide +kernel
end CutSound.LinQG95
end
section
noncomputable section
namespace CutSound.Bridge9
open CutSound.ChainU CutSound.ChainUW CutSound.BridgeQ9
structure S1Facts (p : Pilot.Check9.Params) (K : ℕ) (o : Pilot.Check9.O1) : Prop where
  cover : S1I.Cover p.R p.cap p.a0 p.n
  tins : S1I.TIns 6 p.TW (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.TP0 o.TW o.TR1 o.TA o.TAm
  uz : S1I.UWords 6 (uenc p.w K) t3 (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.ZP0 o.ZW o.ZR1 o.ZA o.ZAm
  u1r : S1I.UWords 6 (uenc p.w K) t1r (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.aP0r o.aWr o.aR1r o.aAr o.aAmr
  u1i : S1I.UWords 6 (uenc p.w K) t1i (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.aP0i o.aWi o.aR1i o.aAi o.aAmi
  u2r : S1I.UWords 6 (uenc p.w K) t2r (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.bP0r o.bWr o.bR1r o.bAr o.bAmr
  u2i : S1I.UWords 6 (uenc p.w K) t2i (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.bP0i o.bWi o.bR1i o.bAi o.bAmi
def NodeSound (nodes : Pilot.Check9.Params → List ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (p : Pilot.Check9.Params) (D : ℕ) : Prop :=
  ∀ T Z E1 E2 : List ℕ, S1I.Cover p.R Node.cap p.a0 p.n →
    LanesOK p.TW p.B p.w p.n p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 p.R p.M Node.cap p.a0 T Z E1 E2 →
    nodes p T Z E1 E2 = true → CellsOK p.R p.M D
structure Lit9 (p : Pilot.Check9.Params) (K : ℕ) : Prop where
  tlit : S1I.TLit p.TW p.B ⟨p.t2, p.t3, p.t4, p.t5, p.t6, p.t7⟩
  hlt : 6 * (5 * (Node.cap + 1)) < 2^(p.TW - 1)
  o54 : p.t5 ≤ p.t4
  k2 : p.t2 ≤ K
  kn : p.n + 1 ≤ K
  n2 : p.n ≤ p.t2
  ha0 : 1 ≤ p.a0
  hR : 0 < p.R
  hcap : p.cap = Node.cap
end CutSound.Bridge9
end
end
