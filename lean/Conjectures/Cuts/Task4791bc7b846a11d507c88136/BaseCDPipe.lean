import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseB2
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCD3

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
noncomputable def tierOf : ℕ → RefTier
  | 0 => tier524k | 1 => tier262k | 2 => tier131k | _ + 3 => tier65k
noncomputable def bwOf : (tk : ℕ) → BandWeights (tierOf tk)
  | 0 => bw524k | 1 => bw262k | 2 => bw131k | _ + 3 => bw65k
noncomputable def twValOf : (tk : ℕ) → TierWords tk
  | 0 => cTW524k.val | 1 => cTW262k.val | 2 => cTW131k.val
  | _ + 3 => ⟨cTW65k.val.u420RW, cTW65k.val.l420RW, cTW65k.val.netBudgetLoW, cTW65k.val.sqrtUnitHiW,
      cTW65k.val.centerLoW, cTW65k.val.centerHiW, cTW65k.val.nzLogLoW, cTW65k.val.nzLogHiW, cTW65k.val.log14HiW⟩
noncomputable def wbsValOf : ℕ → List ℕ
  | 0 => cWbs524k.val | 1 => cWbs262k.val | 2 => cWbs131k.val | _ => cWbs65k.val
theorem tier_node_eq {tk : ℕ} (htk : tk < 4) (n : ℕ) :
    (tierOf tk).node n = Task4791Edges.edge (2 ^ tk * (tierJ0 tk + tierStride tk * n)) := by
  interval_cases tk <;> rfl
theorem tier_node0_le {tk : ℕ} (htk : tk < 4) : (tierOf tk).node 0 ≤ 10 ^ 12 := by
  rw [tier_node_eq htk 0]; interval_cases tk <;> decide +kernel
def lowSums4With (w mLow cut x : ℕ) : ℕ × ℕ :=
  load x fun x =>
  load (x &&& ((1 <<< (w * cut)) - 1)) fun xl =>
  load ((1 <<< (4 * w)) - 1) fun u =>
  load (u * u) fun u2 =>
  load (((xl >>> (w * 0)) &&& mLow) % u2) fun a0 =>
  load (((xl >>> (w * 1)) &&& mLow) % u2) fun a1 =>
  load (((xl >>> (w * 2)) &&& mLow) % u2) fun a2 =>
  load (((xl >>> (w * 3)) &&& mLow) % u2) fun a3 =>
    (a0 % u + a1 % u + a2 % u + a3 % u,
     4 * (a0 / u + a1 / u + a2 / u + a3 / u) + a1 % u + 2 * (a2 % u) + 3 * (a3 % u))
def lowOf4With (w mLow base cut e x : ℕ) : ℕ :=
  loadPair (lowSums4With w mLow cut x) fun l => (base + e) * l.1 + l.2
private theorem lowOf4With_eq {w L : ℕ} (hw : 17 ≤ w) (hL : L < 2 ^ 24) (base cut e x : ℕ) (hc : cut ≤ 4 * L) :
    lowOf4With w (repeatBitsBin 24 (4 * w) L ((1 <<< w) - 1)) base cut e x =
      ∑ t ∈ range cut, (base + e + t) * lane w t x := by
  have hm : repeatBitsBin 24 (4 * w) L ((1 <<< w) - 1) = mask (4 * w) L w := by
    have hlt : (1 <<< w) - 1 < 2 ^ (4 * w) := by
      rw [Nat.one_shiftLeft]
      have h1 : 2 ^ w ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.two_pow_pos w; omega
    rw [repeatBitsBin_eq 24 (4 * w) L _ (by omega) hlt hL, mask_eq (4 * w) L w (by omega), Nat.one_shiftLeft]
  unfold lowOf4With lowSums4With
  rw [loadPair_eq]; simp only [load_eq, hm]
  have h1 : x &&& ((1 <<< (w * cut)) - 1) = x % (1 <<< (w * cut)) := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1]
  exact lowOf4_eq hw L base cut e x hc (by omega)
def streamLenF (w m cut a x : ℕ) : ℕ :=
  load x fun x => ((x >>> (w * cut)) <<< (w * a)) &&& ((1 <<< (w * m)) - 1)
def pipeStepWith (st w cc nc meo : ℕ) (sm : List (ℕ × ℕ)) (Q base e x : ℕ) : ℕ × ℕ :=
  if st = 1 then
    load (streamLenF w cc (Q - base) (base - Q) x) fun z =>
    load (spreadTreeL 17 w 128 sm nc nc z) fun cw => ((Q + e) * cw, cw)
  else
    load (streamLenF w (2 * cc) (Q - base) (base - Q) x) fun z =>
    load (z &&& meo) fun ev =>
    load ((z >>> w) &&& meo) fun od =>
    load (spreadTreeL 17 (2 * w) 128 sm nc nc (ev + od)) fun cw =>
    load (spreadTreeL 17 (2 * w) 128 sm nc nc od) fun dw => ((Q + e) * cw + dw, cw)
def mkFastMasks : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | d + 1, w => load (patMask (2 * w) w d) fun m => (w, m) :: mkFastMasks d (2 * w)
def fastWith : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (w, m) :: rest, x =>
    load x fun x =>
    load (fastWith rest x) fun hi =>
    load (((x >>> w) &&& m) <<< w) fun u => 2 * hi + u
theorem fastWith_eq : ∀ d w x, 0 < w → fastWith (mkFastMasks d w) x = fast d w x
  | 0, _, _, _ => rfl
  | d + 1, w, x, hw => by
    unfold mkFastMasks; rw [load_eq]; unfold fastWith fast
    rw [load_eq, load_eq, load_eq, fastWith_eq d (2 * w) x (by omega),
      upperDigits_ok d w x hw, Cyclo43.Words.slice, Nat.one_shiftLeft, patMask_eq (2 * w) w d (by omega)]
def prefixWF (w n x : ℕ) : ℕ :=
  load ((1 <<< w) - 1) fun d => load (x % d) fun s => ((s <<< (w * n)) - x) / d
theorem prefixWF_eq (w n x : ℕ) : prefixWF w n x = prefixW w n x := by
  unfold prefixWF prefixW; rw [load_eq, load_eq]
def combineSWith (st cc o128 : ℕ) (fm : List (ℕ × ℕ)) (low Y C : ℕ) : ℕ :=
  load low fun low => load Y fun Y => load C fun C =>
  load (Y + st * fastWith fm C) fun yc => low * o128 + (prefixWF 128 cc yc <<< 128)
def comb4SWith (st cc o128 : ℕ) (fm : List (ℕ × ℕ)) (low a1 a2 a3 a4 : ℕ) (p1 p2 p3 p4 : ℕ × ℕ) : ℕ :=
  combineSWith st cc o128 fm low (a1 * p1.1 + a2 * p2.1 + a3 * p3.1 + a4 * p4.1)
    (a1 * p1.2 + a2 * p2.2 + a3 * p3.2 + a4 * p4.2)
def comb3SWith (st cc o128 : ℕ) (fm : List (ℕ × ℕ)) (low a1 a2 a3 : ℕ) (p1 p2 p3 : ℕ × ℕ) : ℕ :=
  combineSWith st cc o128 fm low (a1 * p1.1 + a2 * p2.1 + a3 * p3.1)
    (a1 * p1.2 + a2 * p2.2 + a3 * p3.2)
def momentPipeWith (tk w nc mLow meo o128 : ℕ) (sm fm : List (ℕ × ℕ))
    (x1 x2 x3 x4 x5 x6 x7 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let cc := tierCC tk; let st := tierStride tk
  let Q := tierJ0 tk + 1; let o := tierO tk
  load (420 * lowOf4With w mLow (1 * o) (Q - 1 - 1 * o) 0 x1 +
         140 * lowOf4With w mLow (3 * o) (Q - 3 - 3 * o) 0 x3 +
          84 * lowOf4With w mLow (5 * o) (Q - 5 - 5 * o) 0 x5 +
          60 * lowOf4With w mLow (7 * o) (Q - 7 - 7 * o) 0 x7) fun lowPL =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 1) (1 * o) 0 x1) fun pL1 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 3) (3 * o) 0 x3) fun pL3 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 5) (5 * o) 0 x5) fun pL5 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 7) (7 * o) 0 x7) fun pL7 =>
  load (comb4SWith st cc o128 fm lowPL 420 140 84 60 pL1 pL3 pL5 pL7) fun pL =>
  load (210 * lowOf4With w mLow (2 * o) (Q - 2 * o) 2 x2 +
         105 * lowOf4With w mLow (4 * o) (Q - 4 * o) 4 x4 +
          70 * lowOf4With w mLow (6 * o) (Q - 6 * o) 6 x6) fun lowNL =>
  loadPair (pipeStepWith st w cc nc meo sm Q (2 * o) 2 x2) fun nL2 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (4 * o) 4 x4) fun nL4 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (6 * o) 6 x6) fun nL6 =>
  load (comb3SWith st cc o128 fm lowNL 210 105 70 nL2 nL4 nL6) fun nL =>
  load (420 * lowOf4With w mLow (1 * o) (Q - 1 * o) 1 x1 +
         140 * lowOf4With w mLow (3 * o) (Q - 3 * o) 3 x3 +
          84 * lowOf4With w mLow (5 * o) (Q - 5 * o) 5 x5 +
          60 * lowOf4With w mLow (7 * o) (Q - 7 * o) 7 x7) fun lowPH =>
  loadPair (pipeStepWith st w cc nc meo sm Q (1 * o) 1 x1) fun pH1 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (3 * o) 3 x3) fun pH3 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (5 * o) 5 x5) fun pH5 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (7 * o) 7 x7) fun pH7 =>
  load (comb4SWith st cc o128 fm lowPH 420 140 84 60 pH1 pH3 pH5 pH7) fun pH =>
  load (210 * lowOf4With w mLow (2 * o) (Q - 2 - 2 * o) 0 x2 +
         105 * lowOf4With w mLow (4 * o) (Q - 4 - 4 * o) 0 x4 +
          70 * lowOf4With w mLow (6 * o) (Q - 6 - 6 * o) 0 x6) fun lowNH =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 2) (2 * o) 0 x2) fun nH2 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 4) (4 * o) 0 x4) fun nH4 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 6) (6 * o) 0 x6) fun nH6 =>
  load (comb3SWith st cc o128 fm lowNH 210 105 70 nH2 nH4 nH6) fun nH =>
    (pL, nL, pH, nH)
def momentPipe (tk w x1 x2 x3 x4 x5 x6 x7 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let cc := tierCC tk; let st := tierStride tk; let nc := (cc + 131071) / 131072
  let sw := if st = 1 then w else 2 * w
  load (repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1)) fun meo =>
  load (repeatBitsBin 20 128 (cc + 1) 1) fun o128 =>
  loadPairList (mkSpreadMasks 17 sw 128) fun sm =>
  loadPairList (mkFastMasks (tierD tk) 128) fun fm =>
    momentPipeWith tk w nc mLow meo o128 sm fm x1 x2 x3 x4 x5 x6 x7
def mpPL (tk w x1 x3 x5 x7 : ℕ) : ℕ :=
  let cc := tierCC tk; let st := tierStride tk
  let nc := (cc + 131071) / 131072; let sw := if st = 1 then w else 2 * w
  let Q := tierJ0 tk + 1; let o := tierO tk
  load x1 fun x1 => load x3 fun x3 => load x5 fun x5 => load x7 fun x7 =>
  load (repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1)) fun meo =>
  load (repeatBitsBin 20 128 (cc + 1) 1) fun o128 =>
  loadPairList (mkSpreadMasks 17 sw 128) fun sm =>
  loadPairList (mkFastMasks (tierD tk) 128) fun fm =>
  load (420 * lowOf4With w mLow (1 * o) (Q - 1 - 1 * o) 0 x1 +
         140 * lowOf4With w mLow (3 * o) (Q - 3 - 3 * o) 0 x3 +
          84 * lowOf4With w mLow (5 * o) (Q - 5 - 5 * o) 0 x5 +
          60 * lowOf4With w mLow (7 * o) (Q - 7 - 7 * o) 0 x7) fun lowPL =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 1) (1 * o) 0 x1) fun pL1 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 3) (3 * o) 0 x3) fun pL3 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 5) (5 * o) 0 x5) fun pL5 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 7) (7 * o) 0 x7) fun pL7 =>
    comb4SWith st cc o128 fm lowPL 420 140 84 60 pL1 pL3 pL5 pL7
def mpNL (tk w x2 x4 x6 : ℕ) : ℕ :=
  let cc := tierCC tk; let st := tierStride tk
  let nc := (cc + 131071) / 131072; let sw := if st = 1 then w else 2 * w
  let Q := tierJ0 tk + 1; let o := tierO tk
  load x2 fun x2 => load x4 fun x4 => load x6 fun x6 =>
  load (repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1)) fun meo =>
  load (repeatBitsBin 20 128 (cc + 1) 1) fun o128 =>
  loadPairList (mkSpreadMasks 17 sw 128) fun sm =>
  loadPairList (mkFastMasks (tierD tk) 128) fun fm =>
  load (210 * lowOf4With w mLow (2 * o) (Q - 2 * o) 2 x2 +
         105 * lowOf4With w mLow (4 * o) (Q - 4 * o) 4 x4 +
          70 * lowOf4With w mLow (6 * o) (Q - 6 * o) 6 x6) fun lowNL =>
  loadPair (pipeStepWith st w cc nc meo sm Q (2 * o) 2 x2) fun nL2 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (4 * o) 4 x4) fun nL4 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (6 * o) 6 x6) fun nL6 =>
    comb3SWith st cc o128 fm lowNL 210 105 70 nL2 nL4 nL6
def mpPH (tk w x1 x3 x5 x7 : ℕ) : ℕ :=
  let cc := tierCC tk; let st := tierStride tk
  let nc := (cc + 131071) / 131072; let sw := if st = 1 then w else 2 * w
  let Q := tierJ0 tk + 1; let o := tierO tk
  load x1 fun x1 => load x3 fun x3 => load x5 fun x5 => load x7 fun x7 =>
  load (repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1)) fun meo =>
  load (repeatBitsBin 20 128 (cc + 1) 1) fun o128 =>
  loadPairList (mkSpreadMasks 17 sw 128) fun sm =>
  loadPairList (mkFastMasks (tierD tk) 128) fun fm =>
  load (420 * lowOf4With w mLow (1 * o) (Q - 1 * o) 1 x1 +
         140 * lowOf4With w mLow (3 * o) (Q - 3 * o) 3 x3 +
          84 * lowOf4With w mLow (5 * o) (Q - 5 * o) 5 x5 +
          60 * lowOf4With w mLow (7 * o) (Q - 7 * o) 7 x7) fun lowPH =>
  loadPair (pipeStepWith st w cc nc meo sm Q (1 * o) 1 x1) fun pH1 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (3 * o) 3 x3) fun pH3 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (5 * o) 5 x5) fun pH5 =>
  loadPair (pipeStepWith st w cc nc meo sm Q (7 * o) 7 x7) fun pH7 =>
    comb4SWith st cc o128 fm lowPH 420 140 84 60 pH1 pH3 pH5 pH7
def mpNH (tk w x2 x4 x6 : ℕ) : ℕ :=
  let cc := tierCC tk; let st := tierStride tk
  let nc := (cc + 131071) / 131072; let sw := if st = 1 then w else 2 * w
  let Q := tierJ0 tk + 1; let o := tierO tk
  load x2 fun x2 => load x4 fun x4 => load x6 fun x6 =>
  load (repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1)) fun meo =>
  load (repeatBitsBin 20 128 (cc + 1) 1) fun o128 =>
  loadPairList (mkSpreadMasks 17 sw 128) fun sm =>
  loadPairList (mkFastMasks (tierD tk) 128) fun fm =>
  load (210 * lowOf4With w mLow (2 * o) (Q - 2 - 2 * o) 0 x2 +
         105 * lowOf4With w mLow (4 * o) (Q - 4 - 4 * o) 0 x4 +
          70 * lowOf4With w mLow (6 * o) (Q - 6 - 6 * o) 0 x6) fun lowNH =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 2) (2 * o) 0 x2) fun nH2 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 4) (4 * o) 0 x4) fun nH4 =>
  loadPair (pipeStepWith st w cc nc meo sm (Q - 6) (6 * o) 0 x6) fun nH6 =>
    comb3SWith st cc o128 fm lowNH 210 105 70 nH2 nH4 nH6
theorem mp4_eq (tk w x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    (mpPL tk w x1 x3 x5 x7, mpNL tk w x2 x4 x6, mpPH tk w x1 x3 x5 x7, mpNH tk w x2 x4 x6) =
      momentPipe tk w x1 x2 x3 x4 x5 x6 x7 := by
  unfold mpPL mpNL mpPH mpNH momentPipe momentPipeWith
  simp only [load_eq, loadPair_eq, loadPairList_eq]
private theorem pipeStepWith_spec {tk w : ℕ} (htk : tk < 4) (hw : 2 ≤ w) (hw2 : 2 * w < 128)
    (Q base e x : ℕ) :
    let st := tierStride tk; let cc := tierCC tk; let nc := (cc + 131071) / 131072
    let sw := if st = 1 then w else 2 * w
    let meo := repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1)
    let sm := mkSpreadMasks 17 sw 128
    ∃ Y C : ℕ → ℕ,
      pipeStepWith st w cc nc meo sm Q base e x = (packed 128 cc Y, packed 128 cc C) ∧
      (∀ b < cc, C b ≤ if st = 1 then zl w (Q - base) (base - Q) x b
                       else cnt2 (zl w (Q - base) (base - Q) x) b) ∧
      (∀ i ≤ cc,
        (∑ t ∈ range (Q - base), (base + e + t) * lane w t x) +
          total (fun b => Y b + st * (b * C b)) i =
        ∑ b ∈ range (Q + st * i), (b + e) * Fx w base x b) := by
  intro st cc nc sw meo sm
  have hcc20 : tierCC tk < 2 ^ 20 := by interval_cases tk <;> decide
  have hst : tierStride tk = 1 ∨ tierStride tk = 2 := by interval_cases tk <;> decide
  have hspTree : ∀ w1 (f : ℕ → ℕ), 0 < w1 → w1 < 128 → Fits w1 cc f →
      spreadTreeL 17 w1 128 (mkSpreadMasks 17 w1 128) nc nc (packed w1 cc f) = packed 128 cc f := fun w1 f hw1 hlt hfit => by
    have hbd : cc ≤ 2 ^ 17 * nc := by
      have hdm := Nat.div_add_mod (cc + 131071) 131072
      have hlt' := Nat.mod_lt (cc + 131071) (by decide : 0 < 131072)
      have : (2 : ℕ) ^ 17 = 131072 := by decide
      dsimp only [nc]; omega
    exact spreadTreeL_eq 17 hw1 (le_of_lt hlt) nc nc cc f le_rfl hbd hfit
  have hsl : ∀ m, streamLenF w m (Q - base) (base - Q) x = packed w m (zl w (Q - base) (base - Q) x) := fun m => by
    unfold streamLenF
    rw [load_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
    exact streamLen_eq (by omega) m _ _ x
  rcases hst with h1 | h2
  · refine ⟨fun b => (Q + e) * zl w (Q - base) (base - Q) x b, zl w (Q - base) (base - Q) x, ?_,
      fun _ _ => by simp [st, h1], fun i _ => ?_⟩
    · unfold pipeStepWith
      rw [ite_eq_left h1, load_eq, load_eq, hsl cc]
      have hsm : sm = mkSpreadMasks 17 w 128 := by simp [sm, sw, st, h1]
      rw [hsm, hspTree w _ (by omega) (by omega) (fun b _ => zl_lt w _ _ x b), scale_pack]
    · dsimp only [st]; rw [h1, ← block_moment1, stream_moment_split]
  · let g := zl w (Q - base) (base - Q) x
    have hfg : Fits w (2 * cc) g := fun p _ => zl_lt w _ _ x p
    have hmeo : meo = mask (2 * w) cc w := by
      have hlt : (1 <<< w) - 1 < 2 ^ (2 * w) := by
        rw [Nat.one_shiftLeft]
        have hle : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
        have := Nat.two_pow_pos w; omega
      dsimp only [meo]
      rw [repeatBitsBin_eq 20 (2 * w) cc _ (by omega) hlt hcc20, mask_eq (2 * w) cc w (by omega), Nat.one_shiftLeft]
    have hev : packed w (2 * cc) g &&& meo = packed (2 * w) cc (fun b => g (2 * b)) := by
      rw [hmeo]; simpa [evens, Cyclo43.Words.slice] using evens_eq (by omega) g hfg
    have hod : (packed w (2 * cc) g >>> w) &&& meo = packed (2 * w) cc (fun b => g (2 * b + 1)) := by
      rw [hmeo]; simpa [odds, Cyclo43.Words.slice] using odds_eq (by omega) g hfg
    have h2w : 2 * 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [show 2 * 2 ^ w = 2 ^ (w + 1) by rw [pow_succ']]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have fsum : Fits (2 * w) cc (cnt2 g) := fun b _ => by
      have a := zl_lt w (Q - base) (base - Q) x (2 * b)
      have c := zl_lt w (Q - base) (base - Q) x (2 * b + 1); unfold cnt2 g; omega
    have fod : Fits (2 * w) cc (delta2 g) := fun b _ =>
      (zl_lt w (Q - base) (base - Q) x (2 * b + 1)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨fun b => (Q + e) * cnt2 g b + delta2 g b, cnt2 g, ?_, fun _ _ => by simp [st, h2, g], fun i _ => ?_⟩
    · unfold pipeStepWith
      have hne : ¬ st = 1 := by dsimp only [st]; omega
      rw [ite_eq_right hne, load_eq, load_eq, load_eq, load_eq, load_eq, hsl (2 * cc)]
      change ((Q + e) * spreadTreeL 17 (2 * w) 128 sm nc nc ((packed w (2 * cc) g &&& meo) + ((packed w (2 * cc) g >>> w) &&& meo)) +
        spreadTreeL 17 (2 * w) 128 sm nc nc ((packed w (2 * cc) g >>> w) &&& meo),
        spreadTreeL 17 (2 * w) 128 sm nc nc ((packed w (2 * cc) g &&& meo) + ((packed w (2 * cc) g >>> w) &&& meo))) = _
      have hsm : sm = mkSpreadMasks 17 (2 * w) 128 := by simp [sm, sw, st, h2]
      rw [hev, hod, pack_add, hsm, hspTree (2 * w) (fun i => g (2 * i) + g (2 * i + 1)) (by omega) hw2 fsum,
        hspTree (2 * w) (fun b => g (2 * b + 1)) (by omega) hw2 fod, scale_pack, pack_add]
      rfl
    · dsimp only [st]; rw [h2, ← block_moment2, stream_moment_split]
theorem momentPipeWith_eq {tk w : ℕ} (htk : tk < 4) (hw17 : 17 ≤ w) (hw2 : 2 * w < 128)
    (x1 x2 x3 x4 x5 x6 x7 : ℕ) (F : ℕ → ℕ → ℕ)
    (hcap : ∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk, F k b < 2 ^ tierW tk)
    (hzero : ∀ k, 1 ≤ k → k ≤ 7 → ∀ b < k * tierO tk, F k b = 0)
    (hlane : ∀ k, 1 ≤ k → k ≤ 7 → ∀ t < tierLenK tk k,
      lane w t (match k with | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7) =
        F k (k * tierO tk + t)) :
    let cc := tierCC tk; let nc := (cc + 131071) / 131072
    let sw := if tierStride tk = 1 then w else 2 * w
    let J := fun i => tierJ0 tk + tierStride tk * i
    let loF := fun k i => ∑ b ∈ range (J i + 1 - k), b * F k b
    let hiF := fun k i => ∑ b ∈ range (J i + 1), (b + k) * F k b
    let pLF := fun i => 420 * loF 1 i + 140 * loF 3 i + 84 * loF 5 i + 60 * loF 7 i
    let nLF := fun i => 210 * hiF 2 i + 105 * hiF 4 i + 70 * hiF 6 i
    let pHF := fun i => 420 * hiF 1 i + 140 * hiF 3 i + 84 * hiF 5 i + 60 * hiF 7 i
    let nHF := fun i => 210 * loF 2 i + 105 * loF 4 i + 70 * loF 6 i
    momentPipeWith tk w nc (repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1))
      (repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1)) (repeatBitsBin 20 128 (cc + 1) 1)
      (mkSpreadMasks 17 sw 128) (mkFastMasks (tierD tk) 128) x1 x2 x3 x4 x5 x6 x7 =
      (packed 128 (tierNC tk) pLF, packed 128 (tierNC tk) nLF,
       packed 128 (tierNC tk) pHF, packed 128 (tierNC tk) nHF) ∧
    (∀ i < tierNC tk, pLF i ≤ orbitCap tk ∧ nLF i ≤ orbitCap tk ∧
                      pHF i ≤ orbitCap tk ∧ nHF i ≤ orbitCap tk) := by
  intro cc nc sw J loF hiF pLF nLF pHF nHF
  have htop : tierJ0 tk + tierStride tk * tierCC tk = tierTopBin tk := by interval_cases tk <;> decide
  have hD : tierCC tk ≤ 2 ^ tierD tk := by interval_cases tk <;> decide
  have hcc20 : tierCC tk + 1 < 2 ^ 20 := by interval_cases tk <;> decide
  have hL24 : tierLowL tk < 2 ^ 24 := by interval_cases tk <;> decide
  have hQge : 7 ≤ tierJ0 tk + 1 := by interval_cases tk <;> decide
  have hcap_lt128 : orbitCap tk < 2 ^ 128 - 1 := by interval_cases tk <;> decide
  have h2w_lt : 2 ^ tierW tk < 2 ^ 30 := Nat.pow_lt_pow_right (by decide) (by interval_cases tk <;> decide)
  have hst_le2 : tierStride tk = 1 ∨ tierStride tk = 2 := by interval_cases tk <;> decide
  have hcut : ∀ k, 1 ≤ k → k ≤ 7 → tierJ0 tk + 1 - k * tierO tk ≤ 4 * tierLowL tk := fun k hk1 hk7 => by
    have h1 : tierJ0 tk + 1 - tierO tk ≤ 4 * tierLowL tk := by interval_cases tk <;> decide
    have h2 : tierO tk ≤ k * tierO tk := Nat.le_mul_of_pos_left _ (by omega); omega
  let xv := fun k => match k with | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7
  have hFx_eq : ∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk, Fx w (k * tierO tk) (xv k) b = F k b :=
    fun k hk1 hk7 b hb => by
      unfold Fx; by_cases hge : k * tierO tk ≤ b
      · rw [ite_eq_left hge, hlane k hk1 hk7 _ (by unfold tierLenK; omega), Nat.add_sub_cancel' hge]
      · rw [ite_eq_right hge, (hzero k hk1 hk7 b (by omega)).symm]
  have hbd_sum : ∀ k, 1 ≤ k → k ≤ 7 → ∀ M ≤ tierTopBin tk + 1, ∀ e ≤ 7,
      ∑ b ∈ range M, (b + e) * F k b ≤ (tierTopBin tk + 8) * (tierTopBin tk + 8) * (1 <<< tierW tk) := fun k hk1 hk7 M hM e he => by
    calc ∑ b ∈ range M, (b + e) * F k b
        ≤ ∑ _b ∈ range M, (tierTopBin tk + 8) * (1 <<< tierW tk) := Finset.sum_le_sum fun b hb => by
          rw [Nat.one_shiftLeft]; exact Nat.mul_le_mul (by have := mem_range.mp hb; omega) (hcap k hk1 hk7 b (by have := mem_range.mp hb; omega)).le
      _ = M * ((tierTopBin tk + 8) * (1 <<< tierW tk)) := by simp
      _ ≤ (tierTopBin tk + 8) * ((tierTopBin tk + 8) * (1 <<< tierW tk)) := Nat.mul_le_mul_right _ (by omega)
      _ = (tierTopBin tk + 8) * (tierTopBin tk + 8) * (1 <<< tierW tk) := by ring
  have hcap_all : ∀ i < tierNC tk, pLF i ≤ orbitCap tk ∧ nLF i ≤ orbitCap tk ∧
      pHF i ≤ orbitCap tk ∧ nHF i ≤ orbitCap tk := fun i hi => by
    have hJi : J i ≤ tierTopBin tk := by
      have := Nat.mul_le_mul_left (tierStride tk) (show i ≤ tierCC tk by unfold tierNC at hi; omega); dsimp only [J]; omega
    have b1 := hbd_sum 1 (by decide) (by decide) (J i + 1 - 1) (by omega) 0 (by decide)
    have b3 := hbd_sum 3 (by decide) (by decide) (J i + 1 - 3) (by omega) 0 (by decide)
    have b5 := hbd_sum 5 (by decide) (by decide) (J i + 1 - 5) (by omega) 0 (by decide)
    have b7 := hbd_sum 7 (by decide) (by decide) (J i + 1 - 7) (by omega) 0 (by decide)
    have h1 := hbd_sum 1 (by decide) (by decide) (J i + 1) (by omega) 1 (by decide)
    have h3 := hbd_sum 3 (by decide) (by decide) (J i + 1) (by omega) 3 (by decide)
    have h5 := hbd_sum 5 (by decide) (by decide) (J i + 1) (by omega) 5 (by decide)
    have h7 := hbd_sum 7 (by decide) (by decide) (J i + 1) (by omega) 7 (by decide)
    have h2 := hbd_sum 2 (by decide) (by decide) (J i + 1) (by omega) 2 (by decide)
    have h4 := hbd_sum 4 (by decide) (by decide) (J i + 1) (by omega) 4 (by decide)
    have h6 := hbd_sum 6 (by decide) (by decide) (J i + 1) (by omega) 6 (by decide)
    have l2 := hbd_sum 2 (by decide) (by decide) (J i + 1 - 2) (by omega) 0 (by decide)
    have l4 := hbd_sum 4 (by decide) (by decide) (J i + 1 - 4) (by omega) 0 (by decide)
    have l6 := hbd_sum 6 (by decide) (by decide) (J i + 1 - 6) (by omega) 0 (by decide)
    simp only [Nat.add_zero] at b1 b3 b5 b7 l2 l4 l6
    have horb : orbitCap tk = 704 * ((tierTopBin tk + 8) * (tierTopBin tk + 8) * (1 <<< tierW tk)) := by unfold orbitCap; ring
    rw [horb]; dsimp only [pLF, nLF, pHF, nHF, loF, hiF]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have ho128 : repeatBitsBin 20 128 (cc + 1) 1 = ones 128 (cc + 1) := by
    rw [repeatBitsBin_eq 20 128 (cc + 1) 1 (by decide) (by decide) hcc20, ones_eq 128 (cc + 1) (by decide)]
  have hstep_comb4 : ∀ k1 k2 k3 k4 Q1 Q2 Q3 Q4 e1 e2 e3 e4 a1 a2 a3 a4,
      1 ≤ k1 → k1 ≤ 7 → 1 ≤ k2 → k2 ≤ 7 → 1 ≤ k3 → k3 ≤ 7 → 1 ≤ k4 → k4 ≤ 7 →
      Q1 ≤ tierJ0 tk + 1 → Q2 ≤ tierJ0 tk + 1 → Q3 ≤ tierJ0 tk + 1 → Q4 ≤ tierJ0 tk + 1 →
      e1 ≤ 7 → e2 ≤ 7 → e3 ≤ 7 → e4 ≤ 7 → a1 + a2 + a3 + a4 ≤ 704 →
      let mLow := repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1)
      let meo := repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1)
      let sm := mkSpreadMasks 17 sw 128
      let low := a1 * lowOf4With w mLow (k1 * tierO tk) (Q1 - k1 * tierO tk) e1 (xv k1) +
                 a2 * lowOf4With w mLow (k2 * tierO tk) (Q2 - k2 * tierO tk) e2 (xv k2) +
                 a3 * lowOf4With w mLow (k3 * tierO tk) (Q3 - k3 * tierO tk) e3 (xv k3) +
                 a4 * lowOf4With w mLow (k4 * tierO tk) (Q4 - k4 * tierO tk) e4 (xv k4)
      comb4SWith (tierStride tk) cc (repeatBitsBin 20 128 (cc + 1) 1) (mkFastMasks (tierD tk) 128) low a1 a2 a3 a4
        (pipeStepWith (tierStride tk) w cc nc meo sm Q1 (k1 * tierO tk) e1 (xv k1))
        (pipeStepWith (tierStride tk) w cc nc meo sm Q2 (k2 * tierO tk) e2 (xv k2))
        (pipeStepWith (tierStride tk) w cc nc meo sm Q3 (k3 * tierO tk) e3 (xv k3))
        (pipeStepWith (tierStride tk) w cc nc meo sm Q4 (k4 * tierO tk) e4 (xv k4)) =
      packed 128 (tierNC tk) (fun i =>
        a1 * (∑ b ∈ range (Q1 + tierStride tk * i), (b + e1) * F k1 b) +
        a2 * (∑ b ∈ range (Q2 + tierStride tk * i), (b + e2) * F k2 b) +
        a3 * (∑ b ∈ range (Q3 + tierStride tk * i), (b + e3) * F k3 b) +
        a4 * (∑ b ∈ range (Q4 + tierStride tk * i), (b + e4) * F k4 b)) := by
    intro k1 k2 k3 k4 Q1 Q2 Q3 Q4 e1 e2 e3 e4 a1 a2 a3 a4
      hk1a hk1b hk2a hk2b hk3a hk3b hk4a hk4b hQ1 hQ2 hQ3 hQ4 he1 he2 he3 he4 hasum mLow meo sm low
    obtain ⟨Y1, C1, hp1, hc1, hs1⟩ := pipeStepWith_spec htk (by omega) hw2 Q1 (k1 * tierO tk) e1 (xv k1)
    obtain ⟨Y2, C2, hp2, hc2, hs2⟩ := pipeStepWith_spec htk (by omega) hw2 Q2 (k2 * tierO tk) e2 (xv k2)
    obtain ⟨Y3, C3, hp3, hc3, hs3⟩ := pipeStepWith_spec htk (by omega) hw2 Q3 (k3 * tierO tk) e3 (xv k3)
    obtain ⟨Y4, C4, hp4, hc4, hs4⟩ := pipeStepWith_spec htk (by omega) hw2 Q4 (k4 * tierO tk) e4 (xv k4)
    have hClt : ∀ k Q (C : ℕ → ℕ), 1 ≤ k → k ≤ 7 → Q ≤ tierJ0 tk + 1 →
        (∀ b < tierCC tk, C b ≤ if tierStride tk = 1 then zl w (Q - k * tierO tk) (k * tierO tk - Q) (xv k) b
                         else cnt2 (zl w (Q - k * tierO tk) (k * tierO tk - Q) (xv k)) b) →
        ∀ b < tierCC tk, C b < 2 * 2 ^ 30 := fun k Q C hk1 hk7 hQ hCb b hb => by
      have hzl : ∀ p < tierStride tk * tierCC tk, zl w (Q - k * tierO tk) (k * tierO tk - Q) (xv k) p < 2 ^ 30 := fun p hp => by
        rw [zl_eq_Fx, hFx_eq k hk1 hk7 (Q + p) (by omega)]; exact (hcap k hk1 hk7 _ (by omega)).trans h2w_lt
      have hle := hCb b hb
      rcases hst_le2 with hst1 | hst2
      · simp only [hst1, ite_true] at hle; have := hzl b (by rw [hst1, Nat.one_mul]; omega); omega
      · rw [ite_eq_right (by omega)] at hle; unfold cnt2 at hle
        have := hzl (2 * b) (by rw [hst2]; omega); have := hzl (2 * b + 1) (by rw [hst2]; omega); omega
    have hfc : Fits 128 cc (fun b => a1 * C1 b + a2 * C2 b + a3 * C3 b + a4 * C4 b) := fun b hb => by
      have c1 := (hClt k1 Q1 C1 hk1a hk1b hQ1 hc1 b hb).le; have c2 := (hClt k2 Q2 C2 hk2a hk2b hQ2 hc2 b hb).le
      have c3 := (hClt k3 Q3 C3 hk3a hk3b hQ3 hc3 b hb).le; have c4 := (hClt k4 Q4 C4 hk4a hk4b hQ4 hc4 b hb).le
      have hbd : 704 * (2 * 2 ^ 30) < 2 ^ 128 := by decide
      calc a1 * C1 b + a2 * C2 b + a3 * C3 b + a4 * C4 b
          ≤ a1 * (2 * 2 ^ 30) + a2 * (2 * 2 ^ 30) + a3 * (2 * 2 ^ 30) + a4 * (2 * 2 ^ 30) := by
            have := Nat.mul_le_mul_left a1 c1; have := Nat.mul_le_mul_left a2 c2
            have := Nat.mul_le_mul_left a3 c3; have := Nat.mul_le_mul_left a4 c4; omega
        _ = (a1 + a2 + a3 + a4) * (2 * 2 ^ 30) := by ring
        _ ≤ 704 * (2 * 2 ^ 30) := Nat.mul_le_mul_right _ hasum
        _ < 2 ^ 128 := hbd
    have hlow_eq : low =
        a1 * (∑ t ∈ range (Q1 - k1 * tierO tk), (k1 * tierO tk + e1 + t) * lane w t (xv k1)) +
        a2 * (∑ t ∈ range (Q2 - k2 * tierO tk), (k2 * tierO tk + e2 + t) * lane w t (xv k2)) +
        a3 * (∑ t ∈ range (Q3 - k3 * tierO tk), (k3 * tierO tk + e3 + t) * lane w t (xv k3)) +
        a4 * (∑ t ∈ range (Q4 - k4 * tierO tk), (k4 * tierO tk + e4 + t) * lane w t (xv k4)) := by
      dsimp only [low]
      rw [lowOf4With_eq hw17 hL24 _ _ _ _ ((Nat.sub_le_sub_right hQ1 _).trans (hcut k1 hk1a hk1b)),
        lowOf4With_eq hw17 hL24 _ _ _ _ ((Nat.sub_le_sub_right hQ2 _).trans (hcut k2 hk2a hk2b)),
        lowOf4With_eq hw17 hL24 _ _ _ _ ((Nat.sub_le_sub_right hQ3 _).trans (hcut k3 hk3a hk3b)),
        lowOf4With_eq hw17 hL24 _ _ _ _ ((Nat.sub_le_sub_right hQ4 _).trans (hcut k4 hk4a hk4b))]
    have htotF : ∀ k Q e (Y C : ℕ → ℕ), 1 ≤ k → k ≤ 7 → Q ≤ tierJ0 tk + 1 →
        (∀ i ≤ tierCC tk, (∑ t ∈ range (Q - k * tierO tk), (k * tierO tk + e + t) * lane w t (xv k)) +
          total (fun b => Y b + tierStride tk * (b * C b)) i = ∑ b ∈ range (Q + tierStride tk * i), (b + e) * Fx w (k * tierO tk) (xv k) b) →
        ∀ i ≤ tierCC tk, (∑ t ∈ range (Q - k * tierO tk), (k * tierO tk + e + t) * lane w t (xv k)) +
          total (fun b => Y b + tierStride tk * (b * C b)) i = ∑ b ∈ range (Q + tierStride tk * i), (b + e) * F k b :=
      fun k Q e Y C hk1 hk7 hQ hs i hi => by
        rw [hs i hi]; refine Finset.sum_congr rfl fun b hb => ?_
        have := Nat.mul_le_mul_left (tierStride tk) hi
        rw [hFx_eq k hk1 hk7 b (by have := mem_range.mp hb; omega)]
    have hsmall : total (fun b => (a1 * Y1 b + a2 * Y2 b + a3 * Y3 b + a4 * Y4 b) +
        tierStride tk * (b * (a1 * C1 b + a2 * C2 b + a3 * C3 b + a4 * C4 b))) cc < 2 ^ 128 - 1 := by
      have hcongr : total (fun b => (a1 * Y1 b + a2 * Y2 b + a3 * Y3 b + a4 * Y4 b) +
          tierStride tk * (b * (a1 * C1 b + a2 * C2 b + a3 * C3 b + a4 * C4 b))) cc =
          a1 * total (fun b => Y1 b + tierStride tk * (b * C1 b)) cc +
          a2 * total (fun b => Y2 b + tierStride tk * (b * C2 b)) cc +
          a3 * total (fun b => Y3 b + tierStride tk * (b * C3 b)) cc +
          a4 * total (fun b => Y4 b + tierStride tk * (b * C4 b)) cc := by
        simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hcongr]
      have t1 := htotF k1 Q1 e1 Y1 C1 hk1a hk1b hQ1 hs1 (tierCC tk) le_rfl
      have t2 := htotF k2 Q2 e2 Y2 C2 hk2a hk2b hQ2 hs2 (tierCC tk) le_rfl
      have t3 := htotF k3 Q3 e3 Y3 C3 hk3a hk3b hQ3 hs3 (tierCC tk) le_rfl
      have t4 := htotF k4 Q4 e4 Y4 C4 hk4a hk4b hQ4 hs4 (tierCC tk) le_rfl
      have b1 := hbd_sum k1 hk1a hk1b (Q1 + tierStride tk * tierCC tk) (by omega) e1 he1
      have b2 := hbd_sum k2 hk2a hk2b (Q2 + tierStride tk * tierCC tk) (by omega) e2 he2
      have b3 := hbd_sum k3 hk3a hk3b (Q3 + tierStride tk * tierCC tk) (by omega) e3 he3
      have b4 := hbd_sum k4 hk4a hk4b (Q4 + tierStride tk * tierCC tk) (by omega) e4 he4
      let M := (tierTopBin tk + 8) * (tierTopBin tk + 8) * (1 <<< tierW tk)
      have m1 : total (fun b => Y1 b + tierStride tk * (b * C1 b)) cc ≤ M := by dsimp only [cc]; omega
      have m2 : total (fun b => Y2 b + tierStride tk * (b * C2 b)) cc ≤ M := by dsimp only [cc]; omega
      have m3 : total (fun b => Y3 b + tierStride tk * (b * C3 b)) cc ≤ M := by dsimp only [cc]; omega
      have m4 : total (fun b => Y4 b + tierStride tk * (b * C4 b)) cc ≤ M := by dsimp only [cc]; omega
      have hsum_le : a1 * total (fun b => Y1 b + tierStride tk * (b * C1 b)) cc +
          a2 * total (fun b => Y2 b + tierStride tk * (b * C2 b)) cc +
          a3 * total (fun b => Y3 b + tierStride tk * (b * C3 b)) cc +
          a4 * total (fun b => Y4 b + tierStride tk * (b * C4 b)) cc ≤ orbitCap tk := by
        calc _ ≤ a1 * M + a2 * M + a3 * M + a4 * M := by
                have := Nat.mul_le_mul_left a1 m1; have := Nat.mul_le_mul_left a2 m2
                have := Nat.mul_le_mul_left a3 m3; have := Nat.mul_le_mul_left a4 m4; omega
          _ = (a1 + a2 + a3 + a4) * M := by ring
          _ ≤ 704 * M := Nat.mul_le_mul_right M hasum
          _ = orbitCap tk := by unfold orbitCap; dsimp only [M]; ring
      exact hsum_le.trans_lt hcap_lt128
    unfold comb4SWith combineSWith
    rw [load_eq, load_eq, load_eq, load_eq, fastWith_eq (tierD tk) 128 _ (by decide), prefixWF_eq, ho128, hp1, hp2, hp3, hp4]
    change comb4S (tierStride tk) 128 cc (tierD tk) low a1 a2 a3 a4 _ _ _ _ = _
    rw [comb4S_eq (by decide) hD low a1 a2 a3 a4 Y1 Y2 Y3 Y4 C1 C2 C3 C4 hfc hsmall]
    refine pack_congr 128 (tierNC tk) fun i hi => ?_
    have hi' : i ≤ cc := by unfold tierNC at hi; omega
    have h1 := htotF k1 Q1 e1 Y1 C1 hk1a hk1b hQ1 hs1 i hi'
    have h2 := htotF k2 Q2 e2 Y2 C2 hk2a hk2b hQ2 hs2 i hi'
    have h3 := htotF k3 Q3 e3 Y3 C3 hk3a hk3b hQ3 hs3 i hi'
    have h4 := htotF k4 Q4 e4 Y4 C4 hk4a hk4b hQ4 hs4 i hi'
    rw [hlow_eq, ← h1, ← h2, ← h3, ← h4]; ring
  have hstep_comb3 : ∀ k1 k2 k3 Q1 Q2 Q3 e1 e2 e3 a1 a2 a3,
      1 ≤ k1 → k1 ≤ 7 → 1 ≤ k2 → k2 ≤ 7 → 1 ≤ k3 → k3 ≤ 7 →
      Q1 ≤ tierJ0 tk + 1 → Q2 ≤ tierJ0 tk + 1 → Q3 ≤ tierJ0 tk + 1 →
      e1 ≤ 7 → e2 ≤ 7 → e3 ≤ 7 → a1 + a2 + a3 ≤ 704 →
      let mLow := repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1)
      let meo := repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1)
      let sm := mkSpreadMasks 17 sw 128
      let low := a1 * lowOf4With w mLow (k1 * tierO tk) (Q1 - k1 * tierO tk) e1 (xv k1) +
                 a2 * lowOf4With w mLow (k2 * tierO tk) (Q2 - k2 * tierO tk) e2 (xv k2) +
                 a3 * lowOf4With w mLow (k3 * tierO tk) (Q3 - k3 * tierO tk) e3 (xv k3)
      comb3SWith (tierStride tk) cc (repeatBitsBin 20 128 (cc + 1) 1) (mkFastMasks (tierD tk) 128) low a1 a2 a3
        (pipeStepWith (tierStride tk) w cc nc meo sm Q1 (k1 * tierO tk) e1 (xv k1))
        (pipeStepWith (tierStride tk) w cc nc meo sm Q2 (k2 * tierO tk) e2 (xv k2))
        (pipeStepWith (tierStride tk) w cc nc meo sm Q3 (k3 * tierO tk) e3 (xv k3)) =
      packed 128 (tierNC tk) (fun i =>
        a1 * (∑ b ∈ range (Q1 + tierStride tk * i), (b + e1) * F k1 b) +
        a2 * (∑ b ∈ range (Q2 + tierStride tk * i), (b + e2) * F k2 b) +
        a3 * (∑ b ∈ range (Q3 + tierStride tk * i), (b + e3) * F k3 b)) := by
    intro k1 k2 k3 Q1 Q2 Q3 e1 e2 e3 a1 a2 a3 hk1a hk1b hk2a hk2b hk3a hk3b hQ1 hQ2 hQ3 he1 he2 he3 hasum
    have h4 := hstep_comb4 k1 k2 k3 1 Q1 Q2 Q3 (tierJ0 tk + 1) e1 e2 e3 0 a1 a2 a3 0
      hk1a hk1b hk2a hk2b hk3a hk3b (by decide) (by decide) hQ1 hQ2 hQ3 le_rfl he1 he2 he3 (by decide) (by omega)
    simpa only [comb4SWith, comb3SWith, Nat.zero_mul, Nat.add_zero] using h4
  refine ⟨?_, hcap_all⟩
  unfold momentPipeWith; simp only [load_eq, loadPair_eq]
  have hpL := hstep_comb4 1 3 5 7 (tierJ0 tk + 1 - 1) (tierJ0 tk + 1 - 3) (tierJ0 tk + 1 - 5) (tierJ0 tk + 1 - 7)
    0 0 0 0 420 140 84 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnL := hstep_comb3 2 4 6 (tierJ0 tk + 1) (tierJ0 tk + 1) (tierJ0 tk + 1)
    2 4 6 210 105 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    le_rfl le_rfl le_rfl (by decide) (by decide) (by decide) (by decide)
  have hpH := hstep_comb4 1 3 5 7 (tierJ0 tk + 1) (tierJ0 tk + 1) (tierJ0 tk + 1) (tierJ0 tk + 1)
    1 3 5 7 420 140 84 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    le_rfl le_rfl le_rfl le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnH := hstep_comb3 2 4 6 (tierJ0 tk + 1 - 2) (tierJ0 tk + 1 - 4) (tierJ0 tk + 1 - 6)
    0 0 0 210 105 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
  simp only [cc, xv] at hpL hnL hpH hnH
  dsimp only [cc]
  rw [hpL, hnL, hpH, hnH]
  refine Prod.ext (pack_congr 128 _ fun i _ => ?_) (Prod.ext (pack_congr 128 _ fun i _ => ?_)
    (Prod.ext (pack_congr 128 _ fun i _ => ?_) (pack_congr 128 _ fun i _ => ?_)))
  · dsimp only [pLF, loF, J]
    have e1 : tierJ0 tk + 1 - 1 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 1 := by omega
    have e3 : tierJ0 tk + 1 - 3 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 3 := by omega
    have e5 : tierJ0 tk + 1 - 5 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 5 := by omega
    have e7 : tierJ0 tk + 1 - 7 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 7 := by omega
    simp only [Nat.add_zero, e1, e3, e5, e7]
  · dsimp only [nLF, hiF, J]; simp only [show tierJ0 tk + 1 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 by omega]
  · dsimp only [pHF, hiF, J]; simp only [show tierJ0 tk + 1 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 by omega]
  · dsimp only [nHF, loF, J]
    have e2 : tierJ0 tk + 1 - 2 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 2 := by omega
    have e4 : tierJ0 tk + 1 - 4 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 4 := by omega
    have e6 : tierJ0 tk + 1 - 6 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 6 := by omega
    simp only [Nat.add_zero, e2, e4, e6]
theorem momentPipe_eq {tk w : ℕ} (htk : tk < 4) (hw17 : 17 ≤ w) (hw2 : 2 * w < 128)
    (x1 x2 x3 x4 x5 x6 x7 : ℕ) (F : ℕ → ℕ → ℕ)
    (hcap : ∀ k, 1 ≤ k → k ≤ 7 → ∀ b ≤ tierTopBin tk, F k b < 2 ^ tierW tk)
    (hzero : ∀ k, 1 ≤ k → k ≤ 7 → ∀ b < k * tierO tk, F k b = 0)
    (hlane : ∀ k, 1 ≤ k → k ≤ 7 → ∀ t < tierLenK tk k,
      lane w t (match k with | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7) =
        F k (k * tierO tk + t)) :
    let J := fun i => tierJ0 tk + tierStride tk * i
    let loF := fun k i => ∑ b ∈ range (J i + 1 - k), b * F k b
    let hiF := fun k i => ∑ b ∈ range (J i + 1), (b + k) * F k b
    let pLF := fun i => 420 * loF 1 i + 140 * loF 3 i + 84 * loF 5 i + 60 * loF 7 i
    let nLF := fun i => 210 * hiF 2 i + 105 * hiF 4 i + 70 * hiF 6 i
    let pHF := fun i => 420 * hiF 1 i + 140 * hiF 3 i + 84 * hiF 5 i + 60 * hiF 7 i
    let nHF := fun i => 210 * loF 2 i + 105 * loF 4 i + 70 * loF 6 i
    momentPipe tk w x1 x2 x3 x4 x5 x6 x7 =
      (packed 128 (tierNC tk) pLF, packed 128 (tierNC tk) nLF,
       packed 128 (tierNC tk) pHF, packed 128 (tierNC tk) nHF) ∧
    (∀ i < tierNC tk, pLF i ≤ orbitCap tk ∧ nLF i ≤ orbitCap tk ∧
                      pHF i ≤ orbitCap tk ∧ nHF i ≤ orbitCap tk) := by
  unfold momentPipe; simp only [load_eq, loadPairList_eq]
  exact momentPipeWith_eq htk hw17 hw2 x1 x2 x3 x4 x5 x6 x7 F hcap hzero hlane
def mkFastMasksL : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | d + 1, w => load (patMaskL (2 * w) w d) fun m => (w, m) :: mkFastMasksL d (2 * w)
private theorem mkFastMasksL_eq : ∀ d w, mkFastMasksL d w = mkFastMasks d w
  | 0, _ => rfl
  | d + 1, w => by unfold mkFastMasksL mkFastMasks; rw [load_eq, load_eq, patMaskL_eq, mkFastMasksL_eq]
def lowTailGo (w maskW base cutLo e x : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc =>
    load acc fun acc =>
      lowTailGo w maskW base cutLo e x j
        (acc + (base + e + (cutLo + j)) * ((x >>> (w * (cutLo + j))) &&& maskW))
private theorem lowTailGo_eq (w base cutLo e x : ℕ) :
    ∀ k acc, lowTailGo w ((1 <<< w) - 1) base cutLo e x k acc =
      acc + ∑ j ∈ range k, (base + e + (cutLo + j)) * lane w (cutLo + j) x
  | 0, acc => by simp [lowTailGo]
  | j + 1, acc => by
    unfold lowTailGo; rw [load_eq, lowTailGo_eq w base cutLo e x j, Finset.sum_range_succ]
    have hl : (x >>> (w * (cutLo + j))) &&& ((1 <<< w) - 1) = lane w (cutLo + j) x := by
      unfold lane; rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    rw [hl]; ring
private theorem low_reuse_eq {w L : ℕ} (hw : 17 ≤ w) (hL : L < 2 ^ 24)
    (base cutLo k e x : ℕ) (hc : cutLo + k ≤ 4 * L) :
    (base + e) * (lowSums4With w (repeatBits (4 * w) L ((1 <<< w) - 1)) cutLo x).1 +
      (lowSums4With w (repeatBits (4 * w) L ((1 <<< w) - 1)) cutLo x).2 +
      lowTailGo w ((1 <<< w) - 1) base cutLo e x k 0 =
    ∑ t ∈ range (cutLo + k), (base + e + t) * lane w t x := by
  have hm : repeatBits (4 * w) L ((1 <<< w) - 1) = repeatBitsBin 24 (4 * w) L ((1 <<< w) - 1) := by
    have hlt : (1 <<< w) - 1 < 2 ^ (4 * w) := by
      rw [Nat.one_shiftLeft]
      have h1 : 2 ^ w ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.two_pow_pos w; omega
    rw [repeatBits_packed (by omega), repeatBitsBin_eq 24 (4 * w) L _ (by omega) hlt hL]
  have h1 : (base + e) * (lowSums4With w (repeatBits (4 * w) L ((1 <<< w) - 1)) cutLo x).1 +
      (lowSums4With w (repeatBits (4 * w) L ((1 <<< w) - 1)) cutLo x).2 =
      ∑ t ∈ range cutLo, (base + e + t) * lane w t x := by
    have := lowOf4With_eq hw hL base cutLo e x (by omega)
    unfold lowOf4With at this; rw [loadPair_eq, ← hm] at this; exact this
  rw [h1, lowTailGo_eq, Nat.zero_add, Finset.sum_range_add]
def pairStream2 (w cc meo Q base x : ℕ) : ℕ × ℕ :=
  load (streamLenF w (2 * cc) (Q - base) (base - Q) x) fun z =>
  load (z &&& meo) fun ev =>
  load ((z >>> w) &&& meo) fun od => (ev + od, od)
def momentPipeFastWith (tk w nc mLow meo o128 : ℕ) (sm fm : List (ℕ × ℕ))
    (x1 x2 x3 x4 x5 x6 x7 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let cc := tierCC tk; let st := tierStride tk
  let Q := tierJ0 tk + 1; let o := tierO tk
  load ((1 <<< w) - 1) fun maskW =>
  loadPair (lowSums4With w mLow (Q - 1 - 1 * o) x1) fun ls1 =>
  loadPair (lowSums4With w mLow (Q - 3 - 3 * o) x3) fun ls3 =>
  loadPair (lowSums4With w mLow (Q - 5 - 5 * o) x5) fun ls5 =>
  loadPair (lowSums4With w mLow (Q - 7 - 7 * o) x7) fun ls7 =>
  loadPair (lowSums4With w mLow (Q - 2 - 2 * o) x2) fun ls2 =>
  loadPair (lowSums4With w mLow (Q - 4 - 4 * o) x4) fun ls4 =>
  loadPair (lowSums4With w mLow (Q - 6 - 6 * o) x6) fun ls6 =>
  load (420 * (1 * o * ls1.1 + ls1.2) + 140 * (3 * o * ls3.1 + ls3.2) +
         84 * (5 * o * ls5.1 + ls5.2) +  60 * (7 * o * ls7.1 + ls7.2)) fun lowPL =>
  load (210 * ((2 * o + 2) * ls2.1 + ls2.2 + lowTailGo w maskW (2 * o) (Q - 2 - 2 * o) 2 x2 2 0) +
        105 * ((4 * o + 4) * ls4.1 + ls4.2 + lowTailGo w maskW (4 * o) (Q - 4 - 4 * o) 4 x4 4 0) +
         70 * ((6 * o + 6) * ls6.1 + ls6.2 + lowTailGo w maskW (6 * o) (Q - 6 - 6 * o) 6 x6 6 0)) fun lowNL =>
  load (420 * ((1 * o + 1) * ls1.1 + ls1.2 + lowTailGo w maskW (1 * o) (Q - 1 - 1 * o) 1 x1 1 0) +
        140 * ((3 * o + 3) * ls3.1 + ls3.2 + lowTailGo w maskW (3 * o) (Q - 3 - 3 * o) 3 x3 3 0) +
         84 * ((5 * o + 5) * ls5.1 + ls5.2 + lowTailGo w maskW (5 * o) (Q - 5 - 5 * o) 5 x5 5 0) +
         60 * ((7 * o + 7) * ls7.1 + ls7.2 + lowTailGo w maskW (7 * o) (Q - 7 - 7 * o) 7 x7 7 0)) fun lowPH =>
  load (210 * (2 * o * ls2.1 + ls2.2) + 105 * (4 * o * ls4.1 + ls4.2) +
         70 * (6 * o * ls6.1 + ls6.2)) fun lowNH =>
  if st = 1 then
    let step1 (Q' base e x : ℕ) : ℕ × ℕ :=
      load (streamLenF w cc (Q' - base) (base - Q') x) fun z =>
      load (spreadTreeL 14 w 128 sm nc nc z) fun cw => ((Q' + e) * cw, cw)
    loadPair (step1 (Q - 1) (1 * o) 0 x1) fun pL1 =>
    loadPair (step1 (Q - 3) (3 * o) 0 x3) fun pL3 =>
    loadPair (step1 (Q - 5) (5 * o) 0 x5) fun pL5 =>
    loadPair (step1 (Q - 7) (7 * o) 0 x7) fun pL7 =>
    load (comb4SWith 1 cc o128 fm lowPL 420 140 84 60 pL1 pL3 pL5 pL7) fun pL =>
    loadPair (step1 Q (2 * o) 2 x2) fun nL2 =>
    loadPair (step1 Q (4 * o) 4 x4) fun nL4 =>
    loadPair (step1 Q (6 * o) 6 x6) fun nL6 =>
    load (comb3SWith 1 cc o128 fm lowNL 210 105 70 nL2 nL4 nL6) fun nL =>
    loadPair (step1 Q (1 * o) 1 x1) fun pH1 =>
    loadPair (step1 Q (3 * o) 3 x3) fun pH3 =>
    loadPair (step1 Q (5 * o) 5 x5) fun pH5 =>
    loadPair (step1 Q (7 * o) 7 x7) fun pH7 =>
    load (comb4SWith 1 cc o128 fm lowPH 420 140 84 60 pH1 pH3 pH5 pH7) fun pH =>
    loadPair (step1 (Q - 2) (2 * o) 0 x2) fun nH2 =>
    loadPair (step1 (Q - 4) (4 * o) 0 x4) fun nH4 =>
    loadPair (step1 (Q - 6) (6 * o) 0 x6) fun nH6 =>
    load (comb3SWith 1 cc o128 fm lowNH 210 105 70 nH2 nH4 nH6) fun nH =>
      (pL, nL, pH, nH)
  else
    loadPair (pairStream2 w cc meo (Q - 1) (1 * o) x1) fun s1 =>
    loadPair (pairStream2 w cc meo (Q - 3) (3 * o) x3) fun s3 =>
    loadPair (pairStream2 w cc meo (Q - 5) (5 * o) x5) fun s5 =>
    loadPair (pairStream2 w cc meo (Q - 7) (7 * o) x7) fun s7 =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (420 * s1.1 + 140 * s3.1 + 84 * s5.1 + 60 * s7.1)) fun cPL =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (2520 * s1.1 + 560 * s3.1 + 168 * s5.1 + 420 * s1.2 + 140 * s3.2 + 84 * s5.2 + 60 * s7.2)) fun rPL =>
    load (combineSWith 2 cc o128 fm lowPL ((Q - 7) * cPL + rPL) cPL) fun pL =>
    loadPair (pairStream2 w cc meo Q (2 * o) x2) fun t2 =>
    loadPair (pairStream2 w cc meo Q (4 * o) x4) fun t4 =>
    loadPair (pairStream2 w cc meo Q (6 * o) x6) fun t6 =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (210 * t2.1 + 105 * t4.1 + 70 * t6.1)) fun cNL =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (420 * (t2.1 + t4.1 + t6.1) + 210 * t2.2 + 105 * t4.2 + 70 * t6.2)) fun rNL =>
    load (combineSWith 2 cc o128 fm lowNL (Q * cNL + rNL) cNL) fun nL =>
    loadPair (pairStream2 w cc meo Q (1 * o) x1) fun h1 =>
    loadPair (pairStream2 w cc meo Q (3 * o) x3) fun h3 =>
    loadPair (pairStream2 w cc meo Q (5 * o) x5) fun h5 =>
    loadPair (pairStream2 w cc meo Q (7 * o) x7) fun h7 =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (420 * h1.1 + 140 * h3.1 + 84 * h5.1 + 60 * h7.1)) fun cPH =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (420 * (h1.1 + h3.1 + h5.1 + h7.1) + 420 * h1.2 + 140 * h3.2 + 84 * h5.2 + 60 * h7.2)) fun rPH =>
    load (combineSWith 2 cc o128 fm lowPH (Q * cPH + rPH) cPH) fun pH =>
    loadPair (pairStream2 w cc meo (Q - 2) (2 * o) x2) fun u2 =>
    loadPair (pairStream2 w cc meo (Q - 4) (4 * o) x4) fun u4 =>
    loadPair (pairStream2 w cc meo (Q - 6) (6 * o) x6) fun u6 =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (210 * u2.1 + 105 * u4.1 + 70 * u6.1)) fun cNH =>
    load (spreadTreeL 14 (2 * w) 128 sm nc nc (840 * u2.1 + 210 * u4.1 + 210 * u2.2 + 105 * u4.2 + 70 * u6.2)) fun rNH =>
    load (combineSWith 2 cc o128 fm lowNH ((Q - 6) * cNH + rNH) cNH) fun nH =>
      (pL, nL, pH, nH)
theorem momentPipeFastWith_eq_old {tk w : ℕ} (htk : tk < 4) (hw : 17 ≤ w) (hw2 : 2 * w < 128)
    (x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    let cc := tierCC tk; let sw := if tierStride tk = 1 then w else 2 * w
    let nc14 := (cc + 16383) / 16384; let nc17 := (cc + 131071) / 131072
    momentPipeFastWith tk w nc14
      (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1))
      (repeatBits (2 * w) cc ((1 <<< w) - 1))
      (repeatBits 128 (cc + 1) 1)
      (mkSpreadMasksL 14 sw 128) (mkFastMasksL (tierD tk) 128)
      x1 x2 x3 x4 x5 x6 x7 =
    momentPipeWith tk w nc17
      (repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1))
      (repeatBitsBin 20 (2 * w) cc ((1 <<< w) - 1))
      (repeatBitsBin 20 128 (cc + 1) 1)
      (mkSpreadMasks 17 sw 128) (mkFastMasks (tierD tk) 128)
      x1 x2 x3 x4 x5 x6 x7 := by
  intro cc sw nc14 nc17
  dsimp only [cc]
  have hQ : 7 ≤ tierJ0 tk + 1 := by interval_cases tk <;> decide
  have hLowL : tierLowL tk < 2 ^ 24 := by interval_cases tk <;> decide
  have hcc20 : tierCC tk < 2 ^ 20 := by interval_cases tk <;> decide
  have hcc1_20 : tierCC tk + 1 < 2 ^ 20 := by interval_cases tk <;> decide
  have hnc14 : tierCC tk ≤ 2 ^ 14 * nc14 := by
    have hdm := Nat.div_add_mod (tierCC tk + 16383) 16384
    have hlt := Nat.mod_lt (tierCC tk + 16383) (by decide : 0 < 16384)
    have : (2 : ℕ) ^ 14 = 16384 := by decide
    dsimp only [nc14, cc]; omega
  have hnc17 : tierCC tk ≤ 2 ^ 17 * nc17 := by
    have hdm := Nat.div_add_mod (tierCC tk + 131071) 131072
    have hlt := Nat.mod_lt (tierCC tk + 131071) (by decide : 0 < 131072)
    have : (2 : ℕ) ^ 17 = 131072 := by decide
    dsimp only [nc17, cc]; omega
  have hmLow : repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1) =
      repeatBitsBin 24 (4 * w) (tierLowL tk) ((1 <<< w) - 1) := by
    rw [repeatBits_packed (by omega), repeatBitsBin_eq 24 (4 * w) _ _ (by omega)
      (by rw [Nat.one_shiftLeft]; have h1 : 2 ^ w ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by decide) (by omega); have := Nat.two_pow_pos w; omega) hLowL]
  have hmeo : repeatBits (2 * w) (tierCC tk) ((1 <<< w) - 1) =
      repeatBitsBin 20 (2 * w) (tierCC tk) ((1 <<< w) - 1) := by
    rw [repeatBits_packed (by omega), repeatBitsBin_eq 20 (2 * w) _ _ (by omega)
      (by rw [Nat.one_shiftLeft]; have h1 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega); have := Nat.two_pow_pos w; omega) hcc20]
  have ho128 : repeatBits 128 (tierCC tk + 1) 1 = repeatBitsBin 20 128 (tierCC tk + 1) 1 := by
    rw [repeatBits_packed (by decide), repeatBitsBin_eq 20 128 _ _ (by decide) (by decide) hcc1_20]
  have hcut : ∀ k, 1 ≤ k → k ≤ 7 → tierJ0 tk + 1 - k * tierO tk ≤ 4 * tierLowL tk := fun k hk1 hk7 => by
    have h1 : tierJ0 tk + 1 - tierO tk ≤ 4 * tierLowL tk := by interval_cases tk <;> decide
    have h2 : tierO tk ≤ k * tierO tk := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hcut_sub : ∀ k, 1 ≤ k → k ≤ 7 → tierJ0 tk + 1 - k - k * tierO tk + k = tierJ0 tk + 1 - k * tierO tk := fun k hk1 hk7 => by
    have hge : 7 * tierO tk + 7 ≤ tierJ0 tk + 1 := by interval_cases tk <;> decide
    have : k * tierO tk ≤ 7 * tierO tk := Nat.mul_le_mul_right _ hk7
    omega
  have hlo0 : ∀ k base x, 1 ≤ k → k ≤ 7 →
      base * (lowSums4With w (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) (tierJ0 tk + 1 - k - k * tierO tk) x).1 +
        (lowSums4With w (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) (tierJ0 tk + 1 - k - k * tierO tk) x).2 =
      lowOf4With w (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) base (tierJ0 tk + 1 - k - k * tierO tk) 0 x := fun _ _ _ _ _ => by
    unfold lowOf4With; simp only [loadPair_eq, Nat.add_zero]
  have hloT : ∀ k base e x, 1 ≤ k → k ≤ 7 →
      (base + e) * (lowSums4With w (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) (tierJ0 tk + 1 - k - k * tierO tk) x).1 +
        (lowSums4With w (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) (tierJ0 tk + 1 - k - k * tierO tk) x).2 +
        lowTailGo w ((1 <<< w) - 1) base (tierJ0 tk + 1 - k - k * tierO tk) e x k 0 =
      lowOf4With w (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) base (tierJ0 tk + 1 - k * tierO tk) e x := fun k base e x hk1 hk7 => by
    have hcs := hcut_sub k hk1 hk7
    rw [low_reuse_eq hw hLowL base (tierJ0 tk + 1 - k - k * tierO tk) k e x (hcs.symm ▸ hcut k hk1 hk7), hcs]
    unfold lowOf4With lowSums4With; simp only [loadPair_eq, load_eq]
    rw [repeatBits_mask (show 0 < 4 * w by omega), Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
    exact (lowOf4_eq hw (tierLowL tk) base (tierJ0 tk + 1 - k * tierO tk) e x (hcut k hk1 hk7) (Nat.le_of_lt hLowL)).symm
  unfold momentPipeFastWith momentPipeWith; dsimp only
  rw [mkSpreadMasksL_eq, mkFastMasksL_eq, ← hmLow, ← hmeo, ← ho128]
  simp only [loadPair_eq, load_eq]
  rw [hlo0 1 (1 * tierO tk) x1 (by decide) (by decide),
      hlo0 3 (3 * tierO tk) x3 (by decide) (by decide),
      hlo0 5 (5 * tierO tk) x5 (by decide) (by decide),
      hlo0 7 (7 * tierO tk) x7 (by decide) (by decide),
      hlo0 2 (2 * tierO tk) x2 (by decide) (by decide),
      hlo0 4 (4 * tierO tk) x4 (by decide) (by decide),
      hlo0 6 (6 * tierO tk) x6 (by decide) (by decide),
      hloT 1 (1 * tierO tk) 1 x1 (by decide) (by decide),
      hloT 3 (3 * tierO tk) 3 x3 (by decide) (by decide),
      hloT 5 (5 * tierO tk) 5 x5 (by decide) (by decide),
      hloT 7 (7 * tierO tk) 7 x7 (by decide) (by decide),
      hloT 2 (2 * tierO tk) 2 x2 (by decide) (by decide),
      hloT 4 (4 * tierO tk) 4 x4 (by decide) (by decide),
      hloT 6 (6 * tierO tk) 6 x6 (by decide) (by decide)]
  have hst : tierStride tk = 1 ∨ tierStride tk = 2 := by interval_cases tk <;> decide
  rcases hst with h1 | h2
  · have hsw : sw = w := by simp [sw, h1]
    rw [ite_eq_left h1, hsw]
    have hstep : ∀ Q' base e x,
        ((Q' + e) * spreadTreeL 14 w 128 (mkSpreadMasks 14 w 128) nc14 nc14 (streamLenF w (tierCC tk) (Q' - base) (base - Q') x),
         spreadTreeL 14 w 128 (mkSpreadMasks 14 w 128) nc14 nc14 (streamLenF w (tierCC tk) (Q' - base) (base - Q') x)) =
        pipeStepWith 1 w (tierCC tk) nc17 (repeatBits (2 * w) (tierCC tk) ((1 <<< w) - 1)) (mkSpreadMasks 17 w 128) Q' base e x := fun Q' base e x => by
      unfold pipeStepWith; rw [ite_eq_left rfl]; simp only [load_eq]
      have hsl : streamLenF w (tierCC tk) (Q' - base) (base - Q') x = packed w (tierCC tk) (zl w (Q' - base) (base - Q') x) := by
        unfold streamLenF; rw [load_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
        exact streamLen_eq (by omega) (tierCC tk) _ _ x
      rw [hsl, spreadTreeL_eq 14 (by omega) (by omega) nc14 nc14 (tierCC tk) _ le_rfl hnc14 (fun _ _ => zl_lt w _ _ x _),
          spreadTreeL_eq 17 (by omega) (by omega) nc17 nc17 (tierCC tk) _ le_rfl hnc17 (fun _ _ => zl_lt w _ _ x _)]
    simp only [h1, hstep]
  · have hne : ¬ tierStride tk = 1 := by omega
    have hsw : sw = 2 * w := by simp [sw, h2]
    rw [ite_eq_right hne, hsw]
    have hps : ∀ Q' base x,
        pairStream2 w (tierCC tk) (repeatBits (2 * w) (tierCC tk) ((1 <<< w) - 1)) Q' base x =
          (packed (2 * w) (tierCC tk) (cnt2 (zl w (Q' - base) (base - Q') x)),
           packed (2 * w) (tierCC tk) (delta2 (zl w (Q' - base) (base - Q') x))) := fun Q' base x => by
      unfold pairStream2 streamLenF; simp only [load_eq]
      rw [repeatBits_mask (show 0 < 2 * w by omega)]
      have hsl : ((x >>> (w * (Q' - base))) <<< (w * (base - Q'))) &&& ((1 <<< (w * (2 * tierCC tk))) - 1) =
          packed w (2 * tierCC tk) (zl w (Q' - base) (base - Q') x) := by
        rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
        exact streamLen_eq (by omega) (2 * tierCC tk) _ _ x
      have hfg : Fits w (2 * tierCC tk) (zl w (Q' - base) (base - Q') x) := fun _ _ => zl_lt w _ _ x _
      rw [hsl]
      have hev : packed w (2 * tierCC tk) (zl w (Q' - base) (base - Q') x) &&& mask (2 * w) (tierCC tk) w =
          packed (2 * w) (tierCC tk) (fun b => zl w (Q' - base) (base - Q') x (2 * b)) := by
        simpa [evens, Cyclo43.Words.slice] using evens_eq (by omega) _ hfg
      have hod : (packed w (2 * tierCC tk) (zl w (Q' - base) (base - Q') x) >>> w) &&& mask (2 * w) (tierCC tk) w =
          packed (2 * w) (tierCC tk) (fun b => zl w (Q' - base) (base - Q') x (2 * b + 1)) := by
        simpa [odds, Cyclo43.Words.slice] using odds_eq (by omega) _ hfg
      rw [hev, hod, pack_add]; rfl
    have hcnt_lt : ∀ Q' base x b, cnt2 (zl w (Q' - base) (base - Q') x) b < 2 * 2 ^ w := fun Q' base x b => by
      have a := zl_lt w (Q' - base) (base - Q') x (2 * b)
      have c := zl_lt w (Q' - base) (base - Q') x (2 * b + 1); unfold cnt2; omega
    have hdel_lt : ∀ Q' base x b, delta2 (zl w (Q' - base) (base - Q') x) b < 2 ^ w := fun Q' base x b =>
      zl_lt w (Q' - base) (base - Q') x (2 * b + 1)
    have hpow_fit : 4000 * (2 * 2 ^ w) ≤ 2 ^ (2 * w) := by
      have h1 : 4000 * 2 ≤ 2 ^ 13 := by decide
      have h2 : 2 ^ 13 * 2 ^ w = 2 ^ (13 + w) := (pow_add 2 13 w).symm
      have h3 : 2 ^ (13 + w) ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 4000 * (2 * 2 ^ w) = (4000 * 2) * 2 ^ w := by ring
        _ ≤ 2 ^ 13 * 2 ^ w := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (13 + w) := h2
        _ ≤ 2 ^ (2 * w) := h3
    have hsp2 : ∀ Q' base e x,
        pipeStepWith 2 w (tierCC tk) nc17 (repeatBits (2 * w) (tierCC tk) ((1 <<< w) - 1)) (mkSpreadMasks 17 (2 * w) 128) Q' base e x =
          (packed 128 (tierCC tk) (fun b => (Q' + e) * cnt2 (zl w (Q' - base) (base - Q') x) b + delta2 (zl w (Q' - base) (base - Q') x) b),
           packed 128 (tierCC tk) (cnt2 (zl w (Q' - base) (base - Q') x))) := fun Q' base e x => by
      unfold pipeStepWith; rw [ite_eq_right (by decide)]; simp only [load_eq]
      have hp := hps Q' base x; unfold pairStream2 at hp; simp only [load_eq] at hp
      have he1 := congrArg Prod.fst hp; have he2 := congrArg Prod.snd hp
      dsimp only at he1 he2; rw [he1, he2]
      have fc : Fits (2 * w) (tierCC tk) (cnt2 (zl w (Q' - base) (base - Q') x)) := fun b _ => (hcnt_lt Q' base x b).trans_le (by omega)
      have fd : Fits (2 * w) (tierCC tk) (delta2 (zl w (Q' - base) (base - Q') x)) := fun b _ => (hdel_lt Q' base x b).trans_le (by have := hcnt_lt Q' base x b; omega)
      rw [spreadTreeL_eq 17 (by omega) (by omega) nc17 nc17 (tierCC tk) _ le_rfl hnc17 fc,
          spreadTreeL_eq 17 (by omega) (by omega) nc17 nc17 (tierCC tk) _ le_rfl hnc17 fd, scale_pack, pack_add]
    simp only [h2, hps, hsp2, comb4SWith, comb3SWith]
    have hsp14 : ∀ f, Fits (2 * w) (tierCC tk) f →
        spreadTreeL 14 (2 * w) 128 (mkSpreadMasks 14 (2 * w) 128) nc14 nc14 (packed (2 * w) (tierCC tk) f) = packed 128 (tierCC tk) f :=
      fun f hf => spreadTreeL_eq 14 (by omega) (by omega) nc14 nc14 (tierCC tk) f le_rfl hnc14 hf
    simp only [scale_pack, pack_add]
    rw [hsp14 _ (fun b _ => by have := hcnt_lt (tierJ0 tk + 1 - 1) (1 * tierO tk) x1 b; have := hcnt_lt (tierJ0 tk + 1 - 3) (3 * tierO tk) x3 b; have := hcnt_lt (tierJ0 tk + 1 - 5) (5 * tierO tk) x5 b; have := hcnt_lt (tierJ0 tk + 1 - 7) (7 * tierO tk) x7 b; omega),
        hsp14 _ (fun b _ => by have := hcnt_lt (tierJ0 tk + 1 - 1) (1 * tierO tk) x1 b; have := hcnt_lt (tierJ0 tk + 1 - 3) (3 * tierO tk) x3 b; have := hcnt_lt (tierJ0 tk + 1 - 5) (5 * tierO tk) x5 b; have := hdel_lt (tierJ0 tk + 1 - 1) (1 * tierO tk) x1 b; have := hdel_lt (tierJ0 tk + 1 - 3) (3 * tierO tk) x3 b; have := hdel_lt (tierJ0 tk + 1 - 5) (5 * tierO tk) x5 b; have := hdel_lt (tierJ0 tk + 1 - 7) (7 * tierO tk) x7 b; omega),
        hsp14 _ (fun b _ => by have := hcnt_lt (tierJ0 tk + 1) (2 * tierO tk) x2 b; have := hcnt_lt (tierJ0 tk + 1) (4 * tierO tk) x4 b; have := hcnt_lt (tierJ0 tk + 1) (6 * tierO tk) x6 b; omega),
        hsp14 _ (fun b _ => by have := hcnt_lt (tierJ0 tk + 1) (2 * tierO tk) x2 b; have := hcnt_lt (tierJ0 tk + 1) (4 * tierO tk) x4 b; have := hcnt_lt (tierJ0 tk + 1) (6 * tierO tk) x6 b; have := hdel_lt (tierJ0 tk + 1) (2 * tierO tk) x2 b; have := hdel_lt (tierJ0 tk + 1) (4 * tierO tk) x4 b; have := hdel_lt (tierJ0 tk + 1) (6 * tierO tk) x6 b; omega),
        hsp14 _ (fun b _ => by have := hcnt_lt (tierJ0 tk + 1) (1 * tierO tk) x1 b; have := hcnt_lt (tierJ0 tk + 1) (3 * tierO tk) x3 b; have := hcnt_lt (tierJ0 tk + 1) (5 * tierO tk) x5 b; have := hcnt_lt (tierJ0 tk + 1) (7 * tierO tk) x7 b; omega),
        hsp14 _ (fun b _ => by have := hcnt_lt (tierJ0 tk + 1) (1 * tierO tk) x1 b; have := hcnt_lt (tierJ0 tk + 1) (3 * tierO tk) x3 b; have := hcnt_lt (tierJ0 tk + 1) (5 * tierO tk) x5 b; have := hcnt_lt (tierJ0 tk + 1) (7 * tierO tk) x7 b; have := hdel_lt (tierJ0 tk + 1) (1 * tierO tk) x1 b; have := hdel_lt (tierJ0 tk + 1) (3 * tierO tk) x3 b; have := hdel_lt (tierJ0 tk + 1) (5 * tierO tk) x5 b; have := hdel_lt (tierJ0 tk + 1) (7 * tierO tk) x7 b; omega),
        hsp14 _ (fun b _ => by have := hcnt_lt (tierJ0 tk + 1 - 2) (2 * tierO tk) x2 b; have := hcnt_lt (tierJ0 tk + 1 - 4) (4 * tierO tk) x4 b; have := hcnt_lt (tierJ0 tk + 1 - 6) (6 * tierO tk) x6 b; omega),
        hsp14 _ (fun b _ => by have := hcnt_lt (tierJ0 tk + 1 - 2) (2 * tierO tk) x2 b; have := hcnt_lt (tierJ0 tk + 1 - 4) (4 * tierO tk) x4 b; have := hdel_lt (tierJ0 tk + 1 - 2) (2 * tierO tk) x2 b; have := hdel_lt (tierJ0 tk + 1 - 4) (4 * tierO tk) x4 b; have := hdel_lt (tierJ0 tk + 1 - 6) (6 * tierO tk) x6 b; omega)]
    simp only [scale_pack, pack_add]
    refine Prod.ext (congrArg (fun Y => combineSWith 2 (tierCC tk) _ _ _ Y _) (pack_congr 128 (tierCC tk) fun b _ => ?_))
      (Prod.ext (congrArg (fun Y => combineSWith 2 (tierCC tk) _ _ _ Y _) (pack_congr 128 (tierCC tk) fun b _ => ?_))
        (Prod.ext (congrArg (fun Y => combineSWith 2 (tierCC tk) _ _ _ Y _) (pack_congr 128 (tierCC tk) fun b _ => ?_))
          (congrArg (fun Y => combineSWith 2 (tierCC tk) _ _ _ Y _) (pack_congr 128 (tierCC tk) fun b _ => ?_))))
    · set Q := tierJ0 tk + 1
      have h1 : Q - 1 = (Q - 7) + 6 := by omega
      have h3 : Q - 3 = (Q - 7) + 4 := by omega
      have h5 : Q - 5 = (Q - 7) + 2 := by omega
      rw [h1, h3, h5]; ring
    · ring
    · ring
    · set Q := tierJ0 tk + 1
      have h2' : Q - 2 = (Q - 6) + 4 := by omega
      have h4' : Q - 4 = (Q - 6) + 2 := by omega
      rw [h2', h4']; ring
def momentPipeFast (tk w x1 x2 x3 x4 x5 x6 x7 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let cc := tierCC tk; let st := tierStride tk; let nc := (cc + 16383) / 16384
  let sw := if st = 1 then w else 2 * w
  load (repeatBits (4 * w) (tierLowL tk) ((1 <<< w) - 1)) fun mLow =>
  load (repeatBits (2 * w) cc ((1 <<< w) - 1)) fun meo =>
  load (repeatBits 128 (cc + 1) 1) fun o128 =>
  loadPairList (mkSpreadMasksL 14 sw 128) fun sm =>
  loadPairList (mkFastMasksL (tierD tk) 128) fun fm =>
    momentPipeFastWith tk w nc mLow meo o128 sm fm x1 x2 x3 x4 x5 x6 x7
private theorem momentPipeFast_eq_old {tk w : ℕ} (htk : tk < 4) (hw : 17 ≤ w) (hw2 : 2 * w < 128)
    (x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    momentPipeFast tk w x1 x2 x3 x4 x5 x6 x7 = momentPipe tk w x1 x2 x3 x4 x5 x6 x7 := by
  unfold momentPipeFast momentPipe; simp only [load_eq, loadPairList_eq]
  exact momentPipeFastWith_eq_old htk hw hw2 x1 x2 x3 x4 x5 x6 x7
theorem card_atom_lt_2p28 : Fintype.card (Low43.AtomTuples.Atom Bval) < 2 ^ 28 - 1 := by
  let cop30 : Finset (Fin 30) := Finset.univ.filter (fun r : Fin 30 => r.val.Coprime 30)
  let emb : Low43.AtomTuples.Atom Bval → Fin (Bval / 30 + 1) × {r : Fin 30 // r ∈ cop30} := fun a =>
    (⟨a.val.val / 30, by have := a.val.isLt; unfold Bval at this; omega⟩,
     ⟨⟨a.val.val % 30, Nat.mod_lt _ (by decide)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
       change (a.val.val % 30).gcd 30 = 1; rw [← Nat.gcd_rec]; exact (a.prop.2.coprime_dvd_right (by decide)).symm⟩⟩)
  have hinj : Function.Injective emb := fun a b h => Subtype.ext (Fin.ext (by
    have h1 : a.val.val / 30 = b.val.val / 30 := congrArg (fun p => p.1.val) h
    have h2 : a.val.val % 30 = b.val.val % 30 := congrArg (fun p => p.2.val.val) h; omega))
  have hle := Fintype.card_le_of_injective emb hinj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hle
  have h8 : cop30.card = 8 := by decide
  have hlt : (Bval / 30 + 1) * 8 < 2 ^ 28 - 1 := by decide
  rw [h8] at hle; omega
private theorem sum_count_one_eq_card_gen {B : ℕ} {bin : ℕ → ℕ} {o n1 : ℕ}
    (hbd : ∀ a : Low43.AtomTuples.Atom B, o ≤ bin (Low43.AtomTuples.value a) ∧ bin (Low43.AtomTuples.value a) < o + n1) :
    ∑ i ∈ range n1, count 1 B bin 1 0 (o + i) = Fintype.card (Low43.AtomTuples.Atom B) := by
  simp_rw [count_tuples]; rw [Finset.sum_comm]
  have h1 : ∀ t : Low43.AtomTuples.Tuple B 1,
      (∑ i ∈ range n1, if Low43.AtomTuples.index bin t = o + i ∧
        Nat.mod (Low43.AtomTuples.product t) 1 = Nat.mod 0 1 then 1 else 0) = 1 := fun t => by
    have hb := hbd (t 0)
    have hind : Low43.AtomTuples.index bin t = bin (Low43.AtomTuples.value (t 0)) := by simp [Low43.AtomTuples.index]
    rw [Finset.sum_eq_single (bin (Low43.AtomTuples.value (t 0)) - o)]
    · have hm1 : ∀ x, Nat.mod x 1 = 0 := fun x => Nat.mod_one x
      simp [hind, Nat.add_sub_cancel' hb.1, hm1]
    · intro i _ hne; simp [hind]; omega
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  simp_rw [h1]; rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
  exact Fintype.card_congr (Equiv.funUnique (Fin 1) (Low43.AtomTuples.Atom B))
theorem count_one_zero_gen {B : ℕ} {bin : ℕ → ℕ} {m : ℕ}
    (h : ∀ a : Low43.AtomTuples.Atom B, bin (Low43.AtomTuples.value a) ≠ m) :
    count 1 B bin 1 0 m = 0 := by
  rw [count_tuples]; refine Finset.sum_eq_zero fun t _ => ?_
  have := h (t 0); simp [Low43.AtomTuples.index, this]
theorem atom_bin_bounds_a {tk : ℕ} (htk : tk < 4) (a : Low43.AtomTuples.Atom Bval) :
    tierO tk ≤ logBin (tierR tk) (Low43.AtomTuples.value a) ∧
    logBin (tierR tk) (Low43.AtomTuples.value a) < tierO tk + tierN1 tk :=
  atom_bin_bounds htk (Low43.AtomTuples.value_ge_47 a) (by unfold Low43.AtomTuples.value; have := a.val.isLt; omega)
theorem sum_count_one_eq_card {tk : ℕ} (htk : tk < 4) :
    ∑ i ∈ range (tierN1 tk), count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i) =
      Fintype.card (Low43.AtomTuples.Atom Bval) :=
  sum_count_one_eq_card_gen (atom_bin_bounds_a htk)
theorem count_one_add_conv (bin : ℕ → ℕ) (a b i : ℕ) :
    count 1 Bval bin (a + b) 0 i =
      ∑ j ∈ range (i + 1), count 1 Bval bin a 0 j * count 1 Bval bin b 0 (i - j) := by
  unfold count
  rw [pow_add, Polynomial.coeff_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Nat.cast_zero,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => ((binPoly 1 Bval bin ^ a).coeff j * (binPoly 1 Bval bin ^ b).coeff k).coeff 0)]
  have hsum1 : ∀ (u : ZMod 1 →₀ ℕ) (h : ZMod 1 → ℕ → ℕ), h 0 0 = 0 → u.sum h = h 0 (u 0) := fun u h h0 => by
    rw [Finsupp.sum_fintype _ _ (fun x => by rw [Subsingleton.elim x 0]; exact h0), Finset.univ_unique, Finset.sum_singleton]
    exact congrArg (fun x => h x (u x)) (Subsingleton.elim _ _)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MonoidAlgebra.coeff_mul, hsum1 _ _ (by simp), hsum1 _ _ (by simp)]
  simp
theorem packed_mul_mod_eq {w L : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hconv : ∀ b < L, (∑ j ∈ range (b + 1), f j * g (b - j)) < 2 ^ w) :
    (packed w L f * packed w L g) &&& ((1 <<< (w * L)) - 1) =
      packed w L (fun b => ∑ j ∈ range (b + 1), f j * g (b - j)) := by
  by_cases hL0 : L = 0
  · subst hL0; simp [packed, word]
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  let pf : Polynomial ℕ := ∑ i ∈ range L, Polynomial.C (f i) * Polynomial.X ^ i
  let pg : Polynomial ℕ := ∑ j ∈ range L, Polynomial.C (g j) * Polynomial.X ^ j
  have hev : ∀ h : ℕ → ℕ, (∑ i ∈ range L, Polynomial.C (h i) * Polynomial.X ^ i).eval (2 ^ w) = packed w L h := fun h => by
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp [packed, word]
  have hcoeff : ∀ b < L, (pf * pg).coeff b = ∑ j ∈ range (b + 1), f j * g (b - j) := fun b hb => by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => pf.coeff j * pg.coeff k)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt := mem_range.mp hj
    simp only [pf, pg, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range L) j, Finset.sum_ite_eq (range L) (b - j)]
    simp [show j < L by omega, show b - j < L by omega]
  have hdeg : (pf * pg).natDegree < L + L := by
    have hd : ∀ h : ℕ → ℕ, (∑ i ∈ range L, Polynomial.C (h i) * Polynomial.X ^ i).natDegree < L := fun h =>
      (Polynomial.natDegree_sum_le _ _).trans_lt (by
        rw [Finset.fold_max_lt]; exact ⟨by omega, fun i hi => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (mem_range.mp hi)⟩)
    by_cases hp0 : pf * pg = 0
    · rw [hp0, Polynomial.natDegree_zero]; omega
    · have hdf : pf.natDegree < L := hd f
      have hdg : pg.natDegree < L := hd g
      exact Polynomial.natDegree_mul_le.trans_lt (by omega)
  have hsplit : (pf * pg).eval (2 ^ w) =
      packed w L (fun b => (pf * pg).coeff b) + (2 ^ w) ^ L * ∑ t ∈ range L, (pf * pg).coeff (L + t) * (2 ^ w) ^ t := by
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_add]
    congr 1; conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
  rw [← hev f, ← hev g, ← Polynomial.eval_mul, hsplit, pack_congr w L hcoeff, ← pow_mul,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packed_lt w L _ hconv)]
def allLeConst (w n a c : ℕ) : Bool :=
  load (repeatBits w n 1) fun o =>
    (((o * (1 <<< (w - 1)) + c * o - a) >>> (w - 1)) &&& o) == o
theorem of_allLeConst {w n c : ℕ} (hw : 2 ≤ w) (_hn : n < 2 ^ 24)
    {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ (w - 1)) (hc : c < 2 ^ (w - 1))
    (hok : allLeConst w n (packed w n f) c = true) {i : ℕ} (hi : i < n) : f i ≤ c := by
  unfold allLeConst at hok
  rw [load_eq, repeatBits_packed (by omega), ← ones_eq w n (by omega)] at hok
  have heq : allLe w n (packed w n f) (packed w n (fun _ => c)) = true := by
    unfold allLe Cyclo43.Words.slice
    rw [mask_eq w n 1 (by omega), show 2 ^ 1 - 1 = 1 by decide, ← ones_eq w n (by omega)]
    rw [Nat.mul_comm c, constant_eq w n c (by omega)] at hok
    simpa only [Nat.one_shiftLeft] using hok
  exact of_allLe hw hf (fun _ _ => hc) heq hi
structure PrimResult where
  pL : ℕ
  nL : ℕ
  pH : ℕ
  nH : ℕ
  capsOK : Bool
def computePrimResult (tk pword : ℕ) : PrimResult :=
  let w1 := tierW tk; let n1 := tierN1 tk; let L := tierLenK tk
  let m := fun k => (1 <<< (56 * L k)) - 1
  load pword fun pw =>
  load (spreadG 17 w1 56 n1 pw) fun P1 =>
  load ((P1 * P1) &&& m 2) fun P2 =>
  load (((P2 &&& m 3) * (P1 &&& m 3)) &&& m 3) fun P3 =>
  load (((P2 &&& m 4) * (P2 &&& m 4)) &&& m 4) fun P4 =>
  load (((P4 &&& m 5) * (P1 &&& m 5)) &&& m 5) fun P5 =>
  load (((P3 &&& m 6) * (P3 &&& m 6)) &&& m 6) fun P6 =>
  load (((P6 &&& m 7) * (P1 &&& m 7)) &&& m 7) fun P7 =>
    let ok := allLeConst 56 n1 P1 (primMaxK tk 1) && allLeConst 56 (L 2) P2 (primMaxK tk 2) &&
              allLeConst 56 (L 3) P3 (primMaxK tk 3) && allLeConst 56 (L 4) P4 (primMaxK tk 4) &&
              allLeConst 56 (L 5) P5 (primMaxK tk 5) && allLeConst 56 (L 6) P6 (primMaxK tk 6) &&
              allLeConst 56 (L 7) P7 (primMaxK tk 7)
    loadQuad (momentPipeFast tk 56 P1 P2 P3 P4 P5 P6 P7) fun res =>
      ⟨res.1, res.2.1, res.2.2.1, res.2.2.2, ok⟩
theorem computePrimResult_unfold (tk pw P1 P2 P3 P4 P5 P6 P7 : ℕ) (htk : tk < 4)
    (h1 : P1 = spreadG 17 (tierW tk) 56 (tierN1 tk) pw)
    (h2 : P2 = (P1 * P1) &&& ((1 <<< (56 * tierLenK tk 2)) - 1))
    (h3 : P3 = ((P2 &&& ((1 <<< (56 * tierLenK tk 3)) - 1)) * (P1 &&& ((1 <<< (56 * tierLenK tk 3)) - 1))) &&& ((1 <<< (56 * tierLenK tk 3)) - 1))
    (h4 : P4 = ((P2 &&& ((1 <<< (56 * tierLenK tk 4)) - 1)) * (P2 &&& ((1 <<< (56 * tierLenK tk 4)) - 1))) &&& ((1 <<< (56 * tierLenK tk 4)) - 1))
    (h5 : P5 = ((P4 &&& ((1 <<< (56 * tierLenK tk 5)) - 1)) * (P1 &&& ((1 <<< (56 * tierLenK tk 5)) - 1))) &&& ((1 <<< (56 * tierLenK tk 5)) - 1))
    (h6 : P6 = ((P3 &&& ((1 <<< (56 * tierLenK tk 6)) - 1)) * (P3 &&& ((1 <<< (56 * tierLenK tk 6)) - 1))) &&& ((1 <<< (56 * tierLenK tk 6)) - 1))
    (h7 : P7 = ((P6 &&& ((1 <<< (56 * tierLenK tk 7)) - 1)) * (P1 &&& ((1 <<< (56 * tierLenK tk 7)) - 1))) &&& ((1 <<< (56 * tierLenK tk 7)) - 1)) :
    let ok := allLeConst 56 (tierN1 tk) P1 (primMaxK tk 1) && allLeConst 56 (tierLenK tk 2) P2 (primMaxK tk 2) &&
              allLeConst 56 (tierLenK tk 3) P3 (primMaxK tk 3) && allLeConst 56 (tierLenK tk 4) P4 (primMaxK tk 4) &&
              allLeConst 56 (tierLenK tk 5) P5 (primMaxK tk 5) && allLeConst 56 (tierLenK tk 6) P6 (primMaxK tk 6) &&
              allLeConst 56 (tierLenK tk 7) P7 (primMaxK tk 7)
    let r := momentPipe tk 56 P1 P2 P3 P4 P5 P6 P7
    computePrimResult tk pw = ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, ok⟩ := by
  unfold computePrimResult
  rw [load_eq, ← h1, load_eq, ← h2, load_eq, ← h3, load_eq, ← h4, load_eq, ← h5, load_eq, ← h6, load_eq, ← h7, load_eq, loadQuad_eq,
      momentPipeFast_eq_old htk (by decide) (by decide)]
end Task4791Tiers
