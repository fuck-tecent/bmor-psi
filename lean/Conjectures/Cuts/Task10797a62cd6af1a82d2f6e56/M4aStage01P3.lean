import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4aStage01P2

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


theorem evalBatchPagesTreeAux_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 : ℕ)
    (hn72d : n72 = 2 ^ d72)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72) (hn72 : 1 ≤ n72) (hn72_ub : n72 ≤ 128)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (b0 nMax : ℕ) (hnt : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t ≤ b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hmono : ∀ j, 256 * b0 ≤ j → j < 256 * (b0 + nMax) →
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) j) ≤
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (j + 1)))
    (dTile : ℕ) :
    ∀ fuel bLo nPages res,
      0 < nPages → nPages ≤ fuel + 1 → b0 ≤ bLo → bLo + nPages * 2 ^ dTile ≤ b0 + nMax →
      evalBatchPagesTreeAux ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex unit 256) dTile (tables (8 + dTile) 27 72) (Bmor10797aCore.Stage1Bridge.blockMask (8 + dTile) 72 24)
        (mkUnrotSteps 72 (8 + dTile) d72) (mkSplitBitLevels (72 * 2 ^ (8 + dTile)) d72)
        fuel bLo nPages = some res →
      res.length = 3 * n72 ∧
      (∀ g < 3 * n72, res.getD g 0 = word (2 ^ 27) (nPages * 2 ^ (8 + dTile))
        (fun r => batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) g)) ∧
      (∀ r < nPages * 2 ^ (8 + dTile),
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bLo + r + 1)) -
          clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bLo + r)) ≤ maxSpan) := by
  intro fuel
  induction fuel with
  | zero =>
    intro bLo nPages res hpos hle hb0 hbmax hok
    have hn1 : nPages = 1 := by omega
    subst hn1
    rw [evalBatchPagesTreeAux_zero] at hok
    cases hpg : evalPageTree ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex unit 256) dTile bLo with
    | none => rw [hpg] at hok; cases hok
    | some pgW =>
      rw [hpg] at hok
      dsimp only at hok
      rw [fBeq_eq] at hok
      injection hok with hres; subst hres
      simpa [Nat.one_mul] using evalPageSplitBit_eq hu hm ps specs maxSpan n72 d72 hn72d hps hc hG hn72 hn72_ub
        hspanCap hqSpan b0 nMax hnt hp hmono dTile bLo pgW hb0 (by simpa using hbmax) hpg
  | succ fuel ih =>
    intro bLo nPages res hpos hle hb0 hbmax hok
    rw [evalBatchPagesTreeAux_succ] at hok
    by_cases h1 : nPages ≤ 1
    · have hn1 : nPages = 1 := by omega
      subst hn1
      rw [ite_eq_left (by decide : Nat.ble 1 1 = true)] at hok
      cases hpg : evalPageTree ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
          ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
          (atIndex unit 256) dTile bLo with
      | none => rw [hpg] at hok; cases hok
      | some pgW =>
        rw [hpg] at hok
        dsimp only at hok
        rw [fBeq_eq] at hok
        injection hok with hres; subst hres
        simpa [Nat.one_mul] using evalPageSplitBit_eq hu hm ps specs maxSpan n72 d72 hn72d hps hc hG hn72 hn72_ub
          hspanCap hqSpan b0 nMax hnt hp hmono dTile bLo pgW hb0 (by simpa using hbmax) hpg
    · have hble : Nat.ble nPages 1 = false := by
        rw [Bool.eq_false_iff]; intro h; exact h1 (Nat.ble_eq.mp h)
      rw [ite_eq_right (by simp [hble])] at hok
      set kL := Nat.div nPages 2
      set kR := Nat.sub nPages kL
      set bMid := Nat.add bLo (Nat.mul kL (Nat.shiftLeft 1 dTile))
      have hkL_eq : kL = nPages / 2 := rfl
      have hkR_eq : kR = nPages - nPages / 2 := rfl
      have hkL_pos : 0 < kL := by rw [hkL_eq]; exact Nat.div_pos (by omega) (by decide)
      have hkR_pos : 0 < kR := by rw [hkR_eq]; omega
      have hkL_le : kL ≤ fuel + 1 := by rw [hkL_eq]; omega
      have hkR_le : kR ≤ fuel + 1 := by rw [hkR_eq]; omega
      have hbMid : bMid = bLo + kL * 2 ^ dTile := by simp [bMid, Nat.shiftLeft_eq]
      have hk_sum : kL + kR = nPages := by rw [hkL_eq, hkR_eq]; omega
      have hkL_bd : bLo + kL * 2 ^ dTile ≤ b0 + nMax := by
        have hle1 : kL * 2 ^ dTile ≤ nPages * 2 ^ dTile := Nat.mul_le_mul_right _ (by omega)
        omega
      have hkR_bd : bMid + kR * 2 ^ dTile ≤ b0 + nMax := by
        rw [hbMid, Nat.add_assoc, ← Nat.add_mul, hk_sum]; exact hbmax
      have hbMid_ge : b0 ≤ bMid := by
        rw [hbMid]; exact hb0.trans (Nat.le_add_right _ _)
      dsimp only at hok
      change (match evalBatchPagesTreeAux ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
          ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
          (atIndex unit 256) dTile (tables (8 + dTile) 27 72) (Bmor10797aCore.Stage1Bridge.blockMask (8 + dTile) 72 24)
          (mkUnrotSteps 72 (8 + dTile) d72) (mkSplitBitLevels (72 * 2 ^ (8 + dTile)) d72) fuel bLo kL,
        evalBatchPagesTreeAux ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
          ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
          (atIndex unit 256) dTile (tables (8 + dTile) 27 72) (Bmor10797aCore.Stage1Bridge.blockMask (8 + dTile) 72 24)
          (mkUnrotSteps 72 (8 + dTile) d72) (mkSplitBitLevels (72 * 2 ^ (8 + dTile)) d72) fuel bMid kR with
        | some xs, some ys => some (mergeSplitFast (Nat.mul 27 (Nat.mul kL (Nat.shiftLeft 1 (Nat.add 8 dTile)))) xs ys)
        | _, _ => none) = some res at hok
      cases hL : evalBatchPagesTreeAux ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
          ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
          (atIndex unit 256) dTile (tables (8 + dTile) 27 72) (Bmor10797aCore.Stage1Bridge.blockMask (8 + dTile) 72 24)
          (mkUnrotSteps 72 (8 + dTile) d72) (mkSplitBitLevels (72 * 2 ^ (8 + dTile)) d72)
          fuel bLo kL with
      | none => rw [hL] at hok; cases hok
      | some xs =>
        rw [hL] at hok
        cases hR : evalBatchPagesTreeAux ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
            ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
            (atIndex unit 256) dTile (tables (8 + dTile) 27 72) (Bmor10797aCore.Stage1Bridge.blockMask (8 + dTile) 72 24)
            (mkUnrotSteps 72 (8 + dTile) d72) (mkSplitBitLevels (72 * 2 ^ (8 + dTile)) d72)
            fuel bMid kR with
        | none => rw [hR] at hok; cases hok
        | some ys =>
          rw [hR] at hok
          injection hok with hres; subst hres
          have ihL := ih bLo kL xs hkL_pos hkL_le hb0 hkL_bd hL
          have ihR := ih bMid kR ys hkR_pos hkR_le hbMid_ge hkR_bd hR
          have hlen_eq : xs.length = ys.length := by rw [ihL.1, ihR.1]
          set sh := Nat.mul 27 (Nat.mul kL (Nat.shiftLeft 1 (Nat.add 8 dTile)))
          have hsh : sh = 27 * (kL * 2 ^ (8 + dTile)) := by simp [sh, Nat.shiftLeft_eq]
          have h256 : 2 ^ (8 + dTile) = 256 * 2 ^ dTile := by rw [pow_add, show (2 ^ 8 : ℕ) = 256 by decide]
          refine ⟨by rw [mergeSplitFast_length _ xs ys hlen_eq, ihL.1], fun g hg => ?_, fun r hr => ?_⟩
          · rw [mergeSplitFast_getD _ xs ys g hlen_eq (by rw [ihL.1]; exact hg),
              ihL.2.1 g hg, ihR.2.1 g hg, hsh]
            conv_rhs =>
              rw [show nPages = kL + kR by omega, Nat.add_mul,
                word_split (2 ^ 27) (kL * 2 ^ (8 + dTile)) (kR * 2 ^ (8 + dTile)),
                ← pow_mul, mul_comm (2 ^ (27 * (kL * 2 ^ (8 + dTile))))]
            refine congrArg₂ (· + ·) rfl (congrArg (· * 2 ^ (27 * (kL * 2 ^ (8 + dTile)))) ?_)
            apply word_congr; intro r _
            rw [hbMid, h256]
            congr 1; ring
          · by_cases hrL : r < kL * 2 ^ (8 + dTile)
            · exact ihL.2.2 r hrL
            · have hr' := ihR.2.2 (r - kL * 2 ^ (8 + dTile)) (by
                rw [show nPages = kL + kR by omega, Nat.add_mul] at hr; omega)
              rw [hbMid, h256] at hr'
              have : 256 * (bLo + kL * 2 ^ dTile) + (r - kL * (256 * 2 ^ dTile)) = 256 * bLo + r := by
                rw [h256] at hrL
                rw [Nat.mul_add, ← Nat.mul_assoc, mul_comm (256 * kL) (2 ^ dTile), mul_comm (256 : ℕ) kL]
                have h2 : r - kL * (256 * 2 ^ dTile) + kL * (256 * 2 ^ dTile) = r := by omega
                linarith
              rwa [this] at hr'


theorem evalBatchPagesTree_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 : ℕ)
    (hn72d : n72 = 2 ^ d72)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72) (hn72 : 1 ≤ n72) (hn72_ub : n72 ≤ 128)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (b0 nMax : ℕ) (hnt : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t ≤ b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hmono : ∀ j, 256 * b0 ≤ j → j < 256 * (b0 + nMax) →
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) j) ≤
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (j + 1)))
    (dTile bLo nPages : ℕ) (res : List ℕ)
    (hpos : 0 < nPages) (hb0 : b0 ≤ bLo) (hbmax : bLo + nPages * 2 ^ dTile ≤ b0 + nMax)
    (hok : evalBatchPagesTree ps maxSpan n72 d72 loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
      ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
      (atIndex unit 256) dTile bLo nPages = some res) :
    res.length = 3 * n72 ∧
    (∀ g < 3 * n72, res.getD g 0 = word (2 ^ 27) (nPages * 2 ^ (8 + dTile))
      (fun r => batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) g)) ∧
    (∀ r < nPages * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bLo + r + 1)) -
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bLo + r)) ≤ maxSpan) := by
  unfold evalBatchPagesTree at hok
  dsimp only at hok
  rw [forceN_eq, forceN_eq, forceTables_eq, forceN_eq, forceSwaps_eq, forceSplitLevels_eq] at hok
  have haux : evalBatchPagesTreeAux ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
      ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
      (atIndex unit 256) dTile (tables (8 + dTile) 27 72) (Bmor10797aCore.Stage1Bridge.blockMask (8 + dTile) 72 24)
      (mkUnrotSteps 72 (8 + dTile) d72) (mkSplitBitLevels (72 * 2 ^ (8 + dTile)) d72)
      nPages bLo nPages = some res := by
    convert hok using 2 <;> simp [Nat.shiftLeft_eq, Nat.add_eq, Nat.mul_eq]
  exact evalBatchPagesTreeAux_eq hu hm ps specs maxSpan n72 d72 hn72d hps hc hG hn72 hn72_ub
    hspanCap hqSpan b0 nMax hnt hp hmono dTile nPages bLo nPages res hpos (Nat.le_succ _) hb0 hbmax haux


-- ============================================================
-- 9. Shared Stage 0 Packing (24-bit dLog + Raw Tile Words)
--    and Zero-Trim 12x6-bit Chunked Stage 1 Bank
-- ============================================================

def pack24Tree (fuel : ℕ) (xs : List ℕ) (n : ℕ) : Option ℕ :=
  @Nat.rec (fun _ => List ℕ → ℕ → Option ℕ)
    (fun xs n =>
      if Nat.beq n 0 then match xs with | [] => some 0 | _ => none
      else if Nat.beq n 1 then
        match xs with
        | [x] => if Nat.blt x 16777216 then some x else none
        | _ => none
      else none)
    (fun _ ih xs n =>
      if Nat.ble n 1 then
        if Nat.beq n 0 then match xs with | [] => some 0 | _ => none
        else match xs with
        | [x] => if Nat.blt x 16777216 then some x else none
        | _ => none
      else
        let nL := Nat.div n 2
        let nR := Nat.sub n nL
        match ih (xs.take nL) nL, ih (xs.drop nL) nR with
        | some lo, some hi =>
          fBeq lo fun lo' => fBeq hi fun hi' =>
          some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul 24 nL)))
        | _, _ => none)
    fuel xs n


def unpack24Tree (fuel w n : ℕ) (acc : List ℕ) : List ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun w n a => if Nat.beq n 0 then a else (Nat.land w 16777215) :: a)
    (fun _ ih w n a =>
      if Nat.beq n 0 then a
      else if Nat.beq n 1 then (Nat.land w 16777215) :: a
      else
        let nL := Nat.div n 2
        let nR := Nat.sub n nL
        let sh := Nat.mul 24 nL
        let mL := Nat.sub (Nat.shiftLeft 1 sh) 1
        fBeq (Nat.land w mL) fun lo =>
        fBeq (Nat.shiftRight w sh) fun hi =>
        ih lo nL (ih hi nR a))
    fuel w n acc


private theorem pack24Tree_succ (fuel : ℕ) (xs : List ℕ) (n : ℕ) :
    pack24Tree (fuel + 1) xs n =
      (if Nat.ble n 1 then
         if Nat.beq n 0 then match xs with | [] => some 0 | _ => none
         else match xs with
         | [x] => if Nat.blt x 16777216 then some x else none
         | _ => none
       else
         let nL := Nat.div n 2
         let nR := Nat.sub n nL
         match pack24Tree fuel (xs.take nL) nL, pack24Tree fuel (xs.drop nL) nR with
         | some lo, some hi =>
           fBeq lo fun lo' => fBeq hi fun hi' =>
           some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul 24 nL)))
         | _, _ => none) := rfl


theorem unpack24Tree_succ (fuel w n : ℕ) (acc : List ℕ) :
    unpack24Tree (fuel + 1) w n acc =
      (if Nat.beq n 0 then acc
       else if Nat.beq n 1 then (Nat.land w 16777215) :: acc
       else
         let nL := Nat.div n 2
         let nR := Nat.sub n nL
         let sh := Nat.mul 24 nL
         let mL := Nat.sub (Nat.shiftLeft 1 sh) 1
         fBeq (Nat.land w mL) fun lo =>
         fBeq (Nat.shiftRight w sh) fun hi =>
         unpack24Tree fuel lo nL (unpack24Tree fuel hi nR acc)) := rfl


theorem pack24Tree_spec (fuel : ℕ) :
    ∀ (xs : List ℕ) (n w : ℕ), pack24Tree fuel xs n = some w →
      n ≤ 2 ^ fuel ∧ xs.length = n ∧ (∀ i < n, xs.getD i 0 < 2 ^ 24) ∧
      w = word (2 ^ 24) n (fun i => xs.getD i 0) := by
  induction fuel with
  | zero =>
    intro xs n w hok
    change (if Nat.beq n 0 then _ else _) = some w at hok
    by_cases h0 : Nat.beq n 0 = true
    · have hn0 : n = 0 := Nat.beq_eq.mp h0
      subst hn0
      rw [ite_eq_left h0] at hok
      cases xs with
      | nil =>
        injection hok with hw; subst hw
        refine ⟨by decide, rfl, fun _ hi => by omega, by simp [word]⟩
      | cons _ _ => cases hok
    · rw [ite_eq_right h0] at hok
      by_cases h1 : Nat.beq n 1 = true
      · have hn1 : n = 1 := Nat.beq_eq.mp h1
        subst hn1
        rw [ite_eq_left h1] at hok
        cases xs with
        | nil => cases hok
        | cons x tl =>
          cases tl with
          | cons _ _ => cases hok
          | nil =>
            dsimp only at hok
            by_cases hx : Nat.blt x 16777216 = true
            · rw [ite_eq_left hx] at hok
              injection hok with hw; subst hw
              have hxlt : x < 2 ^ 24 := by simpa using Nat.blt_eq.mp hx
              refine ⟨by decide, rfl, fun i hi => by
                rw [show i = 0 by omega]; simpa using hxlt,
                by simp [word]⟩
            · rw [ite_eq_right hx] at hok; cases hok
      · rw [ite_eq_right h1] at hok; cases hok
  | succ fuel ih =>
    intro xs n w hok
    rw [pack24Tree_succ] at hok
    by_cases hle1 : n ≤ 1
    · have hble : Nat.ble n 1 = true := Nat.ble_eq.mpr hle1
      rw [ite_eq_left hble] at hok
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · cases xs with
        | nil =>
          injection hok with hw; subst hw
          refine ⟨Nat.zero_le _, rfl, fun _ hi => by omega, by simp [word]⟩
        | cons _ _ => cases hok
      · cases xs with
        | nil => cases hok
        | cons x tl =>
          cases tl with
          | cons _ _ => cases hok
          | nil =>
            dsimp only at hok
            by_cases hx : Nat.blt x 16777216 = true
            · rw [ite_eq_left hx] at hok
              injection hok with hw; subst hw
              have hxlt : x < 2 ^ 24 := by simpa using Nat.blt_eq.mp hx
              refine ⟨Nat.one_le_two_pow, rfl, fun i hi => by
                rw [show i = 0 by omega]; simpa using hxlt,
                by simp [word]⟩
            · rw [ite_eq_right hx] at hok; cases hok
    · have hble : Nat.ble n 1 = false := by
        rw [Bool.eq_false_iff]; intro h; exact hle1 (Nat.ble_eq.mp h)
      rw [ite_eq_right (by simp [hble])] at hok
      dsimp only at hok
      set nL := Nat.div n 2
      set nR := Nat.sub n nL
      cases hL : pack24Tree fuel (xs.take nL) nL with
      | none => rw [hL] at hok; cases hok
      | some lo =>
        rw [hL] at hok
        cases hR : pack24Tree fuel (xs.drop nL) nR with
        | none => rw [hR] at hok; cases hok
        | some hi =>
          rw [hR] at hok
          simp only [fBeq_eq, beq_merge_add] at hok
          injection hok with hw; subst hw
          obtain ⟨h2L, hlenL, hbdL, hwL⟩ := ih (xs.take nL) nL lo hL
          obtain ⟨h2R, hlenR, hbdR, hwR⟩ := ih (xs.drop nL) nR hi hR
          have hln_le : nL ≤ xs.length := by
            by_contra hlt
            have : (xs.take nL).length = xs.length := by
              rw [List.length_take, Nat.min_eq_right (by omega)]
            omega
          have hlen_xs : xs.length = n := by
            have hd : (xs.drop nL).length = xs.length - nL := List.length_drop
            have hnL_eq : nL = n / 2 := rfl
            have hnR_eq : nR = n - n / 2 := rfl
            omega
          have h2n : n ≤ 2 ^ (fuel + 1) := by
            have hnL_eq : nL = n / 2 := rfl
            have hnR_eq : nR = n - n / 2 := rfl
            have hnLR : nL + nR = n := by omega
            rw [Nat.pow_succ']; omega
          have hbd : ∀ i < n, xs.getD i 0 < 2 ^ 24 := fun i hi => by
            by_cases hiL : i < nL
            · have h1 := hbdL i hiL
              rwa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiL, ← List.getD_eq_getElem?_getD] at h1
            · have hnL_eq : nL = n / 2 := rfl
              have hnR_eq : nR = n - n / 2 := rfl
              have h1 := hbdR (i - nL) (by omega)
              rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
                show nL + (i - nL) = i by omega] at h1
              exact h1
          refine ⟨h2n, hlen_xs, hbd, ?_⟩
          rw [show Nat.add lo (Nat.shiftLeft hi (Nat.mul 24 nL)) = lo + hi * 2 ^ (24 * nL) by
            simp [Nat.shiftLeft_eq], hwL, hwR]
          have hL_congr : word (2 ^ 24) nL (fun i => (xs.take nL).getD i 0) = word (2 ^ 24) nL (fun i => xs.getD i 0) := by
            apply word_congr; intro i hi
            rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD]
          have hR_congr : word (2 ^ 24) nR (fun i => (xs.drop nL).getD i 0) = word (2 ^ 24) nR (fun i => xs.getD (nL + i) 0) := by
            apply word_congr; intro i _
            rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
          rw [hL_congr, hR_congr]
          have hnL_eq : nL = n / 2 := rfl
          have hnR_eq : nR = n - n / 2 := rfl
          have hnLR : n = nL + nR := by omega
          conv_rhs => rw [hnLR, word_split (2 ^ 24) nL nR, ← pow_mul, mul_comm (2 ^ (24 * nL))]


theorem unpack24Tree_word (fuel : ℕ) :
    ∀ n (f : ℕ → ℕ) acc, n ≤ 2 ^ fuel → (∀ i < n, f i < 2 ^ 24) →
      unpack24Tree fuel (word (2 ^ 24) n f) n acc = ((List.range n).map f) ++ acc := by
  induction fuel with
  | zero =>
    intro n f acc hn hf
    have hn1 : n ≤ 1 := by simpa using hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · rfl
    · change (if Nat.beq 1 0 then acc else (Nat.land (word (2 ^ 24) 1 f) 16777215) :: acc) = _
      have hm : word (2 ^ 24) 1 f &&& 16777215 = f 0 := by
        have hf0 : f 0 < 2 ^ 24 := hf 0 (by decide)
        rw [show (16777215 : ℕ) = 2 ^ 24 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        simp only [word, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.mul_one]
        exact Nat.mod_eq_of_lt hf0
      change (if Nat.beq 1 0 then acc else (word (2 ^ 24) 1 f &&& 16777215) :: acc) = _
      simpa [hm]
  | succ fuel ih =>
    intro n f acc hn hf
    rw [unpack24Tree_succ]
    by_cases h0 : n = 0
    · subst h0; rfl
    · by_cases h1 : n = 1
      · subst h1
        have hm : word (2 ^ 24) 1 f &&& 16777215 = f 0 := by
          have hf0 : f 0 < 2 ^ 24 := hf 0 (by decide)
          rw [show (16777215 : ℕ) = 2 ^ 24 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
          simp only [word, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.mul_one]
          exact Nat.mod_eq_of_lt hf0
        change (if Nat.beq 1 0 then acc else if Nat.beq 1 1 then (word (2 ^ 24) 1 f &&& 16777215) :: acc else _) = _
        simpa [hm]
      · have h0b : Nat.beq n 0 = false := by
          rw [Bool.eq_false_iff]; intro h; exact h0 (Nat.beq_eq.mp h)
        have h1b : Nat.beq n 1 = false := by
          rw [Bool.eq_false_iff]; intro h; exact h1 (Nat.beq_eq.mp h)
        rw [ite_eq_right (by simp [h0b]), ite_eq_right (by simp [h1b])]
        dsimp only
        simp only [fBeq_eq]
        set nL := Nat.div n 2
        set nR := Nat.sub n nL
        have hnL_eq : nL = n / 2 := rfl
        have hnR_eq : nR = n - n / 2 := rfl
        have hnLR : n = nL + nR := by omega
        have hnL_le : nL ≤ 2 ^ fuel := by
          rw [Nat.pow_succ'] at hn; omega
        have hnR_le : nR ≤ 2 ^ fuel := by
          rw [Nat.pow_succ'] at hn; omega
        have hlo_lt : word (2 ^ 24) nL f < 2 ^ (24 * nL) :=
          word_lt_two_pow 24 nL f fun i hi => hf i (by omega)
        have hsp : word (2 ^ 24) n f = word (2 ^ 24) nL f + word (2 ^ 24) nR (fun i => f (nL + i)) * 2 ^ (24 * nL) := by
          conv_lhs => rw [hnLR, word_split (2 ^ 24) nL nR, ← pow_mul, mul_comm (2 ^ (24 * nL))]
        have hlo : Nat.land (word (2 ^ 24) n f) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 nL)) 1) = word (2 ^ 24) nL f := by
          change (word (2 ^ 24) n f &&& ((1 <<< (24 * nL)) - 1)) = _
          rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, hsp, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hlo_lt]
        have hhi : Nat.shiftRight (word (2 ^ 24) n f) (Nat.mul 24 nL) = word (2 ^ 24) nR (fun i => f (nL + i)) := by
          change word (2 ^ 24) n f >>> (24 * nL) = _
          rw [Nat.shiftRight_eq_div_pow, hsp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hlo_lt, zero_add]
        rw [hlo, hhi, ih nR (fun i => f (nL + i)) acc hnR_le (fun i hi => hf (nL + i) (by omega)),
          ih nL f (((List.range nR).map fun i => f (nL + i)) ++ acc) hnL_le (fun i hi => hf i (by omega)),
          ← List.append_assoc]
        congr 1
        conv_rhs => rw [hnLR]
        rw [List.range_add, List.map_append, List.map_map]
        rfl


def buildDLogPack24 (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ) (b0 nTilesDLog dMaxBatch : ℕ) : Option ℕ :=
  match buildDLogListG ms loWord tileUnit b0 nTilesDLog dMaxBatch with
  | none => none
  | some xs => pack24Tree 14 xs (Nat.add dMaxBatch 1)


theorem buildDLogPack24_sound {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nTilesDLog dMaxBatch : ℕ) {ms : List (ℕ × ℕ)} (hms : ms = mkUnpackMasks 8)
    (hdMax : 37 ≤ dMaxBatch) (hnt : 0 < nTilesDLog) (hbd : b0 + nTilesDLog ≤ 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nTilesDLog → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (w : ℕ) (hw : buildDLogPack24 ms loWord (atIndex unit 256) b0 nTilesDLog dMaxBatch = some w) :
    let dLogList := unpack24Tree 14 w (dMaxBatch + 1) []
    dLogList.length = dMaxBatch + 1 ∧
    ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M d := by
  unfold buildDLogPack24 at hw
  cases hdl : buildDLogListG ms loWord (atIndex unit 256) b0 nTilesDLog dMaxBatch with
  | none => rw [hdl] at hw; cases hw
  | some xs =>
    rw [hdl] at hw
    obtain ⟨hx_len, hx_get⟩ := buildDLogListG_sound hM hu hm b0 nTilesDLog dMaxBatch hms hdMax hnt hbd hp xs hdl
    obtain ⟨h2, hx_len2, hx_bd, hww⟩ := pack24Tree_spec 14 xs (dMaxBatch + 1) w hw
    have hunp : unpack24Tree 14 w (dMaxBatch + 1) [] = xs := by
      rw [hww, unpack24Tree_word 14 (dMaxBatch + 1) (fun i => xs.getD i 0) [] h2 hx_bd, List.append_nil]
      refine List.ext_getElem (by simp [hx_len2]) fun i hi1 hi2 => ?_
      simp [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < xs.length)]
    dsimp only
    rw [hunp]
    exact ⟨hx_len, hx_get⟩


def buildTileWordsAux (rIn oMask loWord : ℕ) (tileUnit : ℕ × ℕ) (b0 k : ℕ) (acc : List ℕ) : List ℕ :=
  @Nat.rec (fun _ => List ℕ → List ℕ)
    (fun a => a)
    (fun i ih a =>
      let pw := packedTileFast rIn oMask loWord (seedPowS tileUnit (Nat.add b0 i)).1
      fBeq pw fun pw' => ih (pw' :: a))
    k acc


private theorem buildTileWordsAux_zero (rIn oMask loWord : ℕ) (tileUnit : ℕ × ℕ) (b0 : ℕ) (acc : List ℕ) :
    buildTileWordsAux rIn oMask loWord tileUnit b0 0 acc = acc := rfl


private theorem buildTileWordsAux_succ (rIn oMask loWord : ℕ) (tileUnit : ℕ × ℕ) (b0 i : ℕ) (acc : List ℕ) :
    buildTileWordsAux rIn oMask loWord tileUnit b0 (i + 1) acc =
      fBeq (packedTileFast rIn oMask loWord (seedPowS tileUnit (Nat.add b0 i)).1) fun pw' =>
        buildTileWordsAux rIn oMask loWord tileUnit b0 i (pw' :: acc) := rfl


theorem buildTileWordsAux_spec (rIn oMask loWord : ℕ) (tileUnit : ℕ × ℕ) (b0 : ℕ) :
    ∀ k acc,
      buildTileWordsAux rIn oMask loWord tileUnit b0 k acc =
        ((List.range k).map fun i => packedTileFast rIn oMask loWord (seedPowS tileUnit (b0 + i)).1) ++ acc := by
  intro k
  induction k with
  | zero => intro acc; rfl
  | succ k ih =>
    intro acc
    rw [buildTileWordsAux_succ, fBeq_eq, ih, List.range_succ, List.map_append]
    simp


def buildTileWords (loWord : ℕ) (tileUnit : ℕ × ℕ) (b0 n : ℕ) : List ℕ :=
  fBeq ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) fun rIn =>
  fBeq ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) fun oMask =>
  buildTileWordsAux rIn oMask loWord tileUnit b0 n []


def takeN (n : ℕ) (xs : List ℕ) : List ℕ :=
  @Nat.rec (fun _ => List ℕ → List ℕ)
    (fun _ => [])
    (fun _ ih l => match l with | [] => [] | x :: t => x :: ih t)
    n xs


theorem takeN_eq (n : ℕ) (xs : List ℕ) : takeN n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x t => exact congrArg (x :: ·) (ih t)


def unpackTileWords (ms : List (ℕ × ℕ)) (ws : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun pw _ ih => unpack288TreeAux ms pw ih) ws


theorem unpackTileWords_map {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true) :
    ∀ k b0, b0 + k ≤ 16384 →
      (∀ t, b0 ≤ t → t < b0 + k → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true) →
      unpackTileWords (mkUnpackMasks 8)
        ((List.range k).map fun i => packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seedPowS (atIndex unit 256) (b0 + i)).1) =
        ((List.range (256 * k)).map fun i => fastEdge unit (atIndex (atIndex unit 256)) (256 * b0 + i)) := by
  intro k
  induction k with
  | zero => intro b0 _ _; simp [unpackTileWords]
  | succ k ih =>
    intro b0 hbd hp
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    change unpack288TreeAux (mkUnpackMasks 8)
        (packedTileFast _ _ loWord (seedPowS (atIndex unit 256) (b0 + 0)).1)
        (unpackTileWords (mkUnpackMasks 8) ((List.range k).map fun x =>
          packedTileFast _ _ loWord (seedPowS (atIndex unit 256) (b0 + (x + 1))).1)) = _
    have hadd_rw : (fun x => packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
        ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seedPowS (atIndex unit 256) (b0 + (x + 1))).1) =
        (fun x => packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seedPowS (atIndex unit 256) (b0 + 1 + x)).1) := by
      funext x; rw [show b0 + (x + 1) = b0 + 1 + x by ring]
    rw [hadd_rw, ih (b0 + 1) (by omega) (fun t h1 h2 => hp t (by omega) (by omega))]
    rw [Nat.add_zero, seedPowS_eq (atIndex unit 256) b0 (by omega)]
    have hlt := packedTileFast_lt_288_pow8 loWord (atIndex (atIndex unit 256) b0).1
    rw [unpack288TreeAux_spec 8 _ _ hlt, show (2 ^ 8 : ℕ) = 256 by decide, show 256 * (k + 1) = 256 + 256 * k by ring]
    refine map_range_append _ _ _ 256 (256 * k) ?_ ?_
    · intro i hi
      have hu0 := unpackTile256_getD hu hm b0 i hi (hp b0 le_rfl (by omega))
      rw [unpack288_getD 256 _ i hi] at hu0
      exact hu0
    · intro i; rw [show 256 * (b0 + 1) + i = 256 * b0 + (256 + i) by ring]


private theorem list_drop_range (off n : ℕ) :
    (List.range n).drop off = (List.range (n - off)).map (off + ·) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp [List.getElem_drop, List.getElem_map, List.getElem_range]


private theorem list_take_range (cnt m : ℕ) :
    (List.range m).take cnt = List.range (min cnt m) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp


theorem unpackTileWords_slice_sound {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 n off cnt : ℕ) (hcov : off + cnt ≤ n) (hbd : b0 + n ≤ 16384)
    (hp : ∀ t, b0 + off ≤ t → t < b0 + off + cnt → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true) :
    let v := unpackTileWords (mkUnpackMasks 8) (takeN cnt ((buildTileWords loWord (atIndex unit 256) b0 n).drop off))
    v.length = 256 * cnt ∧
    ∀ i < 256 * cnt, v.getD i 0 = fastEdge unit (atIndex (atIndex unit 256)) (256 * (b0 + off) + i) := by
  dsimp only
  unfold buildTileWords
  simp only [fBeq_eq, buildTileWordsAux_spec, List.append_nil]
  rw [takeN_eq, ← List.map_drop, ← List.map_take, list_drop_range, ← List.map_take, list_take_range]
  have hmin : min cnt (n - off) = cnt := Nat.min_eq_left (by omega)
  rw [hmin, List.map_map]
  simp only [Function.comp_def, ← Nat.add_assoc]
  rw [unpackTileWords_map hu hm cnt (b0 + off) (by omega) hp]
  refine ⟨by simp, fun i hi => getD_map_range _ 0 (256 * cnt) i hi⟩


def packOne72Aux (m6 m8 : ℕ) (chunks : List ℕ) (slots : List (ℕ × ℕ)) (sh acc : ℕ) : Option ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ → ℕ → Option ℕ)
    (fun _ a => some a)
    (fun sl _ ih sh a =>
      let w := chunks.getD sl.1 0
      let r8 := Nat.land (Nat.shiftRight w sl.2) m8
      let r6 := Nat.land r8 m6
      if Nat.beq r8 r6 then
        let acc' := if Nat.beq r6 0 then a else Nat.add a (Nat.shiftLeft r6 sh)
        fBeq acc' fun acc'' => ih (Nat.add sh 6) acc''
      else none)
    slots sh acc


private theorem packOne72Aux_nil (m6 m8 : ℕ) (chunks : List ℕ) (sh acc : ℕ) :
    packOne72Aux m6 m8 chunks [] sh acc = some acc := rfl


private theorem packOne72Aux_cons (m6 m8 : ℕ) (chunks : List ℕ) (sl : ℕ × ℕ) (rest : List (ℕ × ℕ)) (sh acc : ℕ) :
    packOne72Aux m6 m8 chunks (sl :: rest) sh acc =
      (let w := chunks.getD sl.1 0
       let r8 := Nat.land (Nat.shiftRight w sl.2) m8
       let r6 := Nat.land r8 m6
       if Nat.beq r8 r6 then
         let acc' := if Nat.beq r6 0 then acc else Nat.add acc (Nat.shiftLeft r6 sh)
         fBeq acc' fun acc'' => packOne72Aux m6 m8 chunks rest (Nat.add sh 6) acc''
       else none) := rfl


def packOne72 (m6 m8 : ℕ) (chunks : List ℕ) (slots : List (ℕ × ℕ)) : Option ℕ :=
  packOne72Aux m6 m8 chunks slots 0 0


def packAll72 (m6 m8 : ℕ) (chunks : List ℕ) (groups : List (List (ℕ × ℕ))) : Option (List ℕ) :=
  @List.rec (List (ℕ × ℕ)) (fun _ => Option (List ℕ))
    (some [])
    (fun g _ ih =>
      match packOne72 m6 m8 chunks g, ih with
      | some w, some ws => some (w :: ws)
      | _, _ => none)
    groups


def mergeList72 (sh : ℕ) (xs ys : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ → List ℕ)
    (fun _ => [])
    (fun a _ ih ys =>
      match ys with
      | [] => []
      | b :: bs =>
        let m := if Nat.beq b 0 then a else Nat.add a (Nat.shiftLeft b sh)
        fBeq m fun m' => m' :: ih bs)
    xs ys


private theorem mergeList72_cons_cons (sh a b : ℕ) (as bs : List ℕ) :
    mergeList72 sh (a :: as) (b :: bs) =
      (if Nat.beq b 0 then a else Nat.add a (Nat.shiftLeft b sh)) :: mergeList72 sh as bs := by
  change fBeq _ (fun m' => m' :: mergeList72 sh as bs) = _
  rw [fBeq_eq]


theorem mergeList72_length (sh : ℕ) (xs ys : List ℕ) (hlen : xs.length = ys.length) :
    (mergeList72 sh xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen ⊢; rfl
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [mergeList72_cons_cons, ih bs hlen]


theorem mergeList72_getD (sh : ℕ) (xs ys : List ℕ) (g : ℕ)
    (hlen : xs.length = ys.length) (hg : g < xs.length) :
    (mergeList72 sh xs ys).getD g 0 = xs.getD g 0 + ys.getD g 0 * 2 ^ sh := by
  induction xs generalizing ys g with
  | nil => simp at hg
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases g with
      | zero =>
        simp only [mergeList72_cons_cons, List.getD_cons_zero]
        rw [beq_merge_add]; simp [Nat.shiftLeft_eq]
      | succ k =>
        simp only [mergeList72_cons_cons, List.getD_cons_succ]
        exact ih bs k hlen (by simp only [List.length_cons] at hg; omega)


def evalChunkPack72Aux (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile m6 m8 : ℕ)
    (unrotSteps : List (ℕ × ℕ × ℕ × ℕ)) (splitLevels : List (ℕ × ℕ))
    (groups : List (List (ℕ × ℕ))) (fuel bLo nPages : ℕ) : Option (List ℕ) :=
  let p := Nat.add 8 dTile
  let doOne (bL : ℕ) : Option (List ℕ) :=
    match evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile bL with
    | none => none
    | some pgW =>
      fBeq pgW fun pgW' =>
      if Nat.beq pgW' 0 then some (List.replicate groups.length 0)
      else
        let rot := applySwaps unrotSteps pgW'
        fBeq rot fun rot' =>
        let chunks := splitWordLevels splitLevels rot'
        packAll72 m6 m8 chunks groups
  @Nat.rec (fun _ => ℕ → ℕ → Option (List ℕ))
    (fun bL _ => doOne bL)
    (fun _ ih bL nP =>
      if Nat.ble nP 1 then doOne bL
      else
        let kL := Nat.div nP 2
        let kR := Nat.sub nP kL
        let bMid := Nat.add bL (Nat.mul kL (Nat.shiftLeft 1 dTile))
        match ih bL kL, ih bMid kR with
        | some xs, some ys => some (mergeList72 (Nat.mul 72 (Nat.mul kL (Nat.shiftLeft 1 p))) xs ys)
        | _, _ => none)
    fuel bLo nPages


def evalChunkPack72 (ps : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile bLo nPages : ℕ) (groups : List (List (ℕ × ℕ))) : Option (List ℕ) :=
  let p := Nat.add 8 dTile
  fBeq (Nat.mul 72 n72) fun wTot =>
  fBeq (Nat.mul 72 (Nat.shiftLeft 1 p)) fun wChunk =>
  forceSwaps (mkUnrotSteps 72 p d72) fun unrotSteps =>
  forceSplitLevels (mkSplitBitLevels wChunk d72) fun splitLevels =>
  fBeq (Bmor10797aCore.Stage1Bridge.blockMask p 72 6) fun m6 =>
  fBeq (Bmor10797aCore.Stage1Bridge.blockMask p 72 8) fun m8 =>
  evalChunkPack72Aux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile m6 m8
    unrotSteps splitLevels groups 10 bLo nPages


def packSlotVal (G : ℕ → ℕ → ℕ) (r : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | s0, sl :: rest =>
    ((G sl.1 r >>> sl.2) % 2 ^ 8) * 2 ^ (6 * s0) + packSlotVal G r (s0 + 1) rest


theorem packSlotVal_shift (G : ℕ → ℕ → ℕ) (r s0 : ℕ) (slots : List (ℕ × ℕ)) :
    packSlotVal G r s0 slots = 2 ^ (6 * s0) * packSlotVal G r 0 slots := by
  induction slots generalizing s0 with
  | nil => simp [packSlotVal]
  | cons sl rest ih =>
    simp only [packSlotVal]
    rw [ih (s0 + 1), ih 1]
    have hp : 2 ^ (6 * (s0 + 1)) = 2 ^ (6 * s0) * 2 ^ 6 := by
      rw [show 6 * (s0 + 1) = 6 * s0 + 6 by ring, pow_add]
    rw [hp]
    ring


private theorem packSlotVal_zero_lt (G : ℕ → ℕ → ℕ) (r : ℕ) :
    ∀ slots : List (ℕ × ℕ), (∀ sl ∈ slots, (G sl.1 r >>> sl.2) % 2 ^ 8 < 2 ^ 6) →
      packSlotVal G r 0 slots < 2 ^ (6 * slots.length)
  | [], _ => by simp [packSlotVal]
  | sl :: rest, hbd => by
    have h0 := hbd sl List.mem_cons_self
    have ih := packSlotVal_zero_lt G r rest fun x hx => hbd x (List.mem_cons_of_mem _ hx)
    simp only [packSlotVal, Nat.mul_zero, pow_zero, Nat.mul_one, zero_add, List.length_cons]
    rw [packSlotVal_shift G r 1 rest, Nat.mul_one, show 6 * (rest.length + 1) = 6 + 6 * rest.length by ring, pow_add]
    have h64 : (2 ^ 6 : ℕ) = 64 := by decide
    nlinarith


theorem packSlotVal_lt (G : ℕ → ℕ → ℕ) (r : ℕ) :
    ∀ slots s0, (∀ sl ∈ slots, (G sl.1 r >>> sl.2) % 2 ^ 8 < 2 ^ 6) →
      s0 + slots.length ≤ 12 →
      packSlotVal G r s0 slots < 2 ^ (6 * (s0 + slots.length)) := by
  intro slots s0 hbd _
  rw [packSlotVal_shift, show 6 * (s0 + slots.length) = 6 * s0 + 6 * slots.length by ring, pow_add]
  exact Nat.mul_lt_mul_of_pos_left (packSlotVal_zero_lt G r slots hbd) (by positivity)


theorem packSlotVal_extract (G : ℕ → ℕ → ℕ) (r : ℕ) :
    ∀ slots k, k < slots.length →
      (∀ sl ∈ slots, (G sl.1 r >>> sl.2) % 2 ^ 8 < 2 ^ 6) →
      (packSlotVal G r 0 slots >>> (6 * k)) % 2 ^ 6 = (G (slots.getD k (0, 0)).1 r >>> (slots.getD k (0, 0)).2) % 2 ^ 8 := by
  intro slots
  induction slots with
  | nil => intro k hk _; simp at hk
  | cons sl rest ih =>
    intro k hk hbd
    have h0 := hbd sl List.mem_cons_self
    have hrest := fun x hx => hbd x (List.mem_cons_of_mem _ hx)
    simp only [packSlotVal, Nat.mul_zero, pow_zero, Nat.mul_one]
    rw [packSlotVal_shift G r 1 rest, Nat.mul_one]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.shiftRight_zero, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ k' =>
      simp only [List.getD_cons_succ, List.length_cons] at hk ⊢
      rw [show 6 * (k' + 1) = 6 + 6 * k' by ring, Nat.shiftRight_eq_div_pow, pow_add,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 6),
        Nat.div_eq_of_lt h0, zero_add, ← Nat.shiftRight_eq_div_pow]
      exact ih k' (by omega) hrest


private theorem word_inj {B N : ℕ} (hB : 1 < B) (f g : ℕ → ℕ)
    (hf : ∀ r < N, f r < B) (hg : ∀ r < N, g r < B)
    (heq : word B N f = word B N g) : ∀ r < N, f r = g r := by
  induction N with
  | zero => intro r hr; omega
  | succ N ih =>
    intro r hr
    rw [word_split B N 1, word_split B N 1] at heq
    have hfN := word_bound B N f (by omega) fun i hi => hf i (by omega)
    have hgN := word_bound B N g (by omega) fun i hi => hg i (by omega)
    have hw_mod : word B N f = word B N g := by
      have hm1 := congrArg (· % B ^ N) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hfN, Nat.mod_eq_of_lt hgN] at hm1
      exact hm1
    have hw_div : f N = g N := by
      have hd1 := congrArg (· / B ^ N) heq
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hfN, Nat.div_eq_of_lt hgN, zero_add, zero_add] at hd1
      simpa [word] using hd1
    by_cases hrN : r < N
    · exact ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) hw_mod r hrN
    · rw [show r = N by omega]; exact hw_div


theorem packOne72Aux_eq (p n72 : ℕ) (chunks : List ℕ) (G : ℕ → ℕ → ℕ)
    (hcl : chunks.length = n72)
    (hcg : ∀ ch < n72, chunks.getD ch 0 = word (2 ^ 72) (2 ^ p) (G ch))
    (hGlt : ∀ ch < n72, ∀ r < 2 ^ p, G ch r < 2 ^ 72) :
    ∀ (slots : List (ℕ × ℕ)) (s0 : ℕ) (A : ℕ → ℕ) (acc res : ℕ),
      s0 + slots.length ≤ 12 →
      (∀ sl ∈ slots, sl.1 < n72 ∧ sl.2 + 8 ≤ 72) →
      (∀ r < 2 ^ p, A r < 2 ^ (6 * s0)) →
      acc = word (2 ^ 72) (2 ^ p) A →
      packOne72Aux (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)
        (Bmor10797aCore.Stage1Bridge.blockMask p 72 8) chunks slots (6 * s0) acc = some res →
      (∀ sl ∈ slots, ∀ r < 2 ^ p, (G sl.1 r >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
      res = word (2 ^ 72) (2 ^ p) (fun r => A r + packSlotVal G r s0 slots) := by
  intro slots
  induction slots with
  | nil =>
    intro s0 A acc res _ _ _ hacc hok
    rw [packOne72Aux_nil] at hok
    injection hok with hr; subst hr
    refine ⟨fun _ hm => by simp at hm, ?_⟩
    rw [hacc]; apply word_congr; intro r _; simp [packSlotVal]
  | cons sl rest ih =>
    intro s0 A acc res hs hsl hA hacc hok
    rw [packOne72Aux_cons] at hok
    have hsl0 := hsl sl List.mem_cons_self
    have hm8 : Bmor10797aCore.Stage1Bridge.blockMask p 72 8 =
        word (2 ^ 72) (2 ^ p) (fun _ => 2 ^ 8 - 1) :=
      blockMask_eq p 72 8 (by decide) (by decide)
    have hm6 : Bmor10797aCore.Stage1Bridge.blockMask p 72 6 =
        word (2 ^ 72) (2 ^ p) (fun _ => 2 ^ 6 - 1) :=
      blockMask_eq p 72 6 (by decide) (by decide)
    have hr8_eq : Nat.land (Nat.shiftRight (chunks.getD sl.1 0) sl.2) (Bmor10797aCore.Stage1Bridge.blockMask p 72 8) =
        word (2 ^ 72) (2 ^ p) (fun r => (G sl.1 r >>> sl.2) % 2 ^ 8) := by
      rw [hcg sl.1 hsl0.1, hm8]
      exact extractSlice_word 72 sl.2 8 (2 ^ p) (G sl.1) (by decide) hsl0.2 (hGlt sl.1 hsl0.1)
    have hr6_eq : Nat.land (Nat.land (Nat.shiftRight (chunks.getD sl.1 0) sl.2)
          (Bmor10797aCore.Stage1Bridge.blockMask p 72 8)) (Bmor10797aCore.Stage1Bridge.blockMask p 72 6) =
        word (2 ^ 72) (2 ^ p) (fun r => ((G sl.1 r >>> sl.2) % 2 ^ 8) % 2 ^ 6) := by
      rw [hr8_eq, hm6]
      have hzr : word (2 ^ 72) (2 ^ p) (fun r => (G sl.1 r >>> sl.2) % 2 ^ 8) =
          Nat.shiftRight (word (2 ^ 72) (2 ^ p) (fun r => (G sl.1 r >>> sl.2) % 2 ^ 8)) 0 := rfl
      conv_lhs => rw [hzr]
      exact extractSlice_word 72 0 6 (2 ^ p) (fun r => (G sl.1 r >>> sl.2) % 2 ^ 8)
        (by decide) (by decide) (fun r _ => (Nat.mod_lt _ (by decide)).trans (by decide))
    by_cases hbeq : Nat.beq (Nat.land (Nat.shiftRight (chunks.getD sl.1 0) sl.2)
          (Bmor10797aCore.Stage1Bridge.blockMask p 72 8))
        (Nat.land (Nat.land (Nat.shiftRight (chunks.getD sl.1 0) sl.2)
          (Bmor10797aCore.Stage1Bridge.blockMask p 72 8)) (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)) = true
    · rw [ite_eq_left hbeq, fBeq_eq] at hok
      have heq_w : word (2 ^ 72) (2 ^ p) (fun r => (G sl.1 r >>> sl.2) % 2 ^ 8) =
          word (2 ^ 72) (2 ^ p) (fun r => ((G sl.1 r >>> sl.2) % 2 ^ 8) % 2 ^ 6) := by
        rw [← hr8_eq, ← hr6_eq]; exact Nat.beq_eq.mp hbeq
      have hbd0 : ∀ r < 2 ^ p, (G sl.1 r >>> sl.2) % 2 ^ 8 < 2 ^ 6 := by
        have hinj := word_inj (by decide : 1 < 2 ^ 72) _ _
          (fun _ _ => (Nat.mod_lt _ (by decide)).trans (by decide))
          (fun _ _ => (Nat.mod_lt _ (by decide)).trans (by decide)) heq_w
        intro r hr
        rw [hinj r hr]
        exact Nat.mod_lt _ (by decide)
      let A' : ℕ → ℕ := fun r => A r + ((G sl.1 r >>> sl.2) % 2 ^ 8) * 2 ^ (6 * s0)
      have hA'lt : ∀ r < 2 ^ p, A' r < 2 ^ (6 * (s0 + 1)) := fun r hr => by
        dsimp only [A']
        have h1 := hA r hr
        have h2 := hbd0 r hr
        have h3 : (G sl.1 r >>> sl.2) % 2 ^ 8 ≤ 2 ^ 6 - 1 := by omega
        have h4 : (G sl.1 r >>> sl.2) % 2 ^ 8 * 2 ^ (6 * s0) ≤ (2 ^ 6 - 1) * 2 ^ (6 * s0) :=
          Nat.mul_le_mul_right _ h3
        rw [Nat.sub_mul, Nat.one_mul, ← pow_add, show 6 + 6 * s0 = 6 * (s0 + 1) by ring] at h4
        have hpow_le : 2 ^ (6 * s0) ≤ 2 ^ (6 * (s0 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h72_1 : 6 * (s0 + 1) ≤ 72 := by simp at hs; omega
      have hA_72 : ∀ r < 2 ^ p, A r < 2 ^ 72 := fun r hr =>
        (hA r hr).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hA'_72 : ∀ r < 2 ^ p, A' r < 2 ^ 72 := fun r hr =>
        (hA'lt r hr).trans_le (Nat.pow_le_pow_right (by decide) h72_1)
      have hacc' : (if Nat.beq (Nat.land (Nat.land (Nat.shiftRight (chunks.getD sl.1 0) sl.2)
            (Bmor10797aCore.Stage1Bridge.blockMask p 72 8)) (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)) 0
          then acc else Nat.add acc (Nat.shiftLeft (Nat.land (Nat.land (Nat.shiftRight (chunks.getD sl.1 0) sl.2)
            (Bmor10797aCore.Stage1Bridge.blockMask p 72 8)) (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)) (6 * s0))) =
          word (2 ^ 72) (2 ^ p) A' := by
        rw [beq_merge_add, hacc, hr6_eq]
        have htmp : Nat.add (word (2 ^ 72) (2 ^ p) A)
            (Nat.shiftLeft (word (2 ^ 72) (2 ^ p) (fun r => ((G sl.1 r >>> sl.2) % 2 ^ 8) % 2 ^ 6)) (6 * s0)) =
            word (2 ^ 72) (2 ^ p) A + word (2 ^ 72) (2 ^ p) (fun r => ((G sl.1 r >>> sl.2) % 2 ^ 8) % 2 ^ 6) * 2 ^ (6 * s0) := by
          simp [Nat.shiftLeft_eq]
        rw [htmp]
        rw [show word (2 ^ 72) (2 ^ p) (fun r => ((G sl.1 r >>> sl.2) % 2 ^ 8) % 2 ^ 6) =
            word (2 ^ 72) (2 ^ p) (fun r => (G sl.1 r >>> sl.2) % 2 ^ 8) from heq_w.symm]
        have hmul_w : word (2 ^ 72) (2 ^ p) (fun r => (G sl.1 r >>> sl.2) % 2 ^ 8) * 2 ^ (6 * s0) =
            word (2 ^ 72) (2 ^ p) (fun r => ((G sl.1 r >>> sl.2) % 2 ^ 8) * 2 ^ (6 * s0)) := by
          unfold word; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl fun r _ => by ring
        rw [hmul_w]
        unfold word
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl fun r _ => by dsimp only [A']; ring
      rw [show Nat.add (6 * s0) 6 = 6 * (s0 + 1) by change 6 * s0 + 6 = 6 * (s0 + 1); ring] at hok
      have ih' := ih (s0 + 1) A' _ res (by simp at hs ⊢; omega)
        (fun x hx => hsl x (List.mem_cons_of_mem _ hx)) hA'lt hacc' hok
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxm
        · exact hbd0
        · exact ih'.1 x hxm
      · rw [ih'.2]
        apply word_congr; intro r _
        dsimp only [A', packSlotVal]
        ring
    · rw [ite_eq_right hbeq] at hok; cases hok


private theorem packAll72_cons (m6 m8 : ℕ) (chunks : List ℕ) (g : List (ℕ × ℕ)) (gs : List (List (ℕ × ℕ))) :
    packAll72 m6 m8 chunks (g :: gs) =
      (match packOne72 m6 m8 chunks g, packAll72 m6 m8 chunks gs with
       | some w, some ws => some (w :: ws)
       | _, _ => none) := rfl


theorem packAll72_eq (p n72 : ℕ) (chunks : List ℕ) (G : ℕ → ℕ → ℕ)
    (hcl : chunks.length = n72)
    (hcg : ∀ ch < n72, chunks.getD ch 0 = word (2 ^ 72) (2 ^ p) (G ch))
    (hGlt : ∀ ch < n72, ∀ r < 2 ^ p, G ch r < 2 ^ 72)
    (groups : List (List (ℕ × ℕ)))
    (hgs : ∀ g ∈ groups, g.length ≤ 12 ∧ ∀ sl ∈ g, sl.1 < n72 ∧ sl.2 + 8 ≤ 72)
    (res : List ℕ)
    (hok : packAll72 (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)
      (Bmor10797aCore.Stage1Bridge.blockMask p 72 8) chunks groups = some res) :
    res.length = groups.length ∧
    (∀ g ∈ groups, ∀ sl ∈ g, ∀ r < 2 ^ p, (G sl.1 r >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
    (∀ idx < groups.length, res.getD idx 0 =
      word (2 ^ 72) (2 ^ p) (fun r => packSlotVal G r 0 (groups.getD idx []))) := by
  induction groups generalizing res with
  | nil =>
    unfold packAll72 at hok; cases hok; exact ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons g gs ih =>
    rw [packAll72_cons] at hok
    cases h1 : packOne72 (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)
        (Bmor10797aCore.Stage1Bridge.blockMask p 72 8) chunks g with
    | none => rw [h1] at hok; cases hok
    | some w =>
      rw [h1] at hok
      cases h2 : packAll72 (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)
          (Bmor10797aCore.Stage1Bridge.blockMask p 72 8) chunks gs with
      | none => rw [h2] at hok; cases hok
      | some ws =>
        rw [h2] at hok; injection hok with hres; subst hres
        have hg0 := hgs g List.mem_cons_self
        have hpo := packOne72Aux_eq p n72 chunks G hcl hcg hGlt g 0 (fun _ => 0) 0 w
          (by simpa using hg0.1) hg0.2 (fun _ _ => by decide) (by simp [word]) h1
        have ih' := ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx)) ws h2
        refine ⟨by simp [ih'.1], fun x hx => ?_, fun idx hidx => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxm
          · exact hpo.1
          · exact ih'.2.1 x hxm
        · cases idx with
          | zero => simpa using hpo.2
          | succ k => exact ih'.2.2 k (by simp at hidx; omega)


def slotRowVal (specs : List (ℕ × ℕ × ℕ)) (seed : ℕ → ℕ × ℕ) (unit : ℕ × ℕ) (rIdx : ℕ) (g : List (ℕ × ℕ)) : ℕ :=
  packSlotVal (fun ch r =>
    ((batchCellGroupVal specs seed unit r (3 * ch) +
      2 ^ 24 * batchCellGroupVal specs seed unit r (3 * ch + 1) +
      2 ^ 48 * batchCellGroupVal specs seed unit r (3 * ch + 2)))) rIdx 0 g


private theorem packSlotVal_zero (G : ℕ → ℕ → ℕ) (r : ℕ) :
    ∀ (g : List (ℕ × ℕ)) s0, (∀ sl ∈ g, G sl.1 r = 0) → packSlotVal G r s0 g = 0
  | [], _, _ => rfl
  | s :: ss, s0, h0 => by
    simp only [packSlotVal]
    have hs := h0 s List.mem_cons_self
    rw [hs, Nat.zero_shiftRight, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    exact packSlotVal_zero G r ss (s0 + 1) fun x hx => h0 x (List.mem_cons_of_mem _ hx)


private theorem evalChunkPack72Aux_succ (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile m6 m8 : ℕ)
    (unrotSteps : List (ℕ × ℕ × ℕ × ℕ)) (splitLevels : List (ℕ × ℕ))
    (groups : List (List (ℕ × ℕ))) (fuel bLo nPages : ℕ) :
    evalChunkPack72Aux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile m6 m8
      unrotSteps splitLevels groups (fuel + 1) bLo nPages =
    (let p := Nat.add 8 dTile
     let doOne (bL : ℕ) : Option (List ℕ) :=
       match evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile bL with
       | none => none
       | some pgW =>
         fBeq pgW fun pgW' =>
         if Nat.beq pgW' 0 then some (List.replicate groups.length 0)
         else
           let rot := applySwaps unrotSteps pgW'
           fBeq rot fun rot' =>
           let chunks := splitWordLevels splitLevels rot'
           packAll72 m6 m8 chunks groups
     if Nat.ble nPages 1 then doOne bLo
     else
       let kL := Nat.div nPages 2
       let kR := Nat.sub nPages kL
       let bMid := Nat.add bLo (Nat.mul kL (Nat.shiftLeft 1 dTile))
       match evalChunkPack72Aux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile m6 m8
               unrotSteps splitLevels groups fuel bLo kL,
             evalChunkPack72Aux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile m6 m8
               unrotSteps splitLevels groups fuel bMid kR with
       | some xs, some ys => some (mergeList72 (Nat.mul 72 (Nat.mul kL (Nat.shiftLeft 1 p))) xs ys)
       | _, _ => none) := rfl


theorem evalChunkPack72_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 : ℕ)
    (hn72d : n72 = 2 ^ d72)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72) (hn72 : 1 ≤ n72) (hn72_ub : n72 ≤ 128)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (b0 nMax : ℕ) (hnt : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t ≤ b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hmono : ∀ j, 256 * b0 ≤ j → j < 256 * (b0 + nMax) →
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) j) ≤
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (j + 1)))
    (dTile bLo nPages : ℕ) (groups : List (List (ℕ × ℕ)))
    (hgs : ∀ g ∈ groups, g.length ≤ 12 ∧ ∀ sl ∈ g, sl.1 < n72 ∧ sl.2 + 8 ≤ 72)
    (res : List ℕ)
    (hpos : 0 < nPages) (hnP : nPages ≤ 2 ^ 10) (hb0 : b0 ≤ bLo) (hbmax : bLo + nPages * 2 ^ dTile ≤ b0 + nMax)
    (hok : evalChunkPack72 ps maxSpan n72 d72 loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
      ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
      (atIndex unit 256) dTile bLo nPages groups = some res) :
    res.length = groups.length ∧
    (∀ g ∈ groups, ∀ sl ∈ g, ∀ r < nPages * 2 ^ (8 + dTile),
      ((batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) (3 * sl.1) +
        2 ^ 24 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) (3 * sl.1 + 1) +
        2 ^ 48 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
    (∀ idx < groups.length, res.getD idx 0 =
      word (2 ^ 72) (nPages * 2 ^ (8 + dTile)) (fun r =>
        slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bLo + r) (groups.getD idx []))) ∧
    (∀ r < nPages * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bLo + r + 1)) -
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bLo + r)) ≤ maxSpan) := by
  unfold evalChunkPack72 at hok
  dsimp only at hok
  rw [fBeq_eq, fBeq_eq, forceSwaps_eq, forceSplitLevels_eq, fBeq_eq, fBeq_eq] at hok
  set p := Nat.add 8 dTile
  have hp_eq : p = 8 + dTile := rfl
  have hshl1 : Nat.shiftLeft 1 p = 2 ^ p := by simp [Nat.shiftLeft_eq]
  have hwTot : Nat.mul 72 n72 = 72 * n72 := rfl
  have hwC : Nat.mul 72 (Nat.shiftLeft 1 p) = 72 * 2 ^ p := by rw [hshl1]; rfl
  rw [hwTot, hwC] at hok
  suffices hmain : ∀ fuel bL nP res',
      0 < nP → nP ≤ 2 ^ fuel → b0 ≤ bL → bL + nP * 2 ^ dTile ≤ b0 + nMax →
      evalChunkPack72Aux ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex unit 256) dTile (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)
        (Bmor10797aCore.Stage1Bridge.blockMask p 72 8)
        (mkUnrotSteps 72 p d72) (mkSplitBitLevels (72 * 2 ^ p) d72) groups fuel bL nP = some res' →
      res'.length = groups.length ∧
      (∀ g ∈ groups, ∀ sl ∈ g, ∀ r < nP * 2 ^ p,
        ((batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
      (∀ idx < groups.length, res'.getD idx 0 =
        word (2 ^ 72) (nP * 2 ^ p) (fun r =>
          slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (groups.getD idx []))) ∧
      (∀ r < nP * 2 ^ p,
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r + 1)) -
          clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r)) ≤ maxSpan) by
    exact hmain 10 bLo nPages res hpos hnP hb0 hbmax hok
  intro fuel
  have hdoOne : ∀ bL res', b0 ≤ bL → bL + 2 ^ dTile ≤ b0 + nMax →
      (match evalPageTree ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
          ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
          (atIndex unit 256) dTile bL with
        | none => none
        | some pgW => fBeq pgW fun pgW' =>
          if Nat.beq pgW' 0 then some (List.replicate groups.length 0)
          else fBeq (applySwaps (mkUnrotSteps 72 p d72) pgW') fun rot' =>
            packAll72 (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)
              (Bmor10797aCore.Stage1Bridge.blockMask p 72 8)
              (splitWordLevels (mkSplitBitLevels (72 * 2 ^ p) d72) rot') groups) = some res' →
      res'.length = groups.length ∧
      (∀ g ∈ groups, ∀ sl ∈ g, ∀ r < 1 * 2 ^ p,
        ((batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
      (∀ idx < groups.length, res'.getD idx 0 =
        word (2 ^ 72) (1 * 2 ^ p) (fun r =>
          slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (groups.getD idx []))) ∧
      (∀ r < 1 * 2 ^ p,
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r + 1)) -
          clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r)) ≤ maxSpan) := by
    intro bL res' hbL hbu hdo
    cases hpg : evalPageTree ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex unit 256) dTile bL with
    | none => rw [hpg] at hdo; cases hdo
    | some pgW =>
      rw [hpg] at hdo
      dsimp only at hdo
      rw [fBeq_eq] at hdo
      have hep := evalPageTree_eq hu hm ps specs maxSpan (72 * n72) n72 hps hc rfl hG hspanCap
        (fun q bg gi hm' => (hqSpan q bg gi hm').2) b0 nMax hnt hp hmono dTile bL pgW hbL hbu hpg
      have hGlt : ∀ r < 2 ^ p, ∀ ch < n72,
          (batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch) +
            2 ^ 24 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch + 1) +
            2 ^ 48 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch + 2)) < 2 ^ 72 := by
        intro r hr ch _
        have h0 := batchCellGroupVal_lt specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch) maxSpan (hep.2 r hr) hqSpan
        have h1 := batchCellGroupVal_lt specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch + 1) maxSpan (hep.2 r hr) hqSpan
        have h2 := batchCellGroupVal_lt specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch + 2) maxSpan (hep.2 r hr) hqSpan
        omega
      let Gch : ℕ → ℕ → ℕ := fun ch r =>
        batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch) +
          2 ^ 24 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch + 1) +
          2 ^ 48 * batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch + 2)
      have hpg_eq : pgW = word (2 ^ (72 * 2 ^ d72)) (2 ^ p) (fun r => word (2 ^ 72) (2 ^ d72) (fun ch => Gch ch r)) := by
        rw [hep.1, ← hn72d]
        apply word_congr; intro r hr
        dsimp only
        by_cases h0 : clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r + 1)) -
            clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r)) = 0
        · rw [ite_eq_left h0]
          symm; unfold word; refine Finset.sum_eq_zero fun ch _ => ?_
          have hbc : ∀ g, batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) g = 0 := fun g => by
            simp [batchCellGroupVal, h0]
          simp [Gch, hbc]
        · rw [ite_eq_right h0]
          unfold packBatchCell
          rw [hps, ← segF_eq_sieved _ _ ((hep.2 r hr).trans hspanCap), packBatchCell_eq specs 0 _ _ hc ((hep.2 r hr).trans hspanCap)
            (fun q bg gi hmem a _ => by
              obtain ⟨hq1, hqsp⟩ := hqSpan q bg gi hmem
              have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r)) + 1)
                (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r))) a (by omega)
              have hnd := Nat.div_le_of_le_mul ((hep.2 r hr).trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
              omega) 0]
          simp only [Nat.mul_zero, pow_zero, zero_add, one_mul]
          have hgrp24 := word_group_24_lt_72 n72 (specs.map fun t => t.2.2).sum
            (fun g => batchGroupCell specs (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r)) + 1)
              (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r))) g)
            hG (fun g _ => batchGroupCell_lt specs _ _ g fun q bg gi hmem a _ => by
              obtain ⟨hq1, hqsp⟩ := hqSpan q bg gi hmem
              have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r)) + 1)
                (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r))) a (by omega)
              have hnd := Nat.div_le_of_le_mul ((hep.2 r hr).trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
              omega)
          have hw24 : word (2 ^ 24) (specs.map fun t => t.2.2).sum
              (fun g => batchGroupCell specs (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r)) + 1)
                (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r))) g) =
              word (2 ^ 72) n72 (fun ch => Gch ch r) := by
            -- both have equal 24-bit lanes at every g < 3 * n72
            rw [show (2 ^ 72 : ℕ) = 2 ^ (24 * 3) by decide]
            -- build via word_nested 24 n72 3
            have h3lt : ∀ ch < n72, ∀ l < 3,
                batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch + l) < 2 ^ 24 := fun ch _ l _ =>
              batchCellGroupVal_lt specs _ unit (256 * bL + r) (3 * ch + l) maxSpan (hep.2 r hr) hqSpan
            have hne := word_nested 24 n72 3 (by decide)
              (fun ch l => batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch + l)) h3lt
            have heq_ch : word (2 ^ (24 * 3)) n72 (fun ch => word (2 ^ 24) 3
                (fun l => batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * ch + l))) =
                word (2 ^ 72) n72 (fun ch => Gch ch r) := by
              apply word_congr; intro ch _
              simp [word, Finset.sum_range_succ, Gch, Nat.add_mul]
              ring
            rw [← heq_ch, hne, show n72 * 3 = 3 * n72 by ring]
            have hdivm : word (2 ^ 24) (3 * n72) (fun g =>
                batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (3 * (g / 3) + g % 3)) =
                word (2 ^ 24) (3 * n72) (fun g =>
                  batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) g) := by
              apply word_congr; intro g _; rw [Nat.div_add_mod]
            rw [hdivm]
            have hlt_bg : ∀ g, batchGroupCell specs (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r)) + 1)
                (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * bL + r))) g =
                batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) g := fun g => by
              simp [batchCellGroupVal, h0]
            rw [word_congr (2 ^ 24) _ _ _ (fun g _ => hlt_bg g)]
            rw [word_congr (2 ^ 24) (specs.map fun t => t.2.2).sum _
              (fun g => if g < (specs.map fun t => t.2.2).sum then batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) g else 0)
              (fun g hg => (ite_eq_left hg).symm)]
            have hrhs_zero : word (2 ^ 24) (3 * n72)
                (fun g => batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) g) =
                word (2 ^ 24) (3 * n72)
                  (fun g => if g < (specs.map fun t => t.2.2).sum then batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) g else 0) := by
              apply word_congr; intro g _
              by_cases hg : g < (specs.map fun t => t.2.2).sum
              · rw [ite_eq_left hg]
              · rw [ite_eq_right hg]
                dsimp only [batchCellGroupVal]
                rw [ite_eq_right h0]
                exact batchGroupCell_ge_sum 0 specs hc _ _ g (by omega)
            rw [hrhs_zero]
            exact word_zero_tail (2 ^ 24) (specs.map fun t => t.2.2).sum (3 * n72)
              (fun g => if g < (specs.map fun t => t.2.2).sum then batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) g else 0)
              hG (fun g hg _ => by rw [ite_eq_right (by omega)])
          exact hw24
      by_cases hpg0 : Nat.beq pgW 0 = true
      · rw [ite_eq_left hpg0] at hdo
        injection hdo with hr; subst hr
        have hpwz : pgW = 0 := Nat.beq_eq.mp hpg0
        rw [hpwz] at hpg_eq
        have h1lt_big : 1 < 2 ^ (72 * 2 ^ d72) := Nat.one_lt_two_pow (by positivity)
        have hpg_w : word (2 ^ (72 * 2 ^ d72)) (2 ^ p) (fun r => word (2 ^ 72) (2 ^ d72) (fun ch => Gch ch r)) =
            word (2 ^ (72 * 2 ^ d72)) (2 ^ p) (fun _ => 0) := by
          rw [← hpg_eq]; simp [word]
        have hinj_r : ∀ r < 2 ^ p, word (2 ^ 72) (2 ^ d72) (fun ch => Gch ch r) = 0 :=
          word_inj h1lt_big _ (fun _ => 0)
            (fun r hr => word_lt_two_pow 72 (2 ^ d72) _ (fun ch hc => hGlt r hr ch (hn72d ▸ hc)))
            (fun _ _ => Nat.two_pow_pos _) hpg_w
        have hGch0 : ∀ ch < n72, ∀ r < 2 ^ p, Gch ch r = 0 := fun ch hch r hr => by
          have hw0 : word (2 ^ 72) (2 ^ d72) (fun c => Gch c r) = word (2 ^ 72) (2 ^ d72) (fun _ => 0) := by
            rw [hinj_r r hr]; simp [word]
          have hinj_c := word_inj (by decide : 1 < 2 ^ 72) _ (fun _ => 0)
            (fun c hc => hGlt r hr c (hn72d ▸ hc)) (fun _ _ => Nat.two_pow_pos _) hw0
          exact hinj_c ch (hn72d ▸ hch)
        refine ⟨by simp, fun g hg sl hsl r hr => ?_, fun idx hidx => ?_, fun r hr => ?_⟩
        · have hz := hGch0 sl.1 (hgs g hg |>.2 sl hsl |>.1) r (by simpa using hr)
          dsimp only [Gch] at hz; rw [hz, Nat.zero_shiftRight, Nat.zero_mod]; decide
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hidx, ↓reduceIte, Option.getD_some]
          symm; unfold word; refine Finset.sum_eq_zero fun r hr => ?_
          have hr' : r < 2 ^ p := by simpa using hr
          have hslot0 : slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (groups.getD idx []) = 0 := by
            unfold slotRowVal
            exact packSlotVal_zero _ (256 * bL + r) (groups.getD idx []) 0 fun sl hsl => by
              have hz := hGch0 sl.1 ((hgs (groups.getD idx []) (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                exact List.getElem_mem hidx)).2 sl hsl).1 r hr'
              exact hz
          change slotRowVal specs (atIndex (atIndex unit 256)) unit (256 * bL + r) (groups.getD idx []) * (2 ^ 72) ^ r = 0
          rw [hslot0, zero_mul]
        · exact hep.2 r (by simpa [hp_eq] using hr)
      · rw [ite_eq_right hpg0] at hdo
        rw [fBeq_eq] at hdo
        have hrot : applySwaps (mkUnrotSteps 72 p d72) pgW =
            word (2 ^ (72 * 2 ^ p)) (2 ^ d72) (fun ch => word (2 ^ 72) (2 ^ p) (fun r => Gch ch r)) := by
          rw [hpg_eq]; exact unrot_eq p d72 (fun r ch => Gch ch r) (fun r hr ch hc => hGlt r hr ch (hn72d ▸ hc))
        rw [hrot] at hdo
        have hsp := splitBitStep_eq (72 * 2 ^ p) d72 (fun ch => word (2 ^ 72) (2 ^ p) (fun r => Gch ch r))
          (fun ch hc => word_lt_two_pow 72 (2 ^ p) _ (fun r hr => hGlt r hr ch (hn72d ▸ hc)))
        set chunks := splitWordLevels (mkSplitBitLevels (72 * 2 ^ p) d72)
            (word (2 ^ (72 * 2 ^ p)) (2 ^ d72) (fun ch => word (2 ^ 72) (2 ^ p) (fun r => Gch ch r)))
        have hpa := packAll72_eq p n72 chunks Gch (by rw [hsp.1, hn72d])
          (fun ch hch => hsp.2 ch (hn72d ▸ hch)) (fun ch hch r hr => hGlt r hr ch hch)
          groups hgs res' hdo
        refine ⟨hpa.1, fun g hg sl hsl r hr => ?_, fun idx hidx => ?_, fun r hr => ?_⟩
        · simpa only [Nat.one_mul] using hpa.2.1 g hg sl hsl r (by simpa using hr)
        · have hrow := hpa.2.2 idx hidx
          rw [hrow]
          simp only [Nat.one_mul, slotRowVal]
          apply word_congr; intro r _
          have hpc : ∀ (G1 G2 : ℕ → ℕ → ℕ) r1 r2, (∀ ch, G1 ch r1 = G2 ch r2) →
              ∀ s0 gs, packSlotVal G1 r1 s0 gs = packSlotVal G2 r2 s0 gs := by
            intro G1 G2 r1 r2 hg s0 gs
            induction gs generalizing s0 with
            | nil => rfl
            | cons s ss ihs => simp only [packSlotVal]; rw [hg s.1, ihs (s0 + 1)]
          exact hpc Gch _ r (256 * bL + r) (fun ch => rfl) 0 _
        · exact hep.2 r (by simpa [hp_eq] using hr)
  revert fuel
  intro fuel
  induction fuel with
  | zero =>
    intro bL nP res' hpos hle hbL hbu hok
    have hn1 : nP = 1 := by simp at hle; omega
    subst hn1
    exact hdoOne bL res' hbL (by simpa using hbu) hok
  | succ fuel ih =>
    intro bL nP res' hpos hle hbL hbu hok
    rw [evalChunkPack72Aux_succ] at hok
    by_cases h1 : nP ≤ 1
    · have hn1 : nP = 1 := by omega
      subst hn1
      rw [ite_eq_left (by decide : Nat.ble 1 1 = true)] at hok
      exact hdoOne bL res' hbL (by simpa using hbu) hok
    · have hble : Nat.ble nP 1 = false := by
        rw [Bool.eq_false_iff]; intro h; exact h1 (Nat.ble_eq.mp h)
      rw [ite_eq_right (by simp [hble])] at hok
      dsimp only at hok
      set kL := Nat.div nP 2
      set kR := Nat.sub nP kL
      set bMid := Nat.add bL (Nat.mul kL (Nat.shiftLeft 1 dTile))
      have hkL_eq : kL = nP / 2 := rfl
      have hkR_eq : kR = nP - nP / 2 := rfl
      have hkLR : kL + kR = nP := by rw [hkL_eq, hkR_eq]; omega
      have hkL_pos : 0 < kL := by rw [hkL_eq]; exact Nat.div_pos (by omega) (by decide)
      have hkR_pos : 0 < kR := by rw [hkR_eq]; omega
      have hkL_le : kL ≤ 2 ^ fuel := by rw [hkL_eq]; rw [Nat.pow_succ'] at hle; omega
      have hkR_le : kR ≤ 2 ^ fuel := by rw [hkR_eq]; rw [Nat.pow_succ'] at hle; omega
      have hbMid : bMid = bL + kL * 2 ^ dTile := by simp [bMid, Nat.shiftLeft_eq]
      have hkL_bd : bL + kL * 2 ^ dTile ≤ b0 + nMax := by
        have : kL * 2 ^ dTile ≤ nP * 2 ^ dTile := Nat.mul_le_mul_right _ (by omega); omega
      have hkR_bd : bMid + kR * 2 ^ dTile ≤ b0 + nMax := by
        rw [hbMid, Nat.add_assoc, ← Nat.add_mul, hkLR]; exact hbu
      cases hL : evalChunkPack72Aux ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
          ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
          (atIndex unit 256) dTile (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)
          (Bmor10797aCore.Stage1Bridge.blockMask p 72 8)
          (mkUnrotSteps 72 p d72) (mkSplitBitLevels (72 * 2 ^ p) d72) groups fuel bL kL with
      | none => rw [hL] at hok; cases hok
      | some xs =>
        rw [hL] at hok
        cases hR : evalChunkPack72Aux ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
            ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
            (atIndex unit 256) dTile (Bmor10797aCore.Stage1Bridge.blockMask p 72 6)
            (Bmor10797aCore.Stage1Bridge.blockMask p 72 8)
            (mkUnrotSteps 72 p d72) (mkSplitBitLevels (72 * 2 ^ p) d72) groups fuel bMid kR with
        | none => rw [hR] at hok; cases hok
        | some ys =>
          rw [hR] at hok; injection hok with hr; subst hr
          have ihL := ih bL kL xs hkL_pos hkL_le hbL hkL_bd hL
          have ihR := ih bMid kR ys hkR_pos hkR_le (hbMid ▸ hbL.trans (Nat.le_add_right _ _)) hkR_bd hR
          have hlen_eq : xs.length = ys.length := by rw [ihL.1, ihR.1]
          have hp_d : 2 ^ p = 256 * 2 ^ dTile := by
            rw [hp_eq, pow_add, show (2 ^ 8 : ℕ) = 256 by decide]
          refine ⟨by rw [mergeList72_length _ xs ys hlen_eq, ihL.1], fun g hg sl hsl r hr => ?_,
            fun idx hidx => ?_, fun r hr => ?_⟩
          · by_cases hrL : r < kL * 2 ^ p
            · exact ihL.2.1 g hg sl hsl r hrL
            · have hr' := ihR.2.1 g hg sl hsl (r - kL * 2 ^ p) (by
                rw [← hkLR, Nat.add_mul] at hr; omega)
              rw [hbMid] at hr'
              have : 256 * (bL + kL * 2 ^ dTile) + (r - kL * 2 ^ p) = 256 * bL + r := by
                rw [hp_d] at hrL ⊢; ring_nf at hrL ⊢; omega
              rwa [this] at hr'
          · rw [mergeList72_getD _ xs ys idx hlen_eq (by rw [ihL.1]; exact hidx),
              ihL.2.2.1 idx hidx, ihR.2.2.1 idx hidx]
            have hsh_eq : Nat.mul 72 (Nat.mul kL (Nat.shiftLeft 1 p)) = 72 * (kL * 2 ^ p) := by
              simp [Nat.shiftLeft_eq]
            rw [hsh_eq]
            conv_rhs =>
              rw [← hkLR, Nat.add_mul, word_split (2 ^ 72) (kL * 2 ^ p) (kR * 2 ^ p),
                ← pow_mul, mul_comm (2 ^ (72 * (kL * 2 ^ p)))]
            refine congrArg₂ (· + ·) rfl (congrArg (· * 2 ^ (72 * (kL * 2 ^ p))) ?_)
            apply word_congr; intro r _
            rw [hbMid, hp_d]
            congr 1; ring
          · by_cases hrL : r < kL * 2 ^ p
            · exact ihL.2.2.2 r hrL
            · have hr' := ihR.2.2.2 (r - kL * 2 ^ p) (by
                rw [← hkLR, Nat.add_mul] at hr; omega)
              rw [hbMid] at hr'
              have : 256 * (bL + kL * 2 ^ dTile) + (r - kL * 2 ^ p) = 256 * bL + r := by
                rw [hp_d] at hrL ⊢; ring_nf at hrL ⊢; omega
              rwa [this] at hr'


-- ============================================================
-- 9B. Chunk Contiguity, Tree Merge & Unpack T1 for Stage 2
-- ============================================================

def checkGroupsValid (n72 : ℕ) (groups : List (List (ℕ × ℕ))) : Bool :=
  groups.all fun g =>
    Nat.ble g.length 12 &&
    g.all fun sl => Nat.blt sl.1 n72 && Nat.ble (Nat.add sl.2 8) 72


private theorem nat_add_eq_s1 (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq_s1 (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_sub_eq_s1 (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nat_div_eq_s1 (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq_s1 (a b : ℕ) : Nat.mod a b = a % b := rfl


theorem getD_mem_of_lt {α : Type} (l : List α) (d : α) {k : ℕ} (hk : k < l.length) :
    l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk


theorem checkGroupsValid_sound (n72 : ℕ) (groups : List (List (ℕ × ℕ)))
    (hok : checkGroupsValid n72 groups = true) :
    ∀ g ∈ groups, g.length ≤ 12 ∧ ∀ sl ∈ g, sl.1 < n72 ∧ sl.2 + 8 ≤ 72 := by
  intro g hg
  unfold checkGroupsValid at hok
  have h1 := List.all_eq_true.mp hok g hg
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Nat.blt_eq, nat_add_eq_s1] at h1
  exact h1


def checkChunksContigAux (dTile : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, sumP => Nat.beq sumP 0
  | (b, nP) :: rest, cur, sumP =>
    Nat.beq b cur && Nat.blt 0 nP && Nat.ble nP 1024 && Nat.ble nP sumP &&
      checkChunksContigAux dTile rest (Nat.add cur (Nat.mul nP (Nat.shiftLeft 1 dTile))) (Nat.sub sumP nP)


def checkChunksContig (bLo dTile nPages : ℕ) (chunkMeta : List (ℕ × ℕ)) : Bool :=
  checkChunksContigAux dTile chunkMeta bLo nPages


theorem checkChunksContigAux_sound (dTile : ℕ) :
    ∀ chunkMeta cur sumP,
      checkChunksContigAux dTile chunkMeta cur sumP = true →
      (chunkMeta.map Prod.snd).sum = sumP ∧
      ∀ idx < chunkMeta.length,
        let p := chunkMeta.getD idx (0, 0)
        0 < p.2 ∧ p.2 ≤ 1024 ∧ cur ≤ p.1 ∧
        p.1 = cur + ((chunkMeta.take idx).map Prod.snd).sum * 2 ^ dTile ∧
        p.1 + p.2 * 2 ^ dTile ≤ cur + sumP * 2 ^ dTile
  | [], cur, sumP, hok => by
    unfold checkChunksContigAux at hok
    exact ⟨(Nat.beq_eq.mp hok).symm, fun _ hi => by simp at hi⟩
  | (b, nP) :: rest, cur, sumP, hok => by
    unfold checkChunksContigAux at hok
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, and_assoc] at hok
    rcases hok with ⟨rfl, hnP_pos, hnP_1024, hnP_le, hrest⟩
    have ih := checkChunksContigAux_sound dTile rest
      (Nat.add b (Nat.mul nP (Nat.shiftLeft 1 dTile))) (Nat.sub sumP nP) hrest
    have hcur_next : Nat.add b (Nat.mul nP (Nat.shiftLeft 1 dTile)) = b + nP * 2 ^ dTile := by
      simp [Nat.shiftLeft_eq]
    have hsum_next : Nat.sub sumP nP = sumP - nP := rfl
    rw [hcur_next, hsum_next] at ih
    refine ⟨by simp [ih.1]; omega, fun idx hidx => ?_⟩
    cases idx with
    | zero =>
      simp only [List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_mul, Nat.add_zero]
      exact ⟨hnP_pos, hnP_1024, by simp, by simp, Nat.add_le_add_left (Nat.mul_le_mul_right _ hnP_le) b⟩
    | succ k =>
      have hk : k < rest.length := by simp at hidx; omega
      have ihk := ih.2 k hk
      simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
      refine ⟨ihk.1, ihk.2.1, le_trans (Nat.le_add_right _ _) ihk.2.2.1, ?_, ?_⟩
      · rw [ihk.2.2.2.1]; ring
      · have hle := ihk.2.2.2.2
        have hadd : b + nP * 2 ^ dTile + (sumP - nP) * 2 ^ dTile = b + sumP * 2 ^ dTile := by
          rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hnP_le]
        omega


theorem checkChunksContig_sound (bLo dTile nPages : ℕ) (chunkMeta : List (ℕ × ℕ))
    (hok : checkChunksContig bLo dTile nPages chunkMeta = true) :
    (chunkMeta.map Prod.snd).sum = nPages ∧
    ∀ idx < chunkMeta.length,
      let p := chunkMeta.getD idx (0, 0)
      0 < p.2 ∧ p.2 ≤ 1024 ∧ bLo ≤ p.1 ∧
      p.1 = bLo + ((chunkMeta.take idx).map Prod.snd).sum * 2 ^ dTile ∧
      p.1 + p.2 * 2 ^ dTile ≤ bLo + nPages * 2 ^ dTile :=
  checkChunksContigAux_sound dTile chunkMeta bLo nPages hok


def merge72StepAux (xs : List (ℕ × ℕ)) (carry : Option (ℕ × ℕ)) : List (ℕ × ℕ) :=
  @List.rec (ℕ × ℕ) (fun _ => Option (ℕ × ℕ) → List (ℕ × ℕ))
    (fun c => match c with | none => [] | some p => [p])
    (fun x _ ih c => match c with
      | none => ih (some x)
      | some p =>
        let m := if Nat.beq x.2 0 then p.2 else Nat.add p.2 (Nat.shiftLeft x.2 (Nat.mul 72 p.1))
        fBeq m fun m' => (Nat.add p.1 x.1, m') :: ih none)
    xs carry


private theorem merge72StepAux_nil_none : merge72StepAux [] none = [] := rfl
private theorem merge72StepAux_nil_some (p : ℕ × ℕ) : merge72StepAux [] (some p) = [p] := rfl
private theorem merge72StepAux_cons_none (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    merge72StepAux (x :: xs) none = merge72StepAux xs (some x) := rfl
private theorem merge72StepAux_cons_some (x p : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    merge72StepAux (x :: xs) (some p) =
      (p.1 + x.1, p.2 + x.2 * 2 ^ (72 * p.1)) :: merge72StepAux xs none := by
  change fBeq _ (fun m' => (Nat.add p.1 x.1, m') :: merge72StepAux xs none) = _
  rw [fBeq_eq, beq_merge_add]; simp [Nat.shiftLeft_eq]


def merge72Step (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) := merge72StepAux xs none


def merge72Tree (fuel : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  (@Nat.rec (fun _ => List (ℕ × ℕ) → List (ℕ × ℕ))
    (fun l => l)
    (fun _ ih l =>
      match l with
      | [] => []
      | [x] => [x]
      | _ => ih (merge72Step l))
    fuel xs).headD (0, 0) |>.2


def concatWord72 : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (n, w) :: rest =>
    let r := concatWord72 rest
    (n + r.1, w + r.2 * 2 ^ (72 * n))


private theorem merge72StepAux_len : ∀ xs c,
    (match c with
      | none => (merge72StepAux xs none).length = (xs.length + 1) / 2
      | some p => (merge72StepAux xs (some p)).length = xs.length / 2 + 1)
  | [], none => by simp [merge72StepAux_nil_none]
  | [], some p => by simp [merge72StepAux_nil_some]
  | x :: xs, none => by
    rw [merge72StepAux_cons_none]
    have h := merge72StepAux_len xs (some x)
    dsimp only at h ⊢
    simp only [List.length_cons] at h ⊢
    omega
  | x :: xs, some p => by
    dsimp only
    rw [merge72StepAux_cons_some]
    have h := merge72StepAux_len xs none
    dsimp only at h ⊢
    simp only [List.length_cons] at h ⊢
    omega


private theorem merge72StepAux_concat : ∀ xs c,
    (match c with
      | none => concatWord72 (merge72StepAux xs none) = concatWord72 xs
      | some p => concatWord72 (merge72StepAux xs (some p)) = concatWord72 (p :: xs))
  | [], none => rfl
  | [], some p => rfl
  | x :: xs, none => by
    rw [merge72StepAux_cons_none]
    exact merge72StepAux_concat xs (some x)
  | x :: xs, some p => by
    dsimp only
    rw [merge72StepAux_cons_some]
    have ih := merge72StepAux_concat xs none
    dsimp only at ih ⊢
    simp only [concatWord72] at ih ⊢
    rw [ih, Nat.mul_add, pow_add]
    congr 1; ring
    ring


theorem merge72Tree_eq (fuel : ℕ) : ∀ xs : List (ℕ × ℕ), xs.length ≤ 2 ^ fuel →
    merge72Tree fuel xs = (concatWord72 xs).2 := by
  induction fuel with
  | zero =>
    intro xs hlen
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · rfl
    · simp [merge72Tree, concatWord72]
    · simp at hlen
  | succ fuel ih =>
    intro xs hlen
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · rfl
    · simp [merge72Tree, concatWord72]
    · change merge72Tree fuel (merge72Step (x :: y :: ys)) = _
      have hlen1 : (merge72Step (x :: y :: ys)).length ≤ 2 ^ fuel := by
        unfold merge72Step
        have hl := merge72StepAux_len (x :: y :: ys) none
        dsimp only at hl
        rw [Nat.pow_succ'] at hlen
        omega
      rw [ih _ hlen1]
      unfold merge72Step
      have hc := merge72StepAux_concat (x :: y :: ys) none
      dsimp only at hc
      rw [hc]


theorem concatWord72_word (rowBase : ℕ) :
    ∀ (chunkPages : List ℕ) (chunkWords : List ℕ) (off0 : ℕ) (hRow : ℕ → ℕ),
      chunkPages.length = chunkWords.length →
      (∀ idx < chunkPages.length,
        chunkWords.getD idx 0 =
          word (2 ^ 72) (chunkPages.getD idx 0 * rowBase)
            (fun r => hRow (off0 + (chunkPages.take idx).sum * rowBase + r))) →
      (concatWord72 ((chunkPages.zip chunkWords).map fun (nP, w) => (nP * rowBase, w))).2 =
        word (2 ^ 72) (chunkPages.sum * rowBase) (fun r => hRow (off0 + r))
  | [], [], off0, _, _, _ => by simp [concatWord72, word]
  | nP :: ps, w :: ws, off0, hRow, hlen, hget => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hw0 : w = word (2 ^ 72) (nP * rowBase) (fun r => hRow (off0 + r)) := by
      simpa [List.getD_cons_zero] using hget 0 (by simp)
    have ih := concatWord72_word rowBase ps ws (off0 + nP * rowBase) hRow hlen fun idx hidx => by
      have h1 := hget (idx + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getD_cons_succ, List.take_succ_cons, List.sum_cons] at h1
      rw [h1]
      apply word_congr; intro r _
      congr 1; ring
    simp only [List.zip_cons_cons, List.map_cons, concatWord72, List.sum_cons]
    rw [ih, hw0, Nat.add_mul, word_split (2 ^ 72) (nP * rowBase) (ps.sum * rowBase)]
    rw [← pow_mul, mul_comm (2 ^ (72 * (nP * rowBase)))]
    refine congrArg₂ (· + ·) rfl (congrArg (· * 2 ^ (72 * (nP * rowBase))) ?_)
    apply word_congr; intro r _
    rw [Nat.add_assoc]


def checkModPackSlotsAux (q baseGrp : ℕ) (groups : List (List (ℕ × ℕ))) (modGroups : List ℕ)
    (us : List ℕ) (modSlots : List (ℕ × ℕ)) : Bool :=
  @List.rec ℕ (fun _ => List (ℕ × ℕ) → Bool)
    (fun ms => match ms with | [] => true | _ => false)
    (fun a _ ih ms => match ms with
      | [] => false
      | (locG, sIdx) :: ms' =>
        let grp := Nat.add baseGrp (Nat.div (Nat.sub a 1) 3)
        let expCh := Nat.div grp 3
        let expSh := Nat.add (Nat.mul 24 (Nat.mod grp 3)) (Nat.mul 8 (Nat.mod (Nat.sub a 1) 3))
        Nat.blt locG modGroups.length &&
          (let gIdx := modGroups.getD locG 0
           let g := groups.getD gIdx []
           Nat.blt sIdx g.length &&
             (let sl := g.getD sIdx (0, 0)
              Nat.beq sl.1 expCh && Nat.beq sl.2 expSh)) &&
          ih ms')
    us modSlots


def checkModPackSlots (q baseGrp : ℕ) (dims : List ℕ) (h : ℕ) (genVals : List ℕ)
    (groups : List (List (ℕ × ℕ))) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : Bool :=
  modGroups.all (fun gIdx => Nat.blt gIdx groups.length) &&
  checkModPackSlotsAux q baseGrp groups modGroups
    ((List.range (Nat.mul (Nat.mul 2 dims.prod) h)).map fun i => unitElem q dims h genVals i) modSlots


theorem checkModPackSlotsAux_sound (q baseGrp : ℕ) (groups : List (List (ℕ × ℕ))) (modGroups : List ℕ) :
    ∀ us modSlots,
      checkModPackSlotsAux q baseGrp groups modGroups us modSlots = true →
      modSlots.length = us.length ∧
      ∀ i < us.length,
        let a := us.getD i 0
        let grp := baseGrp + (a - 1) / 3
        let (locG, sIdx) := modSlots.getD i (0, 0)
        locG < modGroups.length ∧
        sIdx < (groups.getD (modGroups.getD locG 0) []).length ∧
        (groups.getD (modGroups.getD locG 0) []).getD sIdx (0, 0) =
          (grp / 3, 24 * (grp % 3) + 8 * ((a - 1) % 3))
  | [], [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | [], _ :: _, h => by simp [checkModPackSlotsAux] at h
  | _ :: _, [], h => by simp [checkModPackSlotsAux] at h
  | a :: us, (locG, sIdx) :: ms', h => by
    unfold checkModPackSlotsAux at h
    dsimp only at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
      nat_add_eq_s1, nat_mul_eq_s1, nat_sub_eq_s1, nat_div_eq_s1, nat_mod_eq_s1, and_assoc] at h
    rcases h with ⟨hloc, hsIdx, hch, hsh, hih⟩
    have ih := checkModPackSlotsAux_sound q baseGrp groups modGroups us ms' hih
    refine ⟨by simp [ih.1], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      exact ⟨hloc, hsIdx, Prod.ext hch hsh⟩
    | succ k =>
      have hk : k < us.length := by simp at hi; omega
      simpa [List.getD_cons_succ] using ih.2 k hk


theorem checkModPackSlots_sound (q baseGrp : ℕ) (dims : List ℕ) (h : ℕ) (genVals : List ℕ)
    (groups : List (List (ℕ × ℕ))) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ))
    (hok : checkModPackSlots q baseGrp dims h genVals groups modGroups modSlots = true) :
    (∀ gIdx ∈ modGroups, gIdx < groups.length) ∧
    modSlots.length = 2 * dims.prod * h ∧
    ∀ i < 2 * dims.prod * h,
      let a := unitElem q dims h genVals i
      let grp := baseGrp + (a - 1) / 3
      let (locG, sIdx) := modSlots.getD i (0, 0)
      locG < modGroups.length ∧
      sIdx < (groups.getD (modGroups.getD locG 0) []).length ∧
      (groups.getD (modGroups.getD locG 0) []).getD sIdx (0, 0) =
        (grp / 3, 24 * (grp % 3) + 8 * ((a - 1) % 3)) := by
  unfold checkModPackSlots at hok
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, nat_mul_eq_s1] at hok
  have hs := checkModPackSlotsAux_sound q baseGrp groups modGroups _ modSlots hok.2
  simp only [List.length_map, List.length_range] at hs
  refine ⟨hok.1, hs.1, fun i hi => ?_⟩
  have h1 := hs.2 i hi
  simp only [List.getD_eq_getElem?_getD] at h1
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some] at h1
  exact h1


def mergeOneGroupSlice72 (skip0 maskLen72 rowBase : ℕ) (chunkPages : List ℕ)
    (chunkBanks : List (List ℕ)) (gIdx : ℕ) : ℕ :=
  let pairs := (chunkPages.zip chunkBanks).map fun (nP, bk) =>
    (Nat.mul nP rowBase, bk.getD gIdx 0)
  let wFull := merge72Tree 8 pairs
  fBeq wFull fun wFull' =>
  Nat.land (Nat.shiftRight wFull' (Nat.mul 72 skip0)) maskLen72


def unpackGroupTriples27 (mask24 : ℕ) (tbl27 : List (ℕ × ℕ × ℕ)) (wG : ℕ) : ℕ × ℕ × ℕ :=
  (trZBeq tbl27 (Nat.land wG mask24),
   trZBeq tbl27 (Nat.land (Nat.shiftRight wG 24) mask24),
   trZBeq tbl27 (Nat.land (Nat.shiftRight wG 48) mask24))


def unpackSlotFromTriple27 (mask6_27 : ℕ) (triples : List (ℕ × ℕ × ℕ)) (locG sIdx : ℕ) : ℕ :=
  let tr := triples.getD locG (0, 0, 0)
  let q4 := Nat.div sIdx 4
  let w27 := if Nat.beq q4 0 then tr.1 else if Nat.beq q4 1 then tr.2.1 else tr.2.2
  Nat.land (Nat.shiftRight w27 (Nat.mul 6 (Nat.mod sIdx 4))) mask6_27


def forceListF {A : Type} (xs : List ℕ) (f : List ℕ → A) : A :=
  @List.rec ℕ (fun _ => List ℕ → A)
    (fun a => revListAuxE a [] f)
    (fun x _ ih a => fBeq x fun x' => ih (x' :: a))
    xs []


theorem forceListF_eq {A : Type} (xs : List ℕ) (f : List ℕ → A) : forceListF xs f = f xs := by
  unfold forceListF
  have h : ∀ l acc, @List.rec ℕ (fun _ => List ℕ → A)
      (fun a => revListAuxE a [] f) (fun x _ ih a => fBeq x fun x' => ih (x' :: a)) l acc =
      f (acc.reverse ++ l) := by
    intro l
    induction l with
    | nil => intro acc; dsimp only; rw [revListAuxE_eq]; simp
    | cons x l ih =>
      intro acc
      change fBeq x (fun x' => _) = _
      rw [fBeq_eq, ih]
      simp [List.reverse_cons, List.append_assoc]
  simpa using h xs []


def forceTablesStrict {A : Type} : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → A) → A
  | [], f => f []
  | (w, h, m) :: xs, f =>
    Bmor10797aConv.strictN w fun w => Bmor10797aConv.strictN h fun h => Bmor10797aConv.strictN m fun m =>
    forceTablesStrict xs fun ys => f ((w, h, m) :: ys)


theorem forceTablesStrict_eq {A : Type} (xs : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → A) :
    forceTablesStrict xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, h, m⟩
    unfold forceTablesStrict
    rw [Bmor10797aConv.strictN_eq, Bmor10797aConv.strictN_eq, Bmor10797aConv.strictN_eq, ih]


def forceListStrict {A : Type} (xs : List ℕ) (f : List ℕ → A) : A :=
  @List.rec ℕ (fun _ => List ℕ → A)
    (fun a => revListAuxE a [] f)
    (fun x _ ih a => Bmor10797aConv.strictN x fun x' => ih (x' :: a))
    xs []


theorem forceListStrict_eq {A : Type} (xs : List ℕ) (f : List ℕ → A) : forceListStrict xs f = f xs := by
  unfold forceListStrict
  have h : ∀ l acc, @List.rec ℕ (fun _ => List ℕ → A)
      (fun a => revListAuxE a [] f) (fun x _ ih a => Bmor10797aConv.strictN x fun x' => ih (x' :: a)) l acc =
      f (acc.reverse ++ l) := by
    intro l
    induction l with
    | nil => intro acc; dsimp only; rw [revListAuxE_eq]; simp
    | cons x l ih =>
      intro acc
      change Bmor10797aConv.strictN x (fun x' => _) = _
      rw [Bmor10797aConv.strictN_eq, ih]
      simp [List.reverse_cons, List.append_assoc]
  simpa using h xs []


def unpackModT1From72 (dTile skip0 lenB : ℕ) (chunkPages : List ℕ) (chunkBanks : List (List ℕ))
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : List ℕ :=
  let rowBase := Nat.shiftLeft 1 (Nat.add 8 dTile)
  let pSub := if Nat.ble lenB 1 then 1 else Nat.add (Nat.log2 (Nat.sub lenB 1)) 1
  fBeq (Nat.sub (Nat.shiftLeft 1 (Nat.mul 72 lenB)) 1) fun maskLen72 =>
  fBeq (Bmor10797aCore.Stage1Bridge.blockMask pSub 72 24) fun mask24 =>
  fBeq (Bmor10797aCore.Stage1Bridge.blockMask pSub 27 6) fun mask6_27 =>
  forceTables (Bmor10797aCore.Stage1Bridge.tables pSub 27 72) fun tbl27 =>
  let mergedWords := modGroups.map fun gIdx => mergeOneGroupSlice72 skip0 maskLen72 rowBase chunkPages chunkBanks gIdx
  forceListF mergedWords fun mergedWords' =>
  let triples := mergedWords'.map fun wG => unpackGroupTriples27 mask24 tbl27 wG
  forceTablesStrict triples fun triples' =>
  modSlots.map fun (locG, sIdx) => unpackSlotFromTriple27 mask6_27 triples' locG sIdx


theorem word_mod_two_pow_prefix_s1 (w n l : ℕ) (f : ℕ → ℕ) (hl : l ≤ n)
    (hf : ∀ i < n, f i < 2 ^ w) :
    word (2 ^ w) n f % 2 ^ (w * l) = word (2 ^ w) l f := by
  rw [pow_mul]
  exact (word_mod_div (2 ^ w) l n f (Nat.two_pow_pos w) hf hl).1


theorem lane24_of_triple (c0 c1 c2 m : ℕ) (hc0 : c0 < 2 ^ 24) (hc1 : c1 < 2 ^ 24)
    (hc2 : c2 < 2 ^ 24) (hm : m < 3) :
    ((c0 + 2 ^ 24 * c1 + 2 ^ 48 * c2) >>> (24 * m)) % 2 ^ 24 =
      if m = 0 then c0 else if m = 1 then c1 else c2 := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · simp only [Nat.mul_zero, Nat.shiftRight_zero, ↓reduceIte]
    have hs : c0 + 2 ^ 24 * c1 + 2 ^ 48 * c2 = c0 + 2 ^ 24 * (c1 + 2 ^ 24 * c2) := by ring
    rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
  · simp only [Nat.mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    have hs : c0 + 2 ^ 24 * c1 + 2 ^ 48 * c2 = c0 + 2 ^ 24 * (c1 + 2 ^ 24 * c2) := by ring
    rw [hs, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc0, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    have hlt48 : c0 + 2 ^ 24 * c1 < 2 ^ 48 := by
      have : (2 ^ 24 : ℕ) = 16777216 := by decide
      have : (2 ^ 48 : ℕ) = 281474976710656 := by decide
      nlinarith
    rw [show 24 * 2 = 48 by decide, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt48,
      zero_add, Nat.mod_eq_of_lt hc2]


theorem lane8_of_triple (c0 c1 c2 l : ℕ) (hc0 : c0 < 2 ^ 8) (hc1 : c1 < 2 ^ 8)
    (hc2 : c2 < 2 ^ 8) (hl : l < 3) :
    ((c0 + 2 ^ 8 * c1 + 2 ^ 16 * c2) >>> (8 * l)) % 2 ^ 8 =
      if l = 0 then c0 else if l = 1 then c1 else c2 := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · simp only [Nat.mul_zero, Nat.shiftRight_zero, ↓reduceIte]
    have hs : c0 + 2 ^ 8 * c1 + 2 ^ 16 * c2 = c0 + 2 ^ 8 * (c1 + 2 ^ 8 * c2) := by ring
    rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
  · simp only [Nat.mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    have hs : c0 + 2 ^ 8 * c1 + 2 ^ 16 * c2 = c0 + 2 ^ 8 * (c1 + 2 ^ 8 * c2) := by ring
    rw [hs, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc0, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    have hlt16 : c0 + 2 ^ 8 * c1 < 2 ^ 16 := by omega
    rw [show 8 * 2 = 16 by decide, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt16,
      zero_add, Nat.mod_eq_of_lt hc2]


theorem extract6_of_extract24 (x q4 r4 : ℕ) (hr4 : r4 < 4) :
    (((x >>> (24 * q4)) % 2 ^ 24) >>> (6 * r4)) % 2 ^ 6 = (x >>> (6 * (4 * q4 + r4))) % 2 ^ 6 := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases ht : t < 6
  · have h24 : 6 * r4 + t < 24 := by omega
    have hadd : 24 * q4 + (6 * r4 + t) = 6 * (4 * q4 + r4) + t := by ring
    simp [ht, h24, hadd]
  · simp [ht]

end Bmor10797aEngine
end
