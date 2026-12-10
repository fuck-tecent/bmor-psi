import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.CompBase1

noncomputable section

namespace F260
namespace Stream
noncomputable section
open PackedWord WheelCert HistSieve RowSieve UBound PowerEngine
abbrev LDEN : Nat := 2 ^ 28

noncomputable def S0_0 : Nat := 1260 * 4096 * M0

abbrev DMAX : Nat := 1565

abbrev knotBlock : Nat := 47156

noncomputable def knotAnchorVal : Nat := 12083694730066455879301892437510013

abbrev xPrevInit : Nat := 9995255024

abbrev KPOW : Nat := 10

abbrev KW : Nat := 1024

noncomputable def nKnotsOf (st0 : Nat) : Nat := (jhi0Const - jlo0Const) / st0 + 1

noncomputable def nChunkW (st0 : Nat) : Nat := (nKnotsOf st0 + KW - 1) / KW

noncomputable def logBLo : Nat := 512 * MicroGrid.last0 - 1

noncomputable def logBHi : Nat := 512 * (MicroGrid.last0 + 1)

noncomputable def edgeOf (a s : Nat) : Nat :=
  (a / 2 ^ 49) * (2 * 524288 ^ 2 + 2 * 524288 * s + s ^ 2) / 2 ^ 70

noncomputable def bsearchS (a d : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if edgeOf a mid < d then bsearchS a d fuel mid hi else bsearchS a d fuel lo mid

noncomputable def advAnchor (d : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, b, a =>
    if edgeOf a 256 < d then advAnchor d fuel (b + 1) (MicroGrid.nextAnchor a)
    else some (b, a)

noncomputable def buildLogDAux : Nat → Nat → Nat → List Nat → List (Nat × Int × Nat × Nat) → Option (List (Nat × Int × Nat × Nat))
  | _, _, _, [], acc => some acc.reverse
  | fuel, b, a, d :: ds, acc =>
    let mu := muW9 d
    if mu == 0 then buildLogDAux fuel b a ds acc
    else if d == 1 then buildLogDAux fuel b a ds ((1, 1, 0, 0) :: acc)
    else
      match advAnchor d fuel b a with
      | none => none
      | some (b', a') =>
        let s := bsearchS a' d 9 0 256
        if decide (b' ≤ 59000) && decide (s < 256) && decide (29 ≤ d) &&
           decide (edgeOf a' s < d) && decide (d ≤ edgeOf a' (s + 1)) then
          let lo := 512 * (256 * b' + s) - 1
          let hi := 512 * (256 * b' + s + 1)
          buildLogDAux fuel b' a' ds ((d, mu, lo, hi) :: acc)
        else none

noncomputable def buildLogD : Option (List (Nat × Int × Nat × Nat)) :=
  buildLogDAux 10000 baseBlock anchor6896 ((List.range DMAX).map (· + 1)) []

noncomputable def findFirst : Nat → (Nat → Bool) → Option Nat
  | 0, _ => none
  | n + 1, p => match findFirst n p with | some r => some r | none => if p n then some n else none

structure LongEntry where
  aLo : Nat
  aHi : Nat
  bPosLo : Nat
  bPosHi : Nat
  bNegLo : Nat
  bNegHi : Nat
  nD : Nat
  sLogLo : Nat

noncomputable def epHi (sp : ModSpec) : Nat :=
  (S0_0 / 10) * sp.eNum + (S0_0 * 110592) / (676039 * rhoDenN sp.q) + 1

noncomputable def S0Lo (sp : ModSpec) : Nat := S0_0 / sp.phi + 1

noncomputable def buildLongTableAux (sp : ModSpec) (h1Totals : List Nat) (a : Nat) :
    List (Nat × Int × Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    List (Nat × LongEntry) → Option (List (Nat × LongEntry))
  | [], _, _, _, _, _, _, _, _, _, _, acc => some acc.reverse
  | (d, mu, lLo, lHi) :: rest, aPL, aPH, aNL, aNH, bPL, bPH, bNL, bNH, nD, sLL, acc =>
    match findFirst sp.q (fun r => (d * r) % sp.q == 1) with
    | none =>
      if decide (1 < Nat.gcd d sp.q) && decide (aNH ≤ aPL) && decide (aPH - aNL < (1 : Nat) <<< 45) &&
         decide (bPH < (1 : Nat) <<< 115) && decide (bNH < (1 : Nat) <<< 115) then
        let ent : LongEntry := ⟨aPL - aNH, aPH - aNL, bPL, bPH, bNL, bNH, nD, sLL⟩
        buildLongTableAux sp h1Totals a rest aPL aPH aNL aNH bPL bPH bNL bNH nD sLL ((d, ent) :: acc)
      else none
    | some dInv =>
      let ad := (a * dInv) % sp.q
      match findFirst sp.phi (fun c' => elemIdx sp c' == ad) with
      | none => none
      | some c' =>
        let fB := h1Totals.getD c' 0
        let s0 := S0_0
        let den := 676039 * rhoDenN sp.q * d
        let qLo := (s0 * 110592) / den
        let qHi := (s0 * 110592 + den - 1) / den
        let rBLo := (s0 * LDEN * 110592 * BCUT) / (676039 * rhoDenN sp.q)
        let rBHi := rBLo + 1
        let fLo := s0 * fB * (lLo + logBLo)
        let fHi := s0 * fB * (lHi + logBHi)
        let aPL' := if mu == 1 then aPL + qLo else aPL
        let aPH' := if mu == 1 then aPH + qHi else aPH
        let aNL' := if mu == 1 then aNL else aNL + qLo
        let aNH' := if mu == 1 then aNH else aNH + qHi
        let bPL' := if mu == 1 then bPL + rBLo else bPL + fLo
        let bPH' := if mu == 1 then bPH + rBHi else bPH + fHi
        let bNL' := if mu == 1 then bNL + fLo else bNL + rBLo
        let bNH' := if mu == 1 then bNH + fHi else bNH + rBHi
        let nD' := nD + 1
        let sLL' := sLL + lLo + logBLo
        if decide (aNH' ≤ aPL') && decide (aPH' - aNL' < (1 : Nat) <<< 45) &&
           decide (bPH' < (1 : Nat) <<< 115) && decide (bNH' < (1 : Nat) <<< 115) then
          let ent : LongEntry := ⟨aPL' - aNH', aPH' - aNL', bPL', bPH', bNL', bNH', nD', sLL'⟩
          buildLongTableAux sp h1Totals a rest aPL' aPH' aNL' aNH' bPL' bPH' bNL' bNH' nD' sLL' ((d, ent) :: acc)
        else none

noncomputable def buildLongTable (sp : ModSpec) (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat) (c : Nat) :
    Option (List (Nat × LongEntry)) :=
  buildLongTableAux sp h1Totals (elemIdx sp c) logDs 0 0 0 0 0 0 0 0 0 0 []

noncomputable def sumAndWeighted4W (w L W : Nat) : Nat × Nat :=
  let n4 := (L + 3) / 4
  let s := 4 * w
  let laneM := ((1 : Nat) <<< w) - 1
  let m := repW s n4 laneM
  let d := ((1 : Nat) <<< s) - 1
  let d2 := d * d
  let q0 := (W &&& m) % d2
  let q1 := ((W >>> w) &&& m) % d2
  let q2 := ((W >>> (2 * w)) &&& m) % d2
  let q3 := ((W >>> (3 * w)) &&& m) % d2
  let C0 := q0 % d; let S0 := q0 / d
  let C1 := q1 % d; let S1 := q1 / d
  let C2 := q2 % d; let S2 := q2 / d
  let C3 := q3 % d; let S3 := q3 / d
  (C0 + C1 + C2 + C3, 4 * (S0 + S1 + S2 + S3) + C1 + 2 * C2 + 3 * C3)

noncomputable def splitRaw (cb : Nat) : Nat → Nat → Nat → List Nat
  | 0, n, W => if n = 0 then [] else [W &&& (((1 : Nat) <<< cb) - 1)]
  | fuel + 1, n, W =>
    if n = 0 then []
    else if n = 1 then [W &&& (((1 : Nat) <<< cb) - 1)]
    else
      let h := n / 2
      splitRaw cb fuel h (W &&& (((1 : Nat) <<< (cb * h)) - 1)) ++
      splitRaw cb fuel (n - h) (W >>> (cb * h))

noncomputable def sumSmallLanes (w : Nat) : Nat → Nat → Nat → Nat × Nat
  | _, 0, _ => (0, 0)
  | sBase, k + 1, x =>
    let v := x &&& (((1 : Nat) <<< w) - 1)
    let r := sumSmallLanes w (sBase + 1) k (x >>> w)
    (v + r.1, sBase * v + r.2)

structure LevelSum where
  cbL : Nat
  w0L : Nat
  cbU : Nat
  w0U : Nat
  prevK0 : Nat
  chunks : List Nat

noncomputable def emptyLevelSum : LevelSum := ⟨0, 0, 0, 0, 0, []⟩

noncomputable def summarizeLevel (st0 k sh w Hk : Nat) : LevelSum :=
  if k = 1 then
    let sw := sumAndWeighted4W w (totalLenQ sh) Hk
    ⟨sw.1, origQ sh * sw.1 + sw.2, 0, 0, 0, []⟩
  else
    let st := st0 >>> sh
    let nc := nChunkW st0
    let sLoU := jloQ sh - st + 1
    let sLoL := sLoU - k
    let lc := st * KW
    if k ≤ 6 then
      let sOff := k * origQ sh
      let pre := sLoL - sOff
      let hPre := Hk &&& (((1 : Nat) <<< (w * pre)) - 1)
      let sw := sumAndWeighted4W w pre hPre
      let cbL := sw.1
      let w0L := sOff * cbL + sw.2
      let afterL := Hk >>> (w * pre)
      let prevK0 := afterL &&& (((1 : Nat) <<< (w * k)) - 1)
      let add := sumSmallLanes w sLoL k prevK0
      let tailU := afterL >>> (w * k)
      ⟨cbL, w0L, cbL + add.1, w0L + add.2, prevK0, splitRaw (w * lc) 10 nc tailU⟩
    else
      let pad := 7 * origQ sh - sLoU
      let tailU := Hk <<< (w * pad)
      ⟨0, 0, 0, 0, 0, splitRaw (w * lc) 10 nc tailU⟩

structure LevelMasks where
  w : Nat
  st : Nat
  sh : Nat
  k : Nat
  pk : Nat
  ck : Nat
  lowMask : Nat
  topShift : Nat
  laneMask : Nat
  eMasks : List Nat
  cMasks : List (Nat × Nat)
  mW128 : Nat
  low128A : Nat
  low128B : Nat

noncomputable def mkLevelMasks (st0 k sh w : Nat) : LevelMasks :=
  let st := st0 >>> sh
  let sw := st * w
  let lc := st * KW
  let topShift := w * (lc - k)
  let lowMask := ((1 : Nat) <<< topShift) - 1
  let laneMask := repW sw KW (((1 : Nat) <<< w) - 1)
  let eMasks := if sw < 128 then mkExpandMasks 128 sw KPOW 1 else []
  let cMasks := if 128 < sw then mkCompactMasks sw 128 KW 0 KPOW else []
  let mW128 := repW 128 KW (((1 : Nat) <<< w) - 1)
  let dropA := if st = 1 then k else if k % 2 = 0 then k / 2 else k / 2 + 1
  let low128A := ((1 : Nat) <<< (128 * (KW - dropA))) - 1
  let low128B := ((1 : Nat) <<< (128 * (KW - k / 2))) - 1
  ⟨w, st, sh, k, 1 <<< sh, (1260 / k) * 4096, lowMask, topShift, laneMask, eMasks, cMasks, mW128, low128A, low128B⟩

noncomputable def toW128 (lm : LevelMasks) (x : Nat) : Nat :=
  let sw := lm.st * lm.w
  if sw < 128 then FastUnpack.expandFast 128 sw KPOW lm.eMasks x
  else if sw = 128 then x
  else compactWithMasks sw 128 0 lm.cMasks x

noncomputable def mask32W : Nat := repW 128 KW (((1 : Nat) <<< 32) - 1)

noncomputable def foldDelta (lm : LevelMasks) (raw : Nat) : Nat × Nat :=
  let w := lm.w
  let m := lm.laneMask
  if lm.st = 1 then
    (toW128 lm raw, 0)
  else if lm.st = 2 then
    let a0 := raw &&& m
    let a1 := (raw >>> w) &&& m
    (toW128 lm (a0 + a1), toW128 lm a0)
  else if lm.st = 4 then
    let a0 := raw &&& m
    let a1 := (raw >>> w) &&& m
    let a2 := (raw >>> (2 * w)) &&& m
    let a3 := (raw >>> (3 * w)) &&& m
    let dC := a0 + a1 + a2 + a3
    let dW := 3 * a0 + 2 * a1 + a2
    let z := toW128 lm (dC + (dW <<< 32))
    (z &&& mask32W, (z >>> 32) &&& mask32W)
  else
    let a0 := raw &&& m
    let a1 := (raw >>> w) &&& m
    let a2 := (raw >>> (2 * w)) &&& m
    let a3 := (raw >>> (3 * w)) &&& m
    let a4 := (raw >>> (4 * w)) &&& m
    let a5 := (raw >>> (5 * w)) &&& m
    let a6 := (raw >>> (6 * w)) &&& m
    let a7 := (raw >>> (7 * w)) &&& m
    let dC := a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7
    let dW := 7 * a0 + 6 * a1 + 5 * a2 + 4 * a3 + 3 * a4 + 2 * a5 + a6
    let z := toW128 lm (dC + (dW <<< 32))
    (z &&& mask32W, (z >>> 32) &&& mask32W)

noncomputable def delayChunk (lm : LevelMasks) (prevK rawU : Nat) : Nat × Nat :=
  let rawL := prevK + ((rawU &&& lm.lowMask) <<< (lm.w * lm.k))
  let nextPrev := rawU >>> lm.topShift
  (rawL, nextPrev)

noncomputable def expandSmallStep (w step : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x &&& (((1 : Nat) <<< w) - 1)) + (expandSmallStep w step n (x >>> step) <<< 128)

noncomputable def mask26W : Nat := repW 128 KW (((1 : Nat) <<< 26) - 1)
noncomputable def low128_1 : Nat := ((1 : Nat) <<< (128 * (KW - 1))) - 1
noncomputable def low128_2 : Nat := ((1 : Nat) <<< (128 * (KW - 2))) - 1
noncomputable def lowSW1 (w : Nat) : Nat := ((1 : Nat) <<< (8 * w * (KW - 1))) - 1
noncomputable def lowSW1_16 : Nat := lowSW1 16
noncomputable def lowSW1_17 : Nat := lowSW1 17
noncomputable def lowSW1_18 : Nat := lowSW1 18
noncomputable def lowSW1_19 : Nat := lowSW1 19
noncomputable def lowSW1_20 : Nat := lowSW1 20
noncomputable def lowSW1Tab : Nat → Nat
  | 16 => lowSW1_16 | 17 => lowSW1_17 | 18 => lowSW1_18 | 19 => lowSW1_19 | _ => lowSW1_20

noncomputable def shLane4 (w k v prevK x0 x1 x2 x3 : Nat) : Nat :=
  let c := (k + 3 - v) / 4
  let s := (4 * c + v - k) % 4
  let xs := if s = 0 then x0 else if s = 1 then x1 else if s = 2 then x2 else x3
  if c = 0 then xs
  else
    let m := if c = 1 then low128_1 else low128_2
    expandSmallStep w (4 * w) c (prevK >>> (v * w)) + ((xs &&& m) <<< (128 * c))

noncomputable def shLane8 (w k v wm m1 prevK a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  let sel (s : Nat) : Nat :=
    if s = 0 then a0 else if s = 1 then a1 else if s = 2 then a2 else if s = 3 then a3
    else if s = 4 then a4 else if s = 5 then a5 else if s = 6 then a6 else a7
  if v < k then
    ((prevK >>> (v * w)) &&& wm) + ((sel (8 + v - k) &&& m1) <<< (8 * w))
  else
    sel (v - k)

noncomputable def stepDelta (lm : LevelMasks) (prevK rawU : Nat) : (Nat × Nat) × (Nat × Nat) × Nat :=
  if lm.st = 1 then
    let dCU := toW128 lm rawU
    let dCL := expandSmallStep lm.w lm.w lm.k prevK + ((dCU &&& lm.low128A) <<< (128 * lm.k))
    ((dCU, 0), (dCL, 0), rawU >>> lm.topShift)
  else if lm.st = 2 then
    let w := lm.w
    let z := toW128 lm rawU
    let x0 := z &&& lm.mW128
    let x1 := (z >>> w) &&& lm.mW128
    let h := lm.k / 2
    if lm.k % 2 = 0 then
      let x0L := expandSmallStep w (2 * w) h prevK + ((x0 &&& lm.low128A) <<< (128 * h))
      let x1L := expandSmallStep w (2 * w) h (prevK >>> w) + ((x1 &&& lm.low128A) <<< (128 * h))
      ((x0 + x1, x0), (x0L + x1L, x0L), rawU >>> lm.topShift)
    else
      let x0L := expandSmallStep w (2 * w) (h + 1) prevK + ((x1 &&& lm.low128A) <<< (128 * (h + 1)))
      let x1L := expandSmallStep w (2 * w) h (prevK >>> w) + ((x0 &&& lm.low128B) <<< (128 * h))
      ((x0 + x1, x0), (x0L + x1L, x0L), rawU >>> lm.topShift)
  else if lm.st = 4 then
    let w := lm.w
    let z := toW128 lm rawU
    let m := lm.mW128
    let x0 := z &&& m
    let x1 := (z >>> w) &&& m
    let x2 := (z >>> (2 * w)) &&& m
    let x3 := (z >>> (3 * w)) &&& m
    let y0 := shLane4 w lm.k 0 prevK x0 x1 x2 x3
    let y1 := shLane4 w lm.k 1 prevK x0 x1 x2 x3
    let y2 := shLane4 w lm.k 2 prevK x0 x1 x2 x3
    let y3 := shLane4 w lm.k 3 prevK x0 x1 x2 x3
    ((x0 + x1 + x2 + x3, 3 * x0 + 2 * x1 + x2),
     (y0 + y1 + y2 + y3, 3 * y0 + 2 * y1 + y2),
     rawU >>> lm.topShift)
  else
    let w := lm.w
    let m := lm.laneMask
    let a0 := rawU &&& m
    let a1 := (rawU >>> w) &&& m
    let a2 := (rawU >>> (2 * w)) &&& m
    let a3 := (rawU >>> (3 * w)) &&& m
    let a4 := (rawU >>> (4 * w)) &&& m
    let a5 := (rawU >>> (5 * w)) &&& m
    let a6 := (rawU >>> (6 * w)) &&& m
    let a7 := (rawU >>> (7 * w)) &&& m
    let wm := ((1 : Nat) <<< w) - 1
    let m1 := lowSW1Tab w
    let b0 := shLane8 w lm.k 0 wm m1 prevK a0 a1 a2 a3 a4 a5 a6 a7
    let b1 := shLane8 w lm.k 1 wm m1 prevK a0 a1 a2 a3 a4 a5 a6 a7
    let b2 := shLane8 w lm.k 2 wm m1 prevK a0 a1 a2 a3 a4 a5 a6 a7
    let b3 := shLane8 w lm.k 3 wm m1 prevK a0 a1 a2 a3 a4 a5 a6 a7
    let b4 := shLane8 w lm.k 4 wm m1 prevK a0 a1 a2 a3 a4 a5 a6 a7
    let b5 := shLane8 w lm.k 5 wm m1 prevK a0 a1 a2 a3 a4 a5 a6 a7
    let b6 := shLane8 w lm.k 6 wm m1 prevK a0 a1 a2 a3 a4 a5 a6 a7
    let b7 := shLane8 w lm.k 7 wm m1 prevK a0 a1 a2 a3 a4 a5 a6 a7
    let dCU := a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7
    let dWU := 7 * a0 + 6 * a1 + 5 * a2 + 4 * a3 + 3 * a4 + 2 * a5 + a6
    let dCL := b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7
    let dWL := 7 * b0 + 6 * b1 + 5 * b2 + 4 * b3 + 3 * b4 + 2 * b5 + b6
    let z := toW128 lm (dCU + (dWU <<< 26) + (dCL <<< 52) + (dWL <<< 78))
    ((z &&& mask26W, (z >>> 26) &&& mask26W),
     ((z >>> 52) &&& mask26W, (z >>> 78) &&& mask26W),
     rawU >>> lm.topShift)

noncomputable def capP (p : Nat) : Nat := (1 : Nat) <<< (128 * (1 <<< p))

noncomputable def onesP (p : Nat) : Nat := (capP p - 1) / (rad128 - 1)

noncomputable def grdP (p : Nat) : Nat := onesP p * ((1 : Nat) <<< 127)

noncomputable def maskP (p : Nat) : Nat := capP p - 1

noncomputable def onesTab : Nat → Nat
  | 0 => onesP 0 | 1 => onesP 1 | 2 => onesP 2 | 3 => onesP 3
  | 4 => onesP 4 | 5 => onesP 5 | 6 => onesP 6 | 7 => onesP 7
  | 8 => onesP 8 | 9 => onesP 9 | _ => onesP 10

noncomputable def grdTab : Nat → Nat
  | 0 => grdP 0 | 1 => grdP 1 | 2 => grdP 2 | 3 => grdP 3
  | 4 => grdP 4 | 5 => grdP 5 | 6 => grdP 6 | 7 => grdP 7
  | 8 => grdP 8 | 9 => grdP 9 | _ => grdP 10

noncomputable def halfMaskTab : Nat → Nat
  | 0 => maskP 0 | 1 => maskP 1 | 2 => maskP 2 | 3 => maskP 3
  | 4 => maskP 4 | 5 => maskP 5 | 6 => maskP 6 | 7 => maskP 7
  | 8 => maskP 8 | 9 => maskP 9 | _ => maskP 10

noncomputable def allLeP (p a b : Nat) : Bool :=
  let g := grdTab p
  ((g + b - a) &&& g) == g

noncomputable def mkIdxMask10 (b : Nat) : Nat :=
  let blk := 1 <<< b
  let half := ((1 : Nat) <<< (128 * blk)) - 1
  repW (128 * (2 * blk)) (1 <<< (9 - b)) (half <<< (128 * blk))

noncomputable def iM0 : Nat := mkIdxMask10 0

noncomputable def iM1 : Nat := mkIdxMask10 1

noncomputable def iM2 : Nat := mkIdxMask10 2

noncomputable def iM3 : Nat := mkIdxMask10 3

noncomputable def iM4 : Nat := mkIdxMask10 4

noncomputable def iM5 : Nat := mkIdxMask10 5

noncomputable def iM6 : Nat := mkIdxMask10 6

noncomputable def iM7 : Nat := mkIdxMask10 7

noncomputable def iM8 : Nat := mkIdxMask10 8

noncomputable def iM9 : Nat := mkIdxMask10 9

noncomputable def iMTab : Nat → Nat
  | 0 => iM0 | 1 => iM1 | 2 => iM2 | 3 => iM3 | 4 => iM4
  | 5 => iM5 | 6 => iM6 | 7 => iM7 | 8 => iM8 | _ => iM9

noncomputable def mulIdxP : Nat → Nat → Nat
  | 0, _ => 0
  | p + 1, W => mulIdxP p W + ((W &&& iMTab p) <<< p)

noncomputable def laneW (W u : Nat) : Nat := (W >>> (128 * u)) &&& (rad128 - 1)

noncomputable def shiftPrevW (xPrev W : Nat) : Nat := ((W <<< 128) &&& halfMaskTab KPOW) + xPrev

noncomputable def shiftNextW (W xNext : Nat) : Nat := (W >>> 128) + (xNext <<< (128 * (KW - 1)))

noncomputable def g0Lane (s : Nat) : Nat := 2 * 524288 ^ 2 + 2 * 524288 * s + s ^ 2

noncomputable def mkGKnot (step : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mkGKnot step n + (g0Lane (step * n) <<< (128 * n))

noncomputable def gKnot2 : Nat := mkGKnot 2 128

noncomputable def gKnot4 : Nat := mkGKnot 4 64

noncomputable def gKnot8 : Nat := mkGKnot 8 32

noncomputable def gKnot16 : Nat := mkGKnot 16 16

noncomputable def gKnot32 : Nat := mkGKnot 32 8

noncomputable def gKnot64 : Nat := mkGKnot 64 4

noncomputable def mask40Of (n : Nat) : Nat := (((1 : Nat) <<< (128 * n) - 1) / (rad128 - 1)) * ((1 : Nat) <<< 40 - 1)

noncomputable def maskW40 : Nat := onesP KPOW * ((1 : Nat) <<< 40 - 1)

noncomputable def node0BlockZero (a : Nat) : Nat := ((a >>> 80) * 1048577) >>> 20

noncomputable def microBlocksTree (gK m m40 : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, a =>
    if decide (a < (1 : Nat) <<< 118) then
      some (MicroGrid.nextAnchor a, ((gK * (a >>> 49)) >>> 70) &&& m40)
    else none
  | d + 1, a =>
    match microBlocksTree gK m m40 d a with
    | none => none
    | some (a1, lo) =>
      match microBlocksTree gK m m40 d a1 with
      | none => none
      | some (a2, hi) => some (a2, lo + (hi <<< (128 * m * (1 <<< d))))

noncomputable def microNodeW (step0 a : Nat) : Option (Nat × Nat) :=
  let res :=
    if step0 = 2 then microBlocksTree gKnot2 128 (mask40Of 128) 3 a
    else if step0 = 4 then microBlocksTree gKnot4 64 (mask40Of 64) 4 a
    else if step0 = 8 then microBlocksTree gKnot8 32 (mask40Of 32) 5 a
    else if step0 = 16 then microBlocksTree gKnot16 16 (mask40Of 16) 6 a
    else if step0 = 32 then microBlocksTree gKnot32 8 (mask40Of 8) 7 a
    else microBlocksTree gKnot64 4 (mask40Of 4) 8 a
  match res with
  | none => none
  | some (a', eAll) => some (a', ((eAll * 1048577) >>> 20) &&& maskW40)

noncomputable def checkKnotValid : Nat → Nat → Nat → Nat → Bool
  | _, 0, _, _ => true
  | 0, _, X, Xprev => decide (Xprev ≤ X) && decide (7000000000 ≤ X) && decide (X ≤ XMAX)
  | p + 1, validCnt, X, Xprev =>
    let w := 1 <<< (p + 1)
    if validCnt == w then
      let x0 := X &&& (rad128 - 1)
      let xLast := X >>> (128 * (w - 1))
      allLeP (p + 1) Xprev X && decide (7000000000 ≤ x0) && decide (xLast ≤ XMAX)
    else
      let half := 1 <<< p
      let sh := 128 * half
      let hm := halfMaskTab p
      let loCnt := min validCnt half
      let hiCnt := validCnt - loCnt
      checkKnotValid p loCnt (X &&& hm) (Xprev &&& hm) &&
      checkKnotValid p hiCnt (X >>> sh) (Xprev >>> sh)

structure KnotChunk where
  validCnt : Nat
  j0Base : Nat
  X : Nat
  mulX : Nat
  Xprev : Nat
  Xnext : Nat
  deriving DecidableEq

noncomputable def buildKnotChunksAux (step0 : Nat) : Nat → Nat → Nat → Nat → Nat → List KnotChunk → Option (List KnotChunk)
  | 0, _, _, _, _, acc => some acc.reverse
  | rem + 1, j0Base, remKnots, a, xPrev, acc =>
    match microNodeW step0 a with
    | none => none
    | some (aNext, X) =>
      let vc := min remKnots KW
      let Xp := shiftPrevW xPrev X
      let Xn := shiftNextW X (node0BlockZero aNext)
      if checkKnotValid KPOW vc X Xp then
        let lastOk := if rem = 0 then decide (XHI ≤ laneW X (vc - 1)) else true
        if lastOk then
          let kc : KnotChunk := ⟨vc, j0Base, X, mulIdxP KPOW X, Xp, Xn⟩
          let xLast := X >>> (128 * (KW - 1))
          buildKnotChunksAux step0 rem (j0Base + step0 * KW) (remKnots - vc) aNext xLast (kc :: acc)
        else none
      else none

noncomputable def buildKnotChunks (step0 : Nat) : Option (List KnotChunk) :=
  buildKnotChunksAux step0 (nChunkW step0) jlo0Const (nKnotsOf step0) knotAnchorVal xPrevInit []

noncomputable def advanceLong (dCap : Nat) : LongEntry → List (Nat × LongEntry) → LongEntry × List (Nat × LongEntry)
  | cur, [] => (cur, [])
  | cur, (dNext, eNext) :: rest =>
    if Nat.ble dNext dCap then advanceLong dCap eNext rest else (cur, (dNext, eNext) :: rest)

noncomputable def knotOk0 (sp : ModSpec) (ent : LongEntry) (j0 x xPrev xNext sqPrev sqCur
    alP alN blP blN ahP ahN bhP bhN scLP scLN scHP scHN errVal : Nat) : Prop :=
  let s0p := S0_0 / sp.phi
  let lLo := 512 * j0 + 255 - LDEN
  let lHi := 512 * j0 + 257 - LDEN
  let shLoP := (scLP + j0 * alP + blP) <<< 28
  let shLoN := (scLN + j0 * alN + blN) <<< 28
  let shHiP := (scHP + j0 * ahP + bhP) <<< 28
  let shHiN := (scHN + j0 * ahN + bhN) <<< 28
  ((S0Lo sp * xNext) <<< 28) + shLoN + ent.bNegHi + errVal ≤
    shLoP + ent.aLo * (lLo * x) + ent.bPosLo + ((4 * S0_0 * sqCur) <<< 28) ∧
  shHiP + ent.aHi * (lHi * x) + ent.bPosHi + errVal + ((250 * S0_0) <<< 28) ≤
    ((s0p * xPrev) <<< 28) + shHiN + ent.bNegLo + ((4 * S0_0 * sqPrev) <<< 28)

noncomputable def bsearchJump (X dNext : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo + 1
  | fuel + 1, lo, hi =>
    if Nat.ble hi (lo + 1) then lo + 1
    else
      let mid := (lo + hi) >>> 1
      if Nat.ble (laneW X mid / (BCUT + 1) + 1) dNext then bsearchJump X dNext fuel mid hi
      else bsearchJump X dNext fuel lo mid

noncomputable def sqrtEst (x : Nat) : Nat :=
  let s0 := if Nat.ble ((1 : Nat) <<< 35) x then 262144 else 131072
  let s1 := (s0 + x / s0) >>> 1
  let s2 := (s1 + x / s1) >>> 1
  let s3 := (s2 + x / s2) >>> 1
  if Nat.ble (s3 * s3) x then s3
  else
    let s4 := (s3 + x / s3) >>> 1
    if Nat.ble (s4 * s4) x then s4 else 0

noncomputable def checkOneSeg (sp : ModSpec) (step0 n j0 xp0 X xlLo lLoB shLoP shHiP rHiB : Nat) (cur : LongEntry) : Bool :=
  let x0 := X &&& (rad128 - 1)
  let errCh := epHi sp * (2 * cur.nD * (512 * (j0 + (n - 1) * step0) + 257) - cur.sLogLo)
  if Nat.ble (errCh + 1) ((1 : Nat) <<< 100) && Nat.ble (cur.aLo + 1) ((1 : Nat) <<< 45) &&
     Nat.ble (cur.bPosLo + 1) ((1 : Nat) <<< 115) && Nat.ble (cur.bNegLo + 1) ((1 : Nat) <<< 115) then
    let o := if Nat.beq n KW then onesTab KPOW else onesTab KPOW >>> (128 * (KW - n))
    let g := o <<< 127
    let sqC := sqrtEst x0
    let sqP := sqrtEst xp0
    let xlH := xlLo + (X <<< 1)
    let lhsLo := lLoB + o * (cur.bNegHi + errCh)
    let rhsLo := shLoP + cur.aLo * xlLo + o * (cur.bPosLo + ((4 * S0_0 * sqC) <<< 28))
    let lhsHi := shHiP + cur.aHi * xlH + o * (cur.bPosHi + errCh + ((250 * S0_0) <<< 28))
    let rhsHi := rHiB + o * (cur.bNegLo + ((4 * S0_0 * sqP) <<< 28))
    Nat.beq ((g + rhsLo - lhsLo) &&& g) g && Nat.beq ((g + rhsHi - lhsHi) &&& g) g
  else false

noncomputable def checkConstSeg (sp : ModSpec) (step0 : Nat) (cur : LongEntry) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, n, j0, xp0, X, xlLo, lLoB, shLoP, shHiP, rHiB =>
    if checkOneSeg sp step0 n j0 xp0 X xlLo lLoB shLoP shHiP rHiB cur then true
    else if Nat.ble n 1 then false
    else
      let h := n >>> 1
      let sh := 128 * h
      let m := ((1 : Nat) <<< sh) - 1
      if checkConstSeg sp step0 cur fuel h j0 xp0
          (X &&& m) (xlLo &&& m) (lLoB &&& m) (shLoP &&& m) (shHiP &&& m) (rHiB &&& m) then
        checkConstSeg sp step0 cur fuel (n - h) (j0 + step0 * h) (laneW X (h - 1))
          (X >>> sh) (xlLo >>> sh) (lLoB >>> sh) (shLoP >>> sh) (shHiP >>> sh) (rHiB >>> sh)
      else false

structure ChunkPrep where
  xlLo : Nat
  s0pXn : Nat
  s0pXp : Nat
  segs : List (Nat × Nat)

noncomputable def lookupSeg (d : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (d0, idx) :: rest => if Nat.beq d0 d then some idx else lookupSeg d rest

noncomputable def mkChunkPrep (sp : ModSpec) (_logDs : List (Nat × Int × Nat × Nat)) (kc : KnotChunk) : ChunkPrep :=
  let st0 := sp.st0
  let s0p := S0_0 / sp.phi
  ⟨(512 * kc.j0Base + 255 - LDEN) * kc.X + 512 * st0 * kc.mulX,
   (S0Lo sp * kc.Xnext) <<< 28,
   (s0p * kc.Xprev) <<< 28,
   []⟩

noncomputable def pickSeg (X : Nat) (segs : List (Nat × Nat)) (dNext off n : Nat) : Nat :=
  match lookupSeg dNext segs with
  | some idx => idx - off
  | none => bsearchJump X dNext 10 0 n

noncomputable def checkJumpLoop (sp : ModSpec) (step0 : Nat) (segs : List (Nat × Nat)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    LongEntry → List (Nat × LongEntry) → Option (LongEntry × List (Nat × LongEntry))
  | 0, 0, _, _, _, _, _, _, _, _, _, cur, rem => some (cur, rem)
  | 0, _ + 1, _, _, _, _, _, _, _, _, _, _, _ => none
  | _ + 1, 0, _, _, _, _, _, _, _, _, _, cur, rem => some (cur, rem)
  | fuel + 1, n' + 1, off, j0, xp0, X, xlLo, lLoB, shLoP, shHiP, rHiB, cur, rem =>
    let n := n' + 1
    let d0 := (X &&& (rad128 - 1)) / (BCUT + 1)
    let (cur1, rem1) := advanceLong d0 cur rem
    match rem1 with
    | [] =>
      if checkConstSeg sp step0 cur1 11 n j0 xp0 X xlLo lLoB shLoP shHiP rHiB then
        some (cur1, [])
      else none
    | (dNext, _) :: _ =>
      let dHi := (X >>> (128 * (n - 1))) / (BCUT + 1)
      if Nat.ble (dHi + 1) dNext then
        if checkConstSeg sp step0 cur1 11 n j0 xp0 X xlLo lLoB shLoP shHiP rHiB then
          some (cur1, rem1)
        else none
      else
        let seg := pickSeg X segs dNext off n
        if Nat.ble 1 seg && Nat.ble (seg + 1) n &&
           Nat.ble (laneW X (seg - 1) / (BCUT + 1) + 1) dNext then
          let sh := 128 * seg
          let m := ((1 : Nat) <<< sh) - 1
          if checkConstSeg sp step0 cur1 11 seg j0 xp0
              (X &&& m) (xlLo &&& m) (lLoB &&& m) (shLoP &&& m) (shHiP &&& m) (rHiB &&& m) then
            checkJumpLoop sp step0 segs fuel (n - seg) (off + seg) (j0 + step0 * seg) (laneW X (seg - 1))
              (X >>> sh) (xlLo >>> sh) (lLoB >>> sh) (shLoP >>> sh) (shHiP >>> sh) (rHiB >>> sh)
              cur1 rem1
          else none
        else none

noncomputable def checkTopChunk (sp : ModSpec) (step0 scLP scLN scHP scHN : Nat) (kc : KnotChunk) (p : ChunkPrep)
    (alP alN blP blN ahP ahN bhP bhN : Nat)
    (cur : LongEntry) (rem : List (Nat × LongEntry)) : Option (LongEntry × List (Nat × LongEntry)) :=
  let vc := kc.validCnt
  if Nat.beq vc 0 then some (cur, rem)
  else
    let o := onesTab KPOW
    let j0 := kc.j0Base
    let xlLo := p.xlLo
    let shLoP := (o * scLP + j0 * alP + step0 * mulIdxP KPOW alP + blP) <<< 28
    let shLoN := (o * scLN + j0 * alN + step0 * mulIdxP KPOW alN + blN) <<< 28
    let shHiP := (o * scHP + j0 * ahP + step0 * mulIdxP KPOW ahP + bhP) <<< 28
    let shHiN := (o * scHN + j0 * ahN + step0 * mulIdxP KPOW ahN + bhN) <<< 28
    let lLoB := p.s0pXn + shLoN
    let rHiB := p.s0pXp + shHiN
    let xp0 := kc.Xprev &&& (rad128 - 1)
    if Nat.beq vc KW then
      checkJumpLoop sp step0 p.segs KW vc 0 j0 xp0 kc.X xlLo lLoB shLoP shHiP rHiB cur rem
    else
      let m := ((1 : Nat) <<< (128 * vc)) - 1
      checkJumpLoop sp step0 p.segs KW vc 0 j0 xp0
        (kc.X &&& m) (xlLo &&& m) (lLoB &&& m) (shLoP &&& m) (shHiP &&& m) (rHiB &&& m) cur rem

noncomputable def pfx1W (W : Nat) : Nat × Nat :=
  let d := rad128 - 1
  let t := W % d
  (t, ((t <<< (128 * KW)) - W) / d)

noncomputable def pfx2W (W : Nat) : Nat × Nat × Nat × Nat :=
  let d := rad128 - 1
  let t1 := W % d
  let p1 := ((t1 <<< (128 * KW)) - W) / d
  let t2 := p1 % d
  let p2 := ((t2 <<< (128 * KW)) - p1) / d
  let p2' := (p2 <<< 128) &&& halfMaskTab KPOW
  (t1, t2 - t1, p1, p2')

structure ClassMasks6 where
  m2 : LevelMasks
  m3 : LevelMasks
  m4 : LevelMasks
  m5 : LevelMasks
  m6 : LevelMasks
  m7 : LevelMasks

noncomputable def checkClassStream (sp : ModSpec) (cm : ClassMasks6) :
    List KnotChunk → List ChunkPrep → LongEntry → List (Nat × LongEntry) →
    Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat →
    List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | kc :: kcs, p :: preps, cur, rem, scLP, scLN, scHP, scHN,
      p2, p3, p4, p5, p6, p7, c2s, c3s, c4s, c5s, c6s, c7s =>
    if !(Nat.ble (scLP + 1) ((1 : Nat) <<< 94) && Nat.ble (scLN + 1) ((1 : Nat) <<< 94) &&
         Nat.ble (scHP + 1) ((1 : Nat) <<< 94) && Nat.ble (scHN + 1) ((1 : Nat) <<< 94)) then false
    else
      let sd2 := stepDelta cm.m2 p2 (c2s.headD 0)
      let sd3 := stepDelta cm.m3 p3 (c3s.headD 0)
      let sd4 := stepDelta cm.m4 p4 (c4s.headD 0)
      let sd5 := stepDelta cm.m5 p5 (c5s.headD 0)
      let sd6 := stepDelta cm.m6 p6 (c6s.headD 0)
      let sd7 := stepDelta cm.m7 p7 (c7s.headD 0)
      let dCU2 := sd2.1.1; let dWU2 := sd2.1.2; let dCL2 := sd2.2.1.1; let dWL2 := sd2.2.1.2; let p2' := sd2.2.2
      let dCU3 := sd3.1.1; let dWU3 := sd3.1.2; let dCL3 := sd3.2.1.1; let dWL3 := sd3.2.1.2; let p3' := sd3.2.2
      let dCU4 := sd4.1.1; let dWU4 := sd4.1.2; let dCL4 := sd4.2.1.1; let dWL4 := sd4.2.1.2; let p4' := sd4.2.2
      let dCU5 := sd5.1.1; let dWU5 := sd5.1.2; let dCL5 := sd5.2.1.1; let dWL5 := sd5.2.1.2; let p5' := sd5.2.2
      let dCU6 := sd6.1.1; let dWU6 := sd6.1.2; let dCL6 := sd6.2.1.1; let dWL6 := sd6.2.1.2; let p6' := sd6.2.2
      let dCU7 := sd7.1.1; let dWU7 := sd7.1.2; let dCL7 := sd7.2.1.1; let dWL7 := sd7.2.1.2; let p7' := sd7.2.2
      let k4096 := 1260 * 4096; let k4097 := 1260 * 4097
      let dOddL  := cm.m3.ck * dCL3 + cm.m5.ck * dCL5 + cm.m7.ck * dCL7
      let dEvenU := cm.m2.ck * dCU2 + cm.m4.ck * dCU4 + cm.m6.ck * dCU6
      let dOddU  := cm.m3.ck * dCU3 + cm.m5.ck * dCU5 + cm.m7.ck * dCU7
      let dEvenL := cm.m2.ck * dCL2 + cm.m4.ck * dCL4 + cm.m6.ck * dCL6
      let qLoPos := cm.m2.pk * cm.m2.ck * dWU2 + cm.m4.pk * cm.m4.ck * dWU4 + cm.m6.pk * cm.m6.ck * dWU6
      let qLoNeg := cm.m3.pk * (k4097 * dCL3 + cm.m3.ck * dWL3) +
                    cm.m5.pk * (k4097 * dCL5 + cm.m5.ck * dWL5) +
                    cm.m7.pk * (k4097 * dCL7 + cm.m7.ck * dWL7) +
                    cm.m2.pk * k4096 * dCU2 + cm.m4.pk * k4096 * dCU4 + cm.m6.pk * k4096 * dCU6
      let qHiPos := cm.m3.pk * k4096 * dCU3 + cm.m5.pk * k4096 * dCU5 + cm.m7.pk * k4096 * dCU7 +
                    cm.m2.pk * (k4097 * dCL2 + cm.m2.ck * dWL2) +
                    cm.m4.pk * (k4097 * dCL4 + cm.m4.ck * dWL4) +
                    cm.m6.pk * (k4097 * dCL6 + cm.m6.ck * dWL6)
      let qHiNeg := cm.m3.pk * cm.m3.ck * dWU3 + cm.m5.pk * cm.m5.ck * dWU5 + cm.m7.pk * cm.m7.ck * dWU7
      let (t1OL, t2OL, p1OL, p2OL) := pfx2W dOddL
      let (t1EU, t2EU, p1EU, p2EU) := pfx2W dEvenU
      let (t1OU, t2OU, p1OU, p2OU) := pfx2W dOddU
      let (t1EL, t2EL, p1EL, p2EL) := pfx2W dEvenL
      let (tqLP, pqLP) := pfx1W qLoPos
      let (tqLN, pqLN) := pfx1W qLoNeg
      let (tqHP, pqHP) := pfx1W qHiPos
      let (tqHN, pqHN) := pfx1W qHiNeg
      let st0 := sp.st0
      let blP := st0 * p2EU + pqLP
      let blN := st0 * p2OL + pqLN
      let bhP := st0 * p2EL + pqHP
      let bhN := st0 * p2OU + pqHN
      match checkTopChunk sp st0 scLP scLN scHP scHN kc p
          p1OL p1EU blP blN p1OU p1EL bhP bhN cur rem with
      | none => false
      | some (cur', rem') =>
        let j0Last := kc.j0Base + st0 * (KW - 1)
        let scLP' := scLP + j0Last * t1OL + st0 * t2EU + tqLP
        let scLN' := scLN + j0Last * t1EU + st0 * t2OL + tqLN
        let scHP' := scHP + j0Last * t1OU + st0 * t2EL + tqHP
        let scHN' := scHN + j0Last * t1EL + st0 * t2OU + tqHN
        checkClassStream sp cm kcs preps cur' rem' scLP' scLN' scHP' scHN'
          p2' p3' p4' p5' p6' p7'
          c2s.tail c3s.tail c4s.tail c5s.tail c6s.tail c7s.tail

noncomputable def checkOneClass (sp : ModSpec) (cm : ClassMasks6) (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat)
    (l1 l2 l3 l4 l5 l6 l7 : List LevelSum) (c : Nat) : Bool :=
  match buildLongTable sp logDs h1Totals c with
  | none => false
  | some [] => false
  | some ((_, e0) :: rest) =>
    let s1 := l1.getD c emptyLevelSum
    let s2 := l2.getD c emptyLevelSum
    let s3 := l3.getD c emptyLevelSum
    let s4 := l4.getD c emptyLevelSum
    let s5 := l5.getD c emptyLevelSum
    let s6 := l6.getD c emptyLevelSum
    let s7 := l7.getD c emptyLevelSum
    let k4096 := 1260 * 4096
    let p1 := 1 <<< shOf sp 1
    let scLP := p1 * k4096 * s1.w0L +
      cm.m3.pk * cm.m3.ck * s3.w0L + cm.m5.pk * cm.m5.ck * s5.w0L + cm.m7.pk * cm.m7.ck * s7.w0L
    let scLN := p1 * 1260 * s1.cbL +
      cm.m2.pk * (cm.m2.ck * s2.w0U + k4096 * s2.cbU) + cm.m3.pk * 1260 * s3.cbL +
      cm.m4.pk * (cm.m4.ck * s4.w0U + k4096 * s4.cbU) + cm.m5.pk * 1260 * s5.cbL +
      cm.m6.pk * (cm.m6.ck * s6.w0U + k4096 * s6.cbU) + cm.m7.pk * 1260 * s7.cbL
    let scHP := p1 * (k4096 * s1.w0L + k4096 * s1.cbL) +
      cm.m2.pk * 1260 * s2.cbL + cm.m3.pk * (cm.m3.ck * s3.w0U + k4096 * s3.cbU) +
      cm.m4.pk * 1260 * s4.cbL + cm.m5.pk * (cm.m5.ck * s5.w0U + k4096 * s5.cbU) +
      cm.m6.pk * 1260 * s6.cbL + cm.m7.pk * (cm.m7.ck * s7.w0U + k4096 * s7.cbU)
    let scHN := cm.m2.pk * cm.m2.ck * s2.w0L + cm.m4.pk * cm.m4.ck * s4.w0L + cm.m6.pk * cm.m6.ck * s6.w0L
    checkClassStream sp cm kcs preps e0 rest scLP scLN scHP scHN
      s2.prevK0 s3.prevK0 s4.prevK0 s5.prevK0 s6.prevK0 s7.prevK0
      s2.chunks s3.chunks s4.chunks s5.chunks s6.chunks s7.chunks

noncomputable def mkModMasks (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat) : ClassMasks6 :=
  ⟨mkLevelMasks sp.st0 2 (shOf sp 2) w2,
   mkLevelMasks sp.st0 3 (shOf sp 3) w3,
   mkLevelMasks sp.st0 4 (shOf sp 4) w4,
   mkLevelMasks sp.st0 5 (shOf sp 5) w5,
   mkLevelMasks sp.st0 6 (shOf sp 6) w6,
   mkLevelMasks sp.st0 7 (shOf sp 7) w7⟩

noncomputable def mkH1Totals (sp : ModSpec) (l1 : List LevelSum) : List Nat :=
  (List.range sp.phi).map fun c =>
    (if elemIdx sp c == 1 then 1 else 0) + (l1.getD c emptyLevelSum).cbL

noncomputable def checkClassLoop (sp : ModSpec) (cm : ClassMasks6) (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat)
    (l1 l2 l3 l4 l5 l6 l7 : List LevelSum) (i : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    if checkOneClass sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 i then
      checkClassLoop sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 (i + 1) r
    else false

noncomputable def checkClassRange (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat) (kcs : List KnotChunk)
    (logDs : List (Nat × Int × Nat × Nat))
    (l1 l2 l3 l4 l5 l6 l7 : List LevelSum) (lo cnt : Nat) : Bool :=
  let cm := mkModMasks sp w2 w3 w4 w5 w6 w7
  let preps := kcs.map (mkChunkPrep sp logDs)
  let h1Totals := mkH1Totals sp l1
  checkClassLoop sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 lo cnt

noncomputable def summarizeTail (st0 k sh w Hk : Nat) : List Nat :=
  if k = 1 then
    let sw := sumAndWeighted4W w (totalLenQ sh) Hk
    [sw.1, origQ sh * sw.1 + sw.2]
  else
    let st := st0 >>> sh
    let sLoU := jloQ sh - st + 1
    let sLoL := sLoU - k
    if k ≤ 6 then
      let sOff := k * origQ sh
      let pre := sLoL - sOff
      let hPre := Hk &&& (((1 : Nat) <<< (w * pre)) - 1)
      let sw := sumAndWeighted4W w pre hPre
      let cbL := sw.1
      let w0L := sOff * cbL + sw.2
      let afterL := Hk >>> (w * pre)
      let prevK0 := afterL &&& (((1 : Nat) <<< (w * k)) - 1)
      let add := sumSmallLanes w sLoL k prevK0
      let tailU := afterL >>> (w * k)
      [cbL, w0L, cbL + add.1, w0L + add.2, prevK0, tailU]
    else
      [Hk]

noncomputable def uTail (st0 sh w : Nat) : List Nat → LevelSum
  | [cbL, w0L] => ⟨cbL, w0L, 0, 0, 0, []⟩
  | [cbL, w0L, cbU, w0U, prevK0, tailU] =>
    let st := st0 >>> sh
    ⟨cbL, w0L, cbU, w0U, prevK0, splitRaw (w * (st * KW)) 10 (nChunkW st0) tailU⟩
  | [hk] =>
    let st := st0 >>> sh
    let sLoU := jloQ sh - st + 1
    let pad := 7 * origQ sh - sLoU
    ⟨0, 0, 0, 0, 0, splitRaw (w * (st * KW)) 10 (nChunkW st0) (hk <<< (w * pad))⟩
  | _ => emptyLevelSum

noncomputable def runBatchTail (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) (ks : List Nat)
    (inc1 : Bool) : List (List (List Nat)) :=
  (evalModBatch sp rows sh w ks inc1 (summarizeTail sp.st0)).map (fun p => [p.1] :: p.2)

noncomputable def runBatchTailH1 (sp : ModSpec) (h1s : List Nat) (sh w : Nat) (ks : List Nat)
    (inc1 : Bool) : List (List (List Nat)) :=
  (evalModBatchH1 sp h1s sh w ks inc1 (summarizeTail sp.st0)).map (fun p => [p.1] :: p.2)

noncomputable def lookupTail (st0 sh w k : Nat) : List (List (List Nat)) → Option (List LevelSum)
  | [] => none
  | ([k0] :: xs) :: rest => if k0 = k then some (xs.map (uTail st0 sh w)) else lookupTail st0 sh w k rest
  | _ :: rest => lookupTail st0 sh w k rest

noncomputable def checkClassRangeAuto (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat)
    (logDs : List (Nat × Int × Nat × Nat))
    (l1 l2 l3 l4 l5 l6 l7 : List LevelSum) (lo cnt : Nat) : Bool :=
  match buildKnotChunks sp.st0 with
  | none => false
  | some kcs => checkClassRange sp w2 w3 w4 w5 w6 w7 kcs logDs l1 l2 l3 l4 l5 l6 l7 lo cnt

noncomputable def checkClassPairAuto (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat)
    (logDs : List (Nat × Int × Nat × Nat))
    (l1 l2 l3 l4 l5 l6 l7 : List LevelSum) (lo0 cnt0 lo1 cnt1 : Nat) : Bool :=
  match buildKnotChunks sp.st0 with
  | none => false
  | some kcs =>
    let cm := mkModMasks sp w2 w3 w4 w5 w6 w7
    let preps := kcs.map (mkChunkPrep sp logDs)
    let h1Totals := mkH1Totals sp l1
    checkClassLoop sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 lo0 cnt0 &&
    checkClassLoop sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 lo1 cnt1

abbrev coc_pk (sp : ModSpec) (k : Nat) : Nat := (1 : Nat) <<< shOf sp k

abbrev coc_ck (k : Nat) : Nat := (1260 / k) * 4096

noncomputable def joinRaw (cb : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | _, [x] => x
  | 0, x :: _ => x
  | fuel + 1, xs =>
    let h := xs.length / 2
    joinRaw cb fuel (xs.take h) + (joinRaw cb fuel (xs.drop h) <<< (cb * h))

noncomputable def fold8Ch (w m : Nat) (cm25 : List (Nat × Nat)) (raw : Nat) : Nat × Nat :=
  let a0 := raw &&& m
  let a1 := (raw >>> w) &&& m
  let a2 := (raw >>> (2 * w)) &&& m
  let a3 := (raw >>> (3 * w)) &&& m
  let a4 := (raw >>> (4 * w)) &&& m
  let a5 := (raw >>> (5 * w)) &&& m
  let a6 := (raw >>> (6 * w)) &&& m
  let a7 := (raw >>> (7 * w)) &&& m
  let dC := a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7
  let dW := 7 * a0 + 6 * a1 + 5 * a2 + 4 * a3 + 3 * a4 + 2 * a5 + a6
  (compactWithMasks (8 * w) 25 0 cm25 dC, compactWithMasks (8 * w) 25 0 cm25 dW)

noncomputable def foldChunks8 (w k m lowMask topShift : Nat) (cm25 : List (Nat × Nat)) :
    Nat → List Nat → List Nat × List Nat × List Nat × List Nat
  | _, [] => ([], [], [], [])
  | prevK, ch :: rest =>
    let rawL := prevK + ((ch &&& lowMask) <<< (w * k))
    let (cU, wU) := fold8Ch w m cm25 ch
    let (cL, wL) := fold8Ch w m cm25 rawL
    let (cUs, wUs, cLs, wLs) := foldChunks8 w k m lowMask topShift cm25 (ch >>> topShift) rest
    (cU :: cUs, wU :: wUs, cL :: cLs, wL :: wLs)

inductive FoldSum where
  | raw (s : LevelSum)
  | f8 (cbL w0L cbU w0U : Nat) (cUs wUs cLs wLs : List Nat)

noncomputable def emptyFoldSum : FoldSum := .raw emptyLevelSum

noncomputable def FoldSum.cbL : FoldSum → Nat | .raw s => s.cbL | .f8 a _ _ _ _ _ _ _ => a

noncomputable def FoldSum.w0L : FoldSum → Nat | .raw s => s.w0L | .f8 _ b _ _ _ _ _ _ => b

noncomputable def FoldSum.cbU : FoldSum → Nat | .raw s => s.cbU | .f8 _ _ c _ _ _ _ _ => c

noncomputable def FoldSum.w0U : FoldSum → Nat | .raw s => s.w0U | .f8 _ _ _ d _ _ _ _ => d

inductive LvlStream where
  | raw (prevK : Nat) (cs : List Nat)
  | f8 (cUs wUs cLs wLs : List Nat)

noncomputable def FoldSum.toStream : FoldSum → LvlStream
  | .raw s => .raw s.prevK0 s.chunks
  | .f8 _ _ _ _ a b c d => .f8 a b c d

noncomputable def uFold8 (st0 : Nat) : List Nat → FoldSum
  | [cbL, w0L, cbU, w0U, cU, wU, cL, wL] =>
    let nc := nChunkW st0
    let sp := splitRaw (25 * KW) 10 nc
    .f8 cbL w0L cbU w0U (sp cU) (sp wU) (sp cL) (sp wL)
  | _ => emptyFoldSum

noncomputable def stepStream (lm : LevelMasks) (e25 : List Nat) : LvlStream → (Nat × Nat) × (Nat × Nat) × LvlStream
  | .raw prevK cs =>
    let sd := stepDelta lm prevK (cs.headD 0)
    (sd.1, sd.2.1, .raw sd.2.2 cs.tail)
  | .f8 cUs wUs cLs wLs =>
    let ex := FastUnpack.expandFast 128 25 KPOW e25
    ((ex (cUs.headD 0), ex (wUs.headD 0)),
     (ex (cLs.headD 0), ex (wLs.headD 0)),
     .f8 cUs.tail wUs.tail cLs.tail wLs.tail)

noncomputable def checkClassStreamF8 (sp : ModSpec) (cm : ClassMasks6) (e25 : List Nat) :
    List KnotChunk → List ChunkPrep → LongEntry → List (Nat × LongEntry) →
    Nat → Nat → Nat → Nat →
    LvlStream → LvlStream → LvlStream → Nat → Nat → Nat →
    List Nat → List Nat → List Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | kc :: kcs, p :: preps, cur, rem, scLP, scLN, scHP, scHN,
      st2, st3, st4, p5, p6, p7, c5s, c6s, c7s =>
    if !(Nat.ble (scLP + 1) ((1 : Nat) <<< 94) && Nat.ble (scLN + 1) ((1 : Nat) <<< 94) &&
         Nat.ble (scHP + 1) ((1 : Nat) <<< 94) && Nat.ble (scHN + 1) ((1 : Nat) <<< 94)) then false
    else
      let sd2 := stepStream cm.m2 e25 st2
      let sd3 := stepStream cm.m3 e25 st3
      let sd4 := stepStream cm.m4 e25 st4
      let sd5 := stepDelta cm.m5 p5 (c5s.headD 0)
      let sd6 := stepDelta cm.m6 p6 (c6s.headD 0)
      let sd7 := stepDelta cm.m7 p7 (c7s.headD 0)
      let dCU2 := sd2.1.1; let dWU2 := sd2.1.2; let dCL2 := sd2.2.1.1; let dWL2 := sd2.2.1.2; let st2' := sd2.2.2
      let dCU3 := sd3.1.1; let dWU3 := sd3.1.2; let dCL3 := sd3.2.1.1; let dWL3 := sd3.2.1.2; let st3' := sd3.2.2
      let dCU4 := sd4.1.1; let dWU4 := sd4.1.2; let dCL4 := sd4.2.1.1; let dWL4 := sd4.2.1.2; let st4' := sd4.2.2
      let dCU5 := sd5.1.1; let dWU5 := sd5.1.2; let dCL5 := sd5.2.1.1; let dWL5 := sd5.2.1.2; let p5' := sd5.2.2
      let dCU6 := sd6.1.1; let dWU6 := sd6.1.2; let dCL6 := sd6.2.1.1; let dWL6 := sd6.2.1.2; let p6' := sd6.2.2
      let dCU7 := sd7.1.1; let dWU7 := sd7.1.2; let dCL7 := sd7.2.1.1; let dWL7 := sd7.2.1.2; let p7' := sd7.2.2
      let k4096 := 1260 * 4096; let k4097 := 1260 * 4097
      let dOddL  := cm.m3.ck * dCL3 + cm.m5.ck * dCL5 + cm.m7.ck * dCL7
      let dEvenU := cm.m2.ck * dCU2 + cm.m4.ck * dCU4 + cm.m6.ck * dCU6
      let dOddU  := cm.m3.ck * dCU3 + cm.m5.ck * dCU5 + cm.m7.ck * dCU7
      let dEvenL := cm.m2.ck * dCL2 + cm.m4.ck * dCL4 + cm.m6.ck * dCL6
      let qLoPos := cm.m2.pk * cm.m2.ck * dWU2 + cm.m4.pk * cm.m4.ck * dWU4 + cm.m6.pk * cm.m6.ck * dWU6
      let qLoNeg := cm.m3.pk * (k4097 * dCL3 + cm.m3.ck * dWL3) +
                    cm.m5.pk * (k4097 * dCL5 + cm.m5.ck * dWL5) +
                    cm.m7.pk * (k4097 * dCL7 + cm.m7.ck * dWL7) +
                    cm.m2.pk * k4096 * dCU2 + cm.m4.pk * k4096 * dCU4 + cm.m6.pk * k4096 * dCU6
      let qHiPos := cm.m3.pk * k4096 * dCU3 + cm.m5.pk * k4096 * dCU5 + cm.m7.pk * k4096 * dCU7 +
                    cm.m2.pk * (k4097 * dCL2 + cm.m2.ck * dWL2) +
                    cm.m4.pk * (k4097 * dCL4 + cm.m4.ck * dWL4) +
                    cm.m6.pk * (k4097 * dCL6 + cm.m6.ck * dWL6)
      let qHiNeg := cm.m3.pk * cm.m3.ck * dWU3 + cm.m5.pk * cm.m5.ck * dWU5 + cm.m7.pk * cm.m7.ck * dWU7
      let (t1OL, t2OL, p1OL, p2OL) := pfx2W dOddL
      let (t1EU, t2EU, p1EU, p2EU) := pfx2W dEvenU
      let (t1OU, t2OU, p1OU, p2OU) := pfx2W dOddU
      let (t1EL, t2EL, p1EL, p2EL) := pfx2W dEvenL
      let (tqLP, pqLP) := pfx1W qLoPos
      let (tqLN, pqLN) := pfx1W qLoNeg
      let (tqHP, pqHP) := pfx1W qHiPos
      let (tqHN, pqHN) := pfx1W qHiNeg
      let st0 := sp.st0
      let blP := st0 * p2EU + pqLP
      let blN := st0 * p2OL + pqLN
      let bhP := st0 * p2EL + pqHP
      let bhN := st0 * p2OU + pqHN
      match checkTopChunk sp st0 scLP scLN scHP scHN kc p
          p1OL p1EU blP blN p1OU p1EL bhP bhN cur rem with
      | none => false
      | some (cur', rem') =>
        let j0Last := kc.j0Base + st0 * (KW - 1)
        let scLP' := scLP + j0Last * t1OL + st0 * t2EU + tqLP
        let scLN' := scLN + j0Last * t1EU + st0 * t2OL + tqLN
        let scHP' := scHP + j0Last * t1OU + st0 * t2EL + tqHP
        let scHN' := scHN + j0Last * t1EL + st0 * t2OU + tqHN
        checkClassStreamF8 sp cm e25 kcs preps cur' rem' scLP' scLN' scHP' scHN'
          st2' st3' st4' p5' p6' p7' c5s.tail c6s.tail c7s.tail

noncomputable def checkOneClassF8 (sp : ModSpec) (cm : ClassMasks6) (e25 : List Nat)
    (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat)
    (l1 : List LevelSum) (fl2 fl3 fl4 : List FoldSum) (l5 l6 l7 : List LevelSum) (c : Nat) : Bool :=
  match buildLongTable sp logDs h1Totals c with
  | none => false
  | some [] => false
  | some ((_, e0) :: rest) =>
    let s1 := l1.getD c emptyLevelSum
    let s2 := fl2.getD c emptyFoldSum
    let s3 := fl3.getD c emptyFoldSum
    let s4 := fl4.getD c emptyFoldSum
    let s5 := l5.getD c emptyLevelSum
    let s6 := l6.getD c emptyLevelSum
    let s7 := l7.getD c emptyLevelSum
    let k4096 := 1260 * 4096
    let p1 := 1 <<< shOf sp 1
    let scLP := p1 * k4096 * s1.w0L +
      cm.m3.pk * cm.m3.ck * s3.w0L + cm.m5.pk * cm.m5.ck * s5.w0L + cm.m7.pk * cm.m7.ck * s7.w0L
    let scLN := p1 * 1260 * s1.cbL +
      cm.m2.pk * (cm.m2.ck * s2.w0U + k4096 * s2.cbU) + cm.m3.pk * 1260 * s3.cbL +
      cm.m4.pk * (cm.m4.ck * s4.w0U + k4096 * s4.cbU) + cm.m5.pk * 1260 * s5.cbL +
      cm.m6.pk * (cm.m6.ck * s6.w0U + k4096 * s6.cbU) + cm.m7.pk * 1260 * s7.cbL
    let scHP := p1 * (k4096 * s1.w0L + k4096 * s1.cbL) +
      cm.m2.pk * 1260 * s2.cbL + cm.m3.pk * (cm.m3.ck * s3.w0U + k4096 * s3.cbU) +
      cm.m4.pk * 1260 * s4.cbL + cm.m5.pk * (cm.m5.ck * s5.w0U + k4096 * s5.cbU) +
      cm.m6.pk * 1260 * s6.cbL + cm.m7.pk * (cm.m7.ck * s7.w0U + k4096 * s7.cbU)
    let scHN := cm.m2.pk * cm.m2.ck * s2.w0L + cm.m4.pk * cm.m4.ck * s4.w0L + cm.m6.pk * cm.m6.ck * s6.w0L
    checkClassStreamF8 sp cm e25 kcs preps e0 rest scLP scLN scHP scHN
      s2.toStream s3.toStream s4.toStream s5.prevK0 s6.prevK0 s7.prevK0
      s5.chunks s6.chunks s7.chunks

noncomputable def checkClassLoopF8 (sp : ModSpec) (cm : ClassMasks6) (e25 : List Nat)
    (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat)
    (l1 : List LevelSum) (fl2 fl3 fl4 : List FoldSum) (l5 l6 l7 : List LevelSum)
    (i : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    if checkOneClassF8 sp cm e25 kcs preps logDs h1Totals l1 fl2 fl3 fl4 l5 l6 l7 i then
      checkClassLoopF8 sp cm e25 kcs preps logDs h1Totals l1 fl2 fl3 fl4 l5 l6 l7 (i + 1) r
    else false

noncomputable def checkClassPairAutoF8 (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat)
    (logDs : List (Nat × Int × Nat × Nat))
    (l1 : List LevelSum) (fl2 fl3 fl4 : List FoldSum) (l5 l6 l7 : List LevelSum)
    (lo0 cnt0 lo1 cnt1 : Nat) : Bool :=
  match buildKnotChunks sp.st0 with
  | none => false
  | some kcs =>
    let cm := mkModMasks sp w2 w3 w4 w5 w6 w7
    let e25 := mkExpandMasks 128 25 KPOW 1
    let preps := kcs.map (mkChunkPrep sp logDs)
    let h1Totals := mkH1Totals sp l1
    checkClassLoopF8 sp cm e25 kcs preps logDs h1Totals l1 fl2 fl3 fl4 l5 l6 l7 lo0 cnt0 &&
    checkClassLoopF8 sp cm e25 kcs preps logDs h1Totals l1 fl2 fl3 fl4 l5 l6 l7 lo1 cnt1

noncomputable def runC2TailHalfH1 (sp : ModSpec) (h1s : List Nat) (sh w : Nat) (ks : List Nat)
    (isOdd inc1 : Bool) : List (List (List Nat)) :=
  (evalModC2HalfOnH1 sp h1s sh w ks isOdd inc1 (summarizeTail sp.st0)).map fun p => [p.1] :: p.2

noncomputable def runC2TailHalf (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) (ks : List Nat)
    (isOdd inc1 : Bool) : List (List (List Nat)) :=
  (evalModC2HalfOn sp rows sh w ks isOdd inc1 (summarizeTail sp.st0)).map fun p => [p.1] :: p.2

noncomputable def fold8Row (st0 k w : Nat) (m : Nat) (cm25 : List (Nat × Nat)) (r : List Nat) : List Nat :=
  let nc := nChunkW st0
  let lc := 8 * KW
  let topShift := w * (lc - k)
  let lowMask := ((1 : Nat) <<< topShift) - 1
  let chs := splitRaw (w * lc) 10 nc (r.getD 5 0)
  let (cUs, wUs, cLs, wLs) := foldChunks8 w k m lowMask topShift cm25 (r.getD 4 0) chs
  [r.getD 0 0, r.getD 1 0, r.getD 2 0, r.getD 3 0,
   joinRaw (25 * KW) 10 cUs, joinRaw (25 * KW) 10 wUs,
   joinRaw (25 * KW) 10 cLs, joinRaw (25 * KW) 10 wLs]

noncomputable def lookupRawGrp (k : Nat) : List (List (List Nat)) → Option (List (List Nat))
  | [] => none
  | ([k0] :: xs) :: rest => if k0 = k then some xs else lookupRawGrp k rest
  | _ :: rest => lookupRawGrp k rest

noncomputable def tailBiasRow (st0 k sh w : Nat) : List Nat :=
  let B := (1 : Nat) <<< (w - 1)
  let st := st0 >>> sh
  let sLoU := jloQ sh - st + 1
  let sLoL := sLoU - k
  let sOff := k * origQ sh
  let pre := sLoL - sOff
  let cbL := B * pre
  let w0L := sOff * cbL + B * (pre * (pre - 1) / 2)
  let addC := B * k
  let addW := B * (k * sLoL + k * (k - 1) / 2)
  let pB := repW w k B
  let tB := repW w (lenK sh k - pre - k) B
  [cbL, w0L, cbL + addC, w0L + addW, pB, tB]

noncomputable def repackSmall (wFrom wTo : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
    (x &&& (((1 : Nat) <<< wTo) - 1)) + (repackSmall wFrom wTo k (x >>> wFrom) <<< wTo)

noncomputable def stPowOf (st : Nat) : Nat :=
  if st = 1 then 0 else if st = 2 then 1 else if st = 4 then 2 else 3

noncomputable def uTailRepack (st0 k sh w wOut : Nat) (cm : List (Nat × Nat)) (r : List Nat) : LevelSum :=
  if w = wOut then uTail st0 sh w r
  else
    let st := st0 >>> sh
    let chs := splitRaw (w * (st * KW)) 10 (nChunkW st0) (r.getD 5 0)
    ⟨r.getD 0 0, r.getD 1 0, r.getD 2 0, r.getD 3 0,
     repackSmall w wOut k (r.getD 4 0),
     chs.map (compactWithMasks w wOut 0 cm)⟩

noncomputable def combC2Row (isHi : Bool) (b e o : List Nat) : List Nat :=
  let f := fun i =>
    if isHi then (e.getD i 0 + b.getD i 0 - o.getD i 0) >>> 1
    else (e.getD i 0 + o.getD i 0 - b.getD i 0) >>> 1
  (List.range b.length).map f

noncomputable def combC2Tail (st0 k sh w wOut : Nat) (evP odP : List (List (List Nat))) : List LevelSum :=
  let evs := (lookupRawGrp k evP).getD []
  let ods := (lookupRawGrp k odP).getD []
  let br := tailBiasRow st0 k sh w
  let st := st0 >>> sh
  let d := KPOW + stPowOf st
  let cm := if w = wOut then [] else mkCompactMasks w wOut (st * KW) 0 d
  let mk := fun isHi => (evs.zip ods).map fun p => uTailRepack st0 k sh w wOut cm (combC2Row isHi br p.1 p.2)
  mk false ++ mk true

noncomputable def combC2Fold8 (st0 k sh w : Nat) (evP odP : List (List (List Nat))) : List FoldSum :=
  let evs := (lookupRawGrp k evP).getD []
  let ods := (lookupRawGrp k odP).getD []
  let m := repW (8 * w) KW (((1 : Nat) <<< w) - 1)
  let cm25 := mkCompactMasks (8 * w) 25 KW 0 KPOW
  let br := fold8Row st0 k w m cm25 (tailBiasRow st0 k sh w)
  let mk := fun isHi => (evs.zip ods).map fun p => uFold8 st0 (combC2Row isHi br p.1 p.2)
  mk false ++ mk true

noncomputable def runC23K2Tail (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) (isOdd inc1 : Bool)
    (x2 : Nat × List Nat) : List (List (List Nat)) :=
  (c23WrapK2 sp rows sh w isOdd inc1 x2 (summarizeTail sp.st0)).map fun p => [p.1] :: p.2

noncomputable def runC23K3Tail (sp : ModSpec) (sh w : Nat) (isOdd : Bool)
    (x3 : Nat × List Nat) : List (List (List Nat)) :=
  (c23WrapK3 sh w isOdd x3 (summarizeTail sp.st0)).map fun p => [p.1] :: p.2

noncomputable def runC11K2Tail (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) (isOdd inc1 : Bool)
    (x2 : Nat × List Nat) : List (List (List Nat)) :=
  (c11WrapK2 sp rows sh w isOdd inc1 x2 (summarizeTail sp.st0)).map fun p => [p.1] :: p.2

noncomputable def runC43K2Tail (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) (isOdd inc1 : Bool)
    (x2 : C43St) : List (List (List Nat)) :=
  (c43WrapK2 sp rows sh w isOdd inc1 x2 (summarizeTail sp.st0)).map fun p => [p.1] :: p.2

end
end Stream
end F260
namespace F260
namespace Fine35
open PackedWord MicroGrid ZModEngine HistSieve RowSieve UBound FastUnpack PowerEngine F260.Stream
noncomputable section
noncomputable def Mf (d : Nat) : Nat := 524288 * 2 ^ d

noncomputable def Bf (d : Nat) : Nat := 256 * 2 ^ d

noncomputable def edgeF (d b s : Nat) : Nat :=
  (anchor b / 2 ^ 49) * (2 * Mf d ^ 2 + 2 * Mf d * s + s ^ 2) / 2 ^ (70 + 2 * d)

noncomputable def rawEdgeF (d j : Nat) : Nat := edgeF d (j / Bf d) (j % Bf d + 1)

noncomputable def endpointF (d j : Nat) : Nat := min BCUT (rawEdgeF d j)

noncomputable def leftF (d j : Nat) : Nat := if j = 0 then 0 else endpointF d (j - 1)

abbrev lastF (d : Nat) : Nat := 2 ^ d * last0 + (2 ^ d - 1)

abbrev firstF (d : Nat) : Nat := 2 ^ d * first0

noncomputable def gLane20 (s : Nat) : Nat := 2 * 1048576 ^ 2 + 2 * 1048576 * (s + 1) + (s + 1) ^ 2

noncomputable def mkG20 : Nat → Nat
  | 0 => 0
  | s + 1 => mkG20 s + (gLane20 s <<< (128 * s))

noncomputable def g128_20 : Nat := mkG20 512

noncomputable def microMask512 : Nat := (((1 <<< (512 * 128)) - 1) / (rad128 - 1)) * (2 ^ 28 - 1)

noncomputable def micro128_20 (v : Nat) : Nat := ((g128_20 * (v >>> 49)) >>> 72) &&& microMask512

noncomputable def block128_20 : Nat → Nat → Nat × Nat
  | 0, v => (nextAnchor v, micro128_20 v)
  | d + 1, v =>
    let l := block128_20 d v
    let r := block128_20 d l.1
    (r.1, l.2 + (r.2 <<< (128 * 512 * 2 ^ d)))

noncomputable def gLane21 (s : Nat) : Nat := 2 * 2097152 ^ 2 + 2 * 2097152 * (s + 1) + (s + 1) ^ 2

noncomputable def mkG21 : Nat → Nat
  | 0 => 0
  | s + 1 => mkG21 s + (gLane21 s <<< (128 * s))

noncomputable def g128_21 : Nat := mkG21 1024

noncomputable def microMask1024 : Nat := (((1 <<< (1024 * 128)) - 1) / (rad128 - 1)) * (2 ^ 28 - 1)

noncomputable def micro128_21 (v : Nat) : Nat := ((g128_21 * (v >>> 49)) >>> 74) &&& microMask1024

noncomputable def block128_21 : Nat → Nat → Nat × Nat
  | 0, v => (nextAnchor v, micro128_21 v)
  | d + 1, v =>
    let l := block128_21 d v
    let r := block128_21 d l.1
    (r.1, l.2 + (r.2 <<< (128 * 1024 * 2 ^ d)))

noncomputable def origF (d : Nat) : Nat := 2 ^ d * baseOrigin

noncomputable def nRowsF (d : Nat) : Nat := if d = 1 then 468 else 935

noncomputable def clampIdxF (d : Nat) : Nat := if d = 1 then 14109 else 28219

noncomputable def lenF (d k : Nat) : Nat := 2 ^ d * jhi0Const + 2 ^ (d - 1) - k * origF d + 1

noncomputable def fineW (k : Nat) : Nat := if k = 2 then 18 else if k = 3 then 19 else 20

noncomputable def wmaxF (d r : Nat) : Nat :=
  if d = 1 then (if r < 424 then 32 else if r < 446 then 64 else 68)
  else (if r < 892 then 32 else 36)

noncomputable def bF (d r : Nat) : Nat := if d = 1 then (if r < 424 then 2 else 4) else 4

noncomputable def passRowF (d r : Nat) : Nat :=
  if wmaxF d r ≤ 32 then 0 else if wmaxF d r ≤ 64 then 212 else 223

noncomputable def spec5F : ModSpec := ⟨5, 4, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 4, 2, 1, 1, 858993460, 35468117025, 3, 176⟩

noncomputable def spec3F : ModSpec := ⟨3, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 1, 1, 1431655766, 9817068105, 2, 178⟩

noncomputable def coarseSh (d : Nat) : Nat := if d = 1 then 1 else 0

noncomputable def fineClasses (d : Nat) : Nat × Nat × Nat × Nat :=
  if d = 1 then (1, 2, 4, 3) else (1, 2, 1, 1)

noncomputable def fineSpec (d : Nat) : ModSpec := if d = 1 then spec5F else spec3F

noncomputable def extractFineRow (d : Nat) (gm2 gm4 : GroupMasks) (a0 prevRaw prev r : Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  let (aNext, vRaw) := if d = 1 then block128_20 6 a0 else block128_21 5 a0
  let pvRaw := ((vRaw <<< 128) % cap128) + prevRaw
  if allLe128 pvRaw vRaw then
    let v := if r = nRowsF d - 1 then clampRow vRaw (clampIdxF d) else vRaw
    let pv := ((v <<< 128) % cap128) + prev
    let wm := wmaxF d r
    if allLe128 v (ones128 * BCUT) && allLe128 pv v && allLe128 (v - pv) (ones128 * wm) then
      let passes := rowPasses (passRowF d r) v prev
      let lives := passes.map fun x => (x.1, liveW9 x.1 x.2)
      let sp := fineSpec d
      let lm := lives.map fun p => (p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)
      let cls := fineClasses d
      let gm := if bF d r = 2 then gm2 else gm4
      match foldAndPack4 0 gm.b (getCM gm 0) (sumGroup lm cls.1 cls.2.1 cls.2.2.1 cls.2.2.2) with
      | some w =>
        let vLastRaw := vRaw >>> (128 * (NROW - 1))
        let vLast := v >>> (128 * (NROW - 1))
        some (aNext, vLastRaw, vLast, w)
      | none => none
    else none
  else none

noncomputable def mapFineRows (d w c : Nat) (sm2 sm4 : Nat) (em2 em4 : List Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | r, rw_ :: rest =>
    let uw := if bF d r = 2 then unpackClassRow 2 w 15 c sm2 em2 rw_
              else unpackClassRow 4 w 15 c sm4 em4 rw_
    uw :: mapFineRows d w c sm2 sm4 em2 em4 (r + 1) rest

noncomputable def buildFineH1With (d w sm2 sm4 : Nat) (em2 em4 : List Nat) (rows : List Nat) : List Nat :=
  (List.range (fineSpec d).phi).map fun c =>
    (catTree (w * NROW) (mapFineRows d w c sm2 sm4 em2 em4 0 rows)).2

noncomputable def buildFineH1 (d w : Nat) (rows : List Nat) : List Nat :=
  buildFineH1With d w (repW 8 NROW 3) (repW 16 NROW 15)
    (mkExpandMasks w 8 15 1) (mkExpandMasks w 16 15 1) rows

noncomputable def summarizeFine (d k w Hk : Nat) : LevelSum :=
  let st := 8
  let st0 := if d = 1 then 4 else 2
  let jloF := 2 ^ d * jlo0Const + 2 ^ (d - 1)
  let sLoU := jloF - 7
  let sLoL := sLoU - (k + 1)
  let sOff := k * origF d
  let pre := sLoL - sOff
  let nc := nChunkW st0
  let lc := st * KW
  let pfx := Hk &&& (((1 : Nat) <<< (w * pre)) - 1)
  let sw := sumAndWeighted4W w pre pfx
  let cbL := sw.1
  let w0L := sOff * cbL + sw.2
  let rest := Hk >>> (w * pre)
  let prevK0 := rest &&& (((1 : Nat) <<< (w * (k + 1))) - 1)
  let add := sumSmallLanes w sLoL (k + 1) prevK0
  let tailU := rest >>> (w * (k + 1))
  let chs := splitRaw (w * lc) 10 nc tailU
  ⟨cbL, w0L, cbL + add.1, w0L + add.2, prevK0, chs⟩

noncomputable def mulNT (N a b : Nat) : Nat :=
  let H := (N + 1) >>> 1
  let mL := ((1 : Nat) <<< H) - 1
  let mH := ((1 : Nat) <<< (N - H)) - 1
  let a0 := a &&& mL
  let a1 := a >>> H
  let b0 := b &&& mL
  let b1 := b >>> H
  let lo := a0 * b0
  let mid := (a0 * b1 + a1 * b0) &&& mH
  (lo + (mid <<< H)) &&& (((1 : Nat) <<< N) - 1)

noncomputable def sqNT (N a : Nat) : Nat :=
  let H := (N + 1) >>> 1
  let mL := ((1 : Nat) <<< H) - 1
  let mH := ((1 : Nat) <<< (N - H)) - 1
  let a0 := a &&& mL
  let a1 := a >>> H
  let lo := a0 * a0
  let mid := ((a0 * a1) <<< 1) &&& mH
  (lo + (mid <<< H)) &&& (((1 : Nat) <<< N) - 1)

noncomputable def grUnitT (N : Nat) : GroupRing Nat Unit where
  ops := { add := addN ((1 : Nat) <<< N), sub := subN ((1 : Nat) <<< N), mul := mulNT N, sq := sqNT N }
  fwd f := f ()
  inv x _ := x
  scale2 := 0
  scaleO := 1

noncomputable def famUnitT : GRFam Nat Unit := ⟨grUnitT, maskNat, 0, 1⟩

noncomputable def evalFineKWithN (d k N : Nat) (h1s : List Nat) : List LevelSum :=
  let w := fineW k
  if d = 1 then
    let f := famC4 famUnit
    let m := ((1 : Nat) <<< N) - 1
    let G := f.mkG N
    let x1 := G.fwd (fun (v, _) => (h1s.getD v 0) &&& m)
    let xk := if k = 2 then G.ops.sq x1
              else if k = 3 then G.ops.mul (G.ops.sq x1) x1
              else G.ops.sq (G.ops.sq x1)
    let cap := (1 : Nat) <<< N
    (List.range 4).map fun c =>
      summarizeFine 1 k w (unscaleN cap f.s2 f.sO (G.inv xk (c, ())))
  else
    let f := famC2 famUnitT
    let m := ((1 : Nat) <<< N) - 1
    let G := f.mkG N
    let x1 := G.fwd (fun (v, _) => (h1s.getD v 0) &&& m)
    let xk := if k = 2 then G.ops.sq x1
              else if k = 3 then G.ops.mul (G.ops.sq x1) x1
              else G.ops.sq (G.ops.sq x1)
    let cap := (1 : Nat) <<< N
    (List.range 2).map fun c =>
      summarizeFine 2 k w (unscaleN cap f.s2 f.sO (G.inv xk (c, ())))

noncomputable def evalFineK (d k : Nat) (rows : List Nat) : List LevelSum :=
  evalFineKWithN d k (fineW k * lenF d k + (if d = 1 then (famC4 famUnit).s2 else (famC2 famUnit).s2))
    (buildFineH1 d (fineW k) rows)

noncomputable def ckF (d k : Nat) : Nat := (1260 / k) * (4096 / 2 ^ d)

noncomputable def uKF (d : Nat) : Nat := 1260 * (4096 / 2 ^ d)

noncomputable def cL_sub (d k : Nat) : Nat := (k + 1 - 2 ^ (d - 1)) * ckF d k + 1260

noncomputable def cU_add (d k : Nat) : Nat := 2 ^ (d - 1) * ckF d k + uKF d

noncomputable def mkFineMasks (d w5 w6 w7 : Nat) : ClassMasks6 :=
  let sp := fineSpec d
  ⟨mkLevelMasks 8 3 0 (fineW 2),
   mkLevelMasks 8 4 0 (fineW 3),
   mkLevelMasks 8 5 0 (fineW 4),
   mkLevelMasks sp.st0 5 (shOf sp 5) w5,
   mkLevelMasks sp.st0 6 (shOf sp 6) w6,
   mkLevelMasks sp.st0 7 (shOf sp 7) w7⟩

noncomputable def checkClassStreamFine (d : Nat) (cm : ClassMasks6) :
    List KnotChunk → List ChunkPrep → LongEntry → List (Nat × LongEntry) →
    Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat →
    List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | kc :: kcs, p :: preps, cur, rem, scLP, scLN, scHP, scHN,
      p2, p3, p4, p5, p6, p7, c2s, c3s, c4s, c5s, c6s, c7s =>
    if !(Nat.ble (scLP + 1) ((1 : Nat) <<< 94) && Nat.ble (scLN + 1) ((1 : Nat) <<< 94) &&
         Nat.ble (scHP + 1) ((1 : Nat) <<< 94) && Nat.ble (scHN + 1) ((1 : Nat) <<< 94)) then false
    else
      let sp := fineSpec d
      let sd2 := stepDelta cm.m2 p2 (c2s.headD 0)
      let sd3 := stepDelta cm.m3 p3 (c3s.headD 0)
      let sd4 := stepDelta cm.m4 p4 (c4s.headD 0)
      let sd5 := stepDelta cm.m5 p5 (c5s.headD 0)
      let sd6 := stepDelta cm.m6 p6 (c6s.headD 0)
      let sd7 := stepDelta cm.m7 p7 (c7s.headD 0)
      let dCU2 := sd2.1.1; let dWU2 := sd2.1.2; let dCL2 := sd2.2.1.1; let dWL2 := sd2.2.1.2; let p2' := sd2.2.2
      let dCU3 := sd3.1.1; let dWU3 := sd3.1.2; let dCL3 := sd3.2.1.1; let dWL3 := sd3.2.1.2; let p3' := sd3.2.2
      let dCU4 := sd4.1.1; let dWU4 := sd4.1.2; let dCL4 := sd4.2.1.1; let dWL4 := sd4.2.1.2; let p4' := sd4.2.2
      let dCU5 := sd5.1.1; let dWU5 := sd5.1.2; let dCL5 := sd5.2.1.1; let dWL5 := sd5.2.1.2; let p5' := sd5.2.2
      let dCU6 := sd6.1.1; let dWU6 := sd6.1.2; let dCL6 := sd6.2.1.1; let dWL6 := sd6.2.1.2; let p6' := sd6.2.2
      let dCU7 := sd7.1.1; let dWU7 := sd7.1.2; let dCL7 := sd7.2.1.1; let dWL7 := sd7.2.1.2; let p7' := sd7.2.2
      let k4096 := 1260 * 4096; let k4097 := 1260 * 4097
      let ck2 := 630 * 4096; let ck3 := 420 * 4096; let ck4 := 315 * 4096
      let dOddL  := ck3 * dCL3 + cm.m5.ck * dCL5 + cm.m7.ck * dCL7
      let dEvenU := ck2 * dCU2 + ck4 * dCU4 + cm.m6.ck * dCU6
      let dOddU  := ck3 * dCU3 + cm.m5.ck * dCU5 + cm.m7.ck * dCU7
      let dEvenL := ck2 * dCL2 + ck4 * dCL4 + cm.m6.ck * dCL6
      let qLoPos := ckF d 2 * dWU2 + ckF d 4 * dWU4 + cm.m6.pk * cm.m6.ck * dWU6
      let qLoNeg := (cL_sub d 3 * dCL3 + ckF d 3 * dWL3) +
                    cm.m5.pk * (k4097 * dCL5 + cm.m5.ck * dWL5) +
                    cm.m7.pk * (k4097 * dCL7 + cm.m7.ck * dWL7) +
                    cU_add d 2 * dCU2 + cU_add d 4 * dCU4 + cm.m6.pk * k4096 * dCU6
      let qHiPos := cU_add d 3 * dCU3 + cm.m5.pk * k4096 * dCU5 + cm.m7.pk * k4096 * dCU7 +
                    (cL_sub d 2 * dCL2 + ckF d 2 * dWL2) +
                    (cL_sub d 4 * dCL4 + ckF d 4 * dWL4) +
                    cm.m6.pk * (k4097 * dCL6 + cm.m6.ck * dWL6)
      let qHiNeg := ckF d 3 * dWU3 + cm.m5.pk * cm.m5.ck * dWU5 + cm.m7.pk * cm.m7.ck * dWU7
      let (t1OL, t2OL, p1OL, p2OL) := pfx2W dOddL
      let (t1EU, t2EU, p1EU, p2EU) := pfx2W dEvenU
      let (t1OU, t2OU, p1OU, p2OU) := pfx2W dOddU
      let (t1EL, t2EL, p1EL, p2EL) := pfx2W dEvenL
      let (tqLP, pqLP) := pfx1W qLoPos
      let (tqLN, pqLN) := pfx1W qLoNeg
      let (tqHP, pqHP) := pfx1W qHiPos
      let (tqHN, pqHN) := pfx1W qHiNeg
      let st0 := sp.st0
      let blP := st0 * p2EU + pqLP
      let blN := st0 * p2OL + pqLN
      let bhP := st0 * p2EL + pqHP
      let bhN := st0 * p2OU + pqHN
      match checkTopChunk sp st0 scLP scLN scHP scHN kc p
          p1OL p1EU blP blN p1OU p1EL bhP bhN cur rem with
      | none => false
      | some (cur', rem') =>
        let j0Last := kc.j0Base + st0 * (KW - 1)
        let scLP' := scLP + j0Last * t1OL + st0 * t2EU + tqLP
        let scLN' := scLN + j0Last * t1EU + st0 * t2OL + tqLN
        let scHP' := scHP + j0Last * t1OU + st0 * t2EL + tqHP
        let scHN' := scHN + j0Last * t1EL + st0 * t2OU + tqHN
        checkClassStreamFine d cm kcs preps cur' rem' scLP' scLN' scHP' scHN'
          p2' p3' p4' p5' p6' p7'
          c2s.tail c3s.tail c4s.tail c5s.tail c6s.tail c7s.tail

noncomputable def checkOneClassFine (d : Nat) (cm : ClassMasks6) (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat)
    (l1 f2 f3 f4 l5 l6 l7 : List LevelSum) (c : Nat) : Bool :=
  let sp := fineSpec d
  match buildLongTable sp logDs h1Totals c with
  | none => false
  | some [] => false
  | some ((_, e0) :: rest) =>
    let s1 := l1.getD c emptyLevelSum
    let s2 := f2.getD c emptyLevelSum
    let s3 := f3.getD c emptyLevelSum
    let s4 := f4.getD c emptyLevelSum
    let s5 := l5.getD c emptyLevelSum
    let s6 := l6.getD c emptyLevelSum
    let s7 := l7.getD c emptyLevelSum
    let k4096 := 1260 * 4096
    let p1 := 1 <<< shOf sp 1
    let scLP := p1 * k4096 * s1.w0L +
      ckF d 3 * s3.w0L + cm.m5.pk * cm.m5.ck * s5.w0L + cm.m7.pk * cm.m7.ck * s7.w0L
    let scLN := p1 * 1260 * s1.cbL +
      (ckF d 2 * s2.w0U + uKF d * s2.cbU) + 1260 * s3.cbL +
      (ckF d 4 * s4.w0U + uKF d * s4.cbU) + cm.m5.pk * 1260 * s5.cbL +
      cm.m6.pk * (cm.m6.ck * s6.w0U + k4096 * s6.cbU) + cm.m7.pk * 1260 * s7.cbL
    let scHP := p1 * (k4096 * s1.w0L + k4096 * s1.cbL) +
      1260 * s2.cbL + (ckF d 3 * s3.w0U + uKF d * s3.cbU) +
      1260 * s4.cbL + cm.m5.pk * (cm.m5.ck * s5.w0U + k4096 * s5.cbU) +
      cm.m6.pk * 1260 * s6.cbL + cm.m7.pk * (cm.m7.ck * s7.w0U + k4096 * s7.cbU)
    let scHN := ckF d 2 * s2.w0L + ckF d 4 * s4.w0L + cm.m6.pk * cm.m6.ck * s6.w0L
    checkClassStreamFine d cm kcs preps e0 rest scLP scLN scHP scHN
      s2.prevK0 s3.prevK0 s4.prevK0 s5.prevK0 s6.prevK0 s7.prevK0
      s2.chunks s3.chunks s4.chunks s5.chunks s6.chunks s7.chunks

noncomputable def checkClassLoopFine (d : Nat) (cm : ClassMasks6) (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat)
    (l1 f2 f3 f4 l5 l6 l7 : List LevelSum) (i : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    if checkOneClassFine d cm kcs preps logDs h1Totals l1 f2 f3 f4 l5 l6 l7 i then
      checkClassLoopFine d cm kcs preps logDs h1Totals l1 f2 f3 f4 l5 l6 l7 (i + 1) r
    else false

noncomputable def checkClassRangeFine (d w5 w6 w7 : Nat) (kcs : List KnotChunk)
    (logDs : List (Nat × Int × Nat × Nat))
    (l1 f2 f3 f4 l5 l6 l7 : List LevelSum) (lo cnt : Nat) : Bool :=
  let sp := fineSpec d
  let cm := mkFineMasks d w5 w6 w7
  let preps := kcs.map (mkChunkPrep sp logDs)
  let h1Totals := mkH1Totals sp l1
  checkClassLoopFine d cm kcs preps logDs h1Totals l1 f2 f3 f4 l5 l6 l7 lo cnt

noncomputable def checkClassRangeFineAuto (d w5 w6 w7 : Nat)
    (logDs : List (Nat × Int × Nat × Nat))
    (l1 f2 f3 f4 l5 l6 l7 : List LevelSum) (lo cnt : Nat) : Bool :=
  match buildKnotChunks (fineSpec d).st0 with
  | none => false
  | some kcs => checkClassRangeFine d w5 w6 w7 kcs logDs l1 f2 f3 f4 l5 l6 l7 lo cnt

noncomputable def foldFineRowToSh1 (cm64 : List (Nat × Nat)) (uw : Nat) : Nat :=
  compactWithMasks 64 16 0 cm64 (foldInPlace 16 NROW 2 uw)

noncomputable def buildFineH1Sh1 (d : Nat) (rows : List Nat) : List Nat :=
  let sm2 := repW 8 NROW 3
  let sm4 := repW 16 NROW 15
  let em2 := mkExpandMasks 16 8 15 1
  let em4 := mkExpandMasks 16 16 15 1
  let cm64 := mkCompactMasks 64 16 8192 0 13
  let laneCnt := NROW / 4
  (List.range (fineSpec d).phi).map fun c =>
    let frows := (mapFineRows d 16 c sm2 sm4 em2 em4 0 rows).map (foldFineRowToSh1 cm64)
    let padded := if d = 1 then frows else frows ++ [0]
    (catTree (16 * laneCnt) padded).2

noncomputable def evalFineCoarse1567 (d : Nat) (rows : List Nat) : List (List (List Nat)) :=
  runBatchTailH1 (fineSpec d) (buildFineH1Sh1 d rows) (coarseSh d) 16 [5, 6, 7] true

noncomputable def fineRM2 : RowMasks := mkRowMasks 2

noncomputable def fineRM4 : RowMasks := mkRowMasks 4

noncomputable def extractFineRowF (d : Nat) (rm2 rm4 : RowMasks) (a0 prevRaw prev r : Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  let (aNext, vRaw) := if d = 1 then block128_20 6 a0 else block128_21 5 a0
  let pvRaw := ((vRaw <<< 128) % cap128) + prevRaw
  if allLe128 pvRaw vRaw then
    let v := if r = nRowsF d - 1 then clampRow vRaw (clampIdxF d) else vRaw
    let pv := ((v <<< 128) % cap128) + prev
    let wm := wmaxF d r
    if allLe128 v (ones128 * BCUT) && allLe128 pv v && allLe128 (v - pv) (ones128 * wm) then
      let passes := rowPasses (passRowF d r) v prev
      let lives := passes.map fun x => (x.1, liveW9 x.1 x.2)
      let sp := fineSpec d
      let lm := lives.map fun p => (p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)
      let cls := fineClasses d
      let rm := if bF d r = 2 then rm2 else rm4
      let res := match lm with
        | [(l, maskQ)] => fp4FastV2 rm 0 (extract4F rm l maskQ cls.1 cls.2.1 cls.2.2.1 cls.2.2.2)
        | _ => fp4Fast rm rm.gm 0 (sumGroupF rm lm cls.1 cls.2.1 cls.2.2.1 cls.2.2.2)
      match res with
      | some w =>
        let vLastRaw := vRaw >>> (128 * (NROW - 1))
        let vLast := v >>> (128 * (NROW - 1))
        some (aNext, vLastRaw, vLast, w)
      | none => none
    else none
  else none

noncomputable def extractFineChunkLoop (d : Nat) :
    Nat → Nat → Nat → Nat → Nat → List Nat → Option (Nat × Nat × Nat × List Nat)
  | 0, _, a, pr, pv, acc => some (a, pr, pv, acc.reverse)
  | rem + 1, r, a, pr, pv, acc =>
    match extractFineRowF d fineRM2 fineRM4 a pr pv r with
    | some (a1, pr1, pv1, w) => extractFineChunkLoop d rem (r + 1) a1 pr1 pv1 (w :: acc)
    | none => none

noncomputable def extractFineChunkF (d cnt r0 a pr pv : Nat) : Option (Nat × Nat × Nat × List Nat) :=
  extractFineChunkLoop d cnt r0 a pr pv []

noncomputable def FineStateOk (d r a pr pv : Nat) : Prop :=
  a = anchor (baseBlock + (if d = 1 then 64 else 32) * r) ∧
  pr = rawEdgeF d (origF d + r * NROW - 1) ∧
  pv = endpointF d (origF d + r * NROW - 1)

noncomputable def catFineSlabs (slabPow b : Nat) (rows : List Nat) : List (Nat × Nat) :=
  let k := 1 <<< slabPow
  (chunksOf k 1024 rows).map fun sl => (sl.length, (catTree (4 * b * NROW) sl).2)

noncomputable def buildFineH1Slab (slabPow d w : Nat) (rows : List Nat) : List Nat :=
  let dOut := 15 + slabPow
  if d = 1 then
    let r2 := rows.take 424
    let r4 := rows.drop 424
    let em2 := mkExpandMasks w 8 dOut 1
    let em4 := mkExpandMasks w 16 dOut 1
    let g2 := (catVarTree (w * NROW) 10 ((catFineSlabs slabPow 2 r2).map fun p =>
      (p.1, expandFast w 8 dOut em2 p.2))).2
    let g4 := (catVarTree (w * NROW) 10 ((catFineSlabs slabPow 4 r4).map fun p =>
      (p.1, expandFast w 16 dOut em4 p.2))).2
    let mw2 := repW w (424 * NROW) 3
    let mw4 := repW w (44 * NROW) 15
    (List.range 4).map fun c =>
      ((g2 >>> (c * 2)) &&& mw2) + (((g4 >>> (c * 4)) &&& mw4) <<< (w * 424 * NROW))
  else
    let em4 := mkExpandMasks w 16 dOut 1
    let g4 := (catVarTree (w * NROW) 10 ((catFineSlabs slabPow 4 rows).map fun p =>
      (p.1, expandFast w 16 dOut em4 p.2))).2
    let mw4 := repW w (935 * NROW) 15
    (List.range 2).map fun c => (g4 >>> (c * 4)) &&& mw4

noncomputable def buildFineH1Sh1Slab (d : Nat) (rows : List Nat) : List Nat :=
  let slabPow := 4
  let nSlabLanes := 16 * NROW
  if d = 1 then
    let g2 := catFineSlabs slabPow 2 (rows.take 424)
    let g4 := catFineSlabs slabPow 4 (rows.drop 424)
    let sm2 := repW 8 nSlabLanes 3
    let sm4 := repW 16 nSlabLanes 15
    let cm2 := mkCompactMasks 32 16 131072 0 17
    let cm4 := mkCompactMasks 64 16 131072 0 17
    (List.range 4).map fun c =>
      let e2 := (catVarTree (16 * 8192) 10 (g2.map fun p =>
        (p.1, compactWithMasks 32 16 0 cm2 (foldInPlace 8 nSlabLanes 2 ((p.2 >>> (c * 2)) &&& sm2))))).2
      let e4 := (catVarTree (16 * 8192) 10 (g4.map fun p =>
        (p.1, compactWithMasks 64 16 0 cm4 (foldInPlace 16 nSlabLanes 2 ((p.2 >>> (c * 4)) &&& sm4))))).2
      e2 + (e4 <<< (16 * 424 * 8192))
  else
    let g4 := catFineSlabs slabPow 4 rows
    let sm4 := repW 16 nSlabLanes 15
    let cm4 := mkCompactMasks 64 16 131072 0 17
    (List.range 2).map fun c =>
      (catVarTree (16 * 8192) 10 (g4.map fun p =>
        (p.1, compactWithMasks 64 16 0 cm4 (foldInPlace 16 nSlabLanes 2 ((p.2 >>> (c * 4)) &&& sm4))))).2

noncomputable def buildFineH1Fast (d w : Nat) (rows : List Nat) : List Nat :=
  buildFineH1Slab 3 d w rows

noncomputable def evalFineKFast (d k : Nat) (rows : List Nat) : List LevelSum :=
  evalFineKWithN d k (fineW k * lenF d k + (if d = 1 then (famC4 famUnit).s2 else (famC2 famUnit).s2))
    (buildFineH1Fast d (fineW k) rows)

noncomputable def buildFineH1Sh1Fast (d : Nat) (rows : List Nat) : List Nat :=
  buildFineH1Sh1Slab d rows

noncomputable def evalFineCoarse1567Fast (d : Nat) (rows : List Nat) : List (List (List Nat)) :=
  runBatchTailH1 (fineSpec d) (buildFineH1Sh1Fast d rows) (coarseSh d) 16 [5, 6, 7] true

noncomputable def checkFineWithRows (d : Nat) (logDs : List (Nat × Int × Nat × Nat)) (rows : List Nat) : Bool :=
  let f2 := evalFineKFast d 2 rows
  let f3 := evalFineKFast d 3 rows
  let f4 := evalFineKFast d 4 rows
  let c1567 := evalFineCoarse1567Fast d rows
  let st0 := (fineSpec d).st0
  let sh := coarseSh d
  match lookupTail st0 sh 16 1 c1567, lookupTail st0 sh 16 5 c1567,
        lookupTail st0 sh 16 6 c1567, lookupTail st0 sh 16 7 c1567 with
  | some l1, some l5, some l6, some l7 =>
    checkClassRangeFineAuto d 16 16 16 logDs l1 f2 f3 f4 l5 l6 l7 0 (fineSpec d).phi
  | _, _, _, _ => false

end
end Fine35
end F260
-- Unified Pass-1 SWAR Codec (F260.Comp): ZERO soundness theorems!
-- Every compressed def is certified directly by `decide +kernel` against the
-- canonical `F260.Stream` / `F260.RowSieve` expression via 2-decl `guard_target`.

namespace F260
namespace Comp
noncomputable section
open HistSieve RowSieve Stream

-- Fast binary-search bitLen (Nat.log2 is NOT a kernel builtin)
noncomputable def bitLenBin : Nat → Nat → Nat → Nat
  | 0, x, acc => if Nat.beq x 0 then acc else acc + 1
  | k + 1, x, acc =>
    let s := 1 <<< k
    let hi := x >>> s
    if Nat.beq hi 0 then bitLenBin k x acc
    else bitLenBin k hi (acc + s)

noncomputable def bitLen (x : Nat) : Nat :=
  if Nat.beq x 0 then 0 else bitLenBin 28 x 0

noncomputable def foldOrLanes (w : Nat) : Nat → Nat → Nat
  | 0, x => x
  | d + 1, x =>
    let s := w * (1 <<< d)
    foldOrLanes w d ((x &&& (((1 : Nat) <<< s) - 1)) ||| (x >>> s))

noncomputable def maxLaneBits (w d x : Nat) : Nat :=
  let v := foldOrLanes w d x
  if Nat.beq v 0 then 0 else bitLenBin 6 v 0

-- High-radix Nat.mul + binary-sub hybrid SWAR expander (cuts kernel cache ~2.8x!)
noncomputable def pickRadix (S w d : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 1
    | b + 1 =>
      let b' := b + 1
      if Nat.ble b' d && Nat.ble (((1 <<< b') + 1) * w) S then
        let h := 1 <<< (d - b')
        let mb := ((1 <<< b') - 1) * (S - w) * h
        if Nat.ble mb 524288 then b' else go b
      else go b
  go 4

noncomputable def mkExpHF (S w : Nat) : Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | _, 0, _ => []
  | fuel + 1, d, nGrp =>
    let b := pickRadix S w d
    let h := 1 <<< (d - b)
    if Nat.ble b 1 then
      let sh := (S - w) * h
      let m := repW (S * (1 <<< d)) nGrp (((1 : Nat) <<< (w * h)) - 1)
      (0, sh, m) :: mkExpHF S w fuel (d - 1) (nGrp <<< 1)
    else
      let r := 1 <<< b
      let mult := repW ((S - w) * h) r 1
      let m := repW (S * h) (nGrp * r) (((1 : Nat) <<< (w * h)) - 1)
      (mult, 0, m) :: mkExpHF S w fuel (d - b) (nGrp * r)

noncomputable def runExpH : List (Nat × Nat × Nat) → Nat → Nat
  | [], x => x
  | (mult, sh, m) :: rest, x =>
    if Nat.beq mult 0 then
      let lo := x &&& m
      runExpH rest (lo ||| ((x - lo) <<< sh))
    else
      runExpH rest ((x * mult) &&& m)

-- High-radix Nat.mul + 1-mask binary hybrid SWAR compactor (dual of mkExpHF, enc ONLY)
noncomputable def pickRadixCmp (S w rem k : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 1
    | b + 1 =>
      let b' := b + 1
      if Nat.ble b' rem && Nat.ble (((1 <<< b') + 1) * w) S then
        let mb := ((1 <<< b') - 1) * (S - w) * (1 <<< k)
        if Nat.ble mb 524288 then b' else go b
      else go b
  go 4

noncomputable def mkCmpHF (S w : Nat) : Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | _, 0, _ => []
  | fuel + 1, rem, k =>
    let b := pickRadixCmp S w rem k
    let lw := w <<< k
    let ls := S <<< k
    if Nat.ble b 1 then
      let m := repW (2 * ls) (1 <<< (rem - 1)) (((1 : Nat) <<< lw) - 1)
      (0, ls - lw, m) :: mkCmpHF S w fuel (rem - 1) (k + 1)
    else
      let r := 1 <<< b
      let mult := repW (ls - lw) r 1
      let sh := (r - 1) * (ls - lw)
      let m := repW (r * ls) (1 <<< (rem - b)) (((1 : Nat) <<< (r * lw)) - 1)
      (mult, sh, m) :: mkCmpHF S w fuel (rem - b) (k + b)

noncomputable def runCmpH : List (Nat × Nat × Nat) → Nat → Nat
  | [], x => x
  | (mult, sh, m) :: rest, x =>
    if Nat.beq mult 0 then
      let lo := x &&& m
      runCmpH rest (lo ||| ((x - lo) >>> sh))
    else
      runCmpH rest (((x * mult) >>> sh) &&& m)

-- Exact SWAR lane-wise divMod by D ∈ {1,2,3,4,5,30,60} (enc ONLY — erased by guard_target)
noncomputable def divMod2With (pm x : Nat) : Nat × Nat :=
  let q := (x >>> 1) &&& pm
  (q, x - (q <<< 1))

noncomputable def divMod4With (pm x : Nat) : Nat × Nat :=
  let q := (x >>> 2) &&& pm
  (q, x - (q <<< 2))

noncomputable def divModOddWith2 (w D s m pm qm x : Nat) : Nat × Nat :=
  let q0 := (((x &&& pm) * m) >>> s) &&& qm
  let q1 := ((((x >>> w) &&& pm) * m) >>> s) &&& qm
  let q := q0 ||| (q1 <<< w)
  (q, x - D * q)

noncomputable def divModOddWith (w D s m pm x : Nat) : Nat × Nat :=
  let q0 := (((x &&& pm) * m) >>> s) &&& pm
  let q1 := ((((x >>> w) &&& pm) * m) >>> s) &&& pm
  let q2 := ((((x >>> (2 * w)) &&& pm) * m) >>> s) &&& pm
  let q := q0 ||| (q1 <<< w) ||| (q2 <<< (2 * w))
  (q, x - D * q)

noncomputable def divModList (w n D : Nat) (xs : List Nat) : List (Nat × Nat) :=
  match D with
  | 2 =>
    let pm := repW w n (((1 : Nat) <<< (w - 1)) - 1)
    xs.map (divMod2With pm)
  | 3 =>
    let s := if Nat.beq (Nat.mod w 2) 1 then w else w + 1
    let m := (((1 : Nat) <<< s) + 1) / 3
    let n2 := (n + 1) / 2
    let pm := repW (2 * w) n2 (((1 : Nat) <<< w) - 1)
    let qm := repW (2 * w) n2 (((1 : Nat) <<< (w - 1)) - 1)
    xs.map (divModOddWith2 w 3 s m pm qm)
  | 4 =>
    let pm := repW w n (((1 : Nat) <<< (w - 2)) - 1)
    xs.map (divMod4With pm)
  | 5 =>
    let s := w + Nat.mod (6 - Nat.mod w 4) 4
    let m := (((1 : Nat) <<< s) + 1) / 5
    if Nat.ble s (w + 2) then
      let n2 := (n + 1) / 2
      let pm := repW (2 * w) n2 (((1 : Nat) <<< w) - 1)
      let qm := repW (2 * w) n2 (((1 : Nat) <<< (w - 2)) - 1)
      xs.map (divModOddWith2 w 5 s m pm qm)
    else
      let pm := repW (3 * w) ((n + 2) / 3) (((1 : Nat) <<< w) - 1)
      xs.map (divModOddWith w 5 s m pm)
  | 30 =>
    let pm2 := repW w n (((1 : Nat) <<< (w - 1)) - 1)
    let s3 := if Nat.beq (Nat.mod w 2) 1 then w else w + 1
    let m3 := (((1 : Nat) <<< s3) + 1) / 3
    let s5 := w + Nat.mod (6 - Nat.mod w 4) 4
    let m5 := (((1 : Nat) <<< s5) + 1) / 5
    let n2 := (n + 1) / 2
    let pm2w := repW (2 * w) n2 (((1 : Nat) <<< w) - 1)
    let qm3 := repW (2 * w) n2 (((1 : Nat) <<< (w - 1)) - 1)
    if Nat.ble s5 (w + 2) then
      let qm5 := repW (2 * w) n2 (((1 : Nat) <<< (w - 2)) - 1)
      xs.map fun x =>
        let (q2, r2) := divMod2With pm2 x
        let (q3, r3) := divModOddWith2 w 3 s3 m3 pm2w qm3 q2
        let (q5, r5) := divModOddWith2 w 5 s5 m5 pm2w qm5 q3
        (q5, r2 + (r3 <<< 1) + r5 * 6)
    else
      let pm3w := repW (3 * w) ((n + 2) / 3) (((1 : Nat) <<< w) - 1)
      xs.map fun x =>
        let (q2, r2) := divMod2With pm2 x
        let (q3, r3) := divModOddWith2 w 3 s3 m3 pm2w qm3 q2
        let (q5, r5) := divModOddWith w 5 s5 m5 pm3w q3
        (q5, r2 + (r3 <<< 1) + r5 * 6)
  | 60 =>
    let pm4 := repW w n (((1 : Nat) <<< (w - 2)) - 1)
    let s3 := if Nat.beq (Nat.mod w 2) 1 then w else w + 1
    let m3 := (((1 : Nat) <<< s3) + 1) / 3
    let s5 := w + Nat.mod (6 - Nat.mod w 4) 4
    let m5 := (((1 : Nat) <<< s5) + 1) / 5
    let n2 := (n + 1) / 2
    let pm2w := repW (2 * w) n2 (((1 : Nat) <<< w) - 1)
    let qm3 := repW (2 * w) n2 (((1 : Nat) <<< (w - 1)) - 1)
    if Nat.ble s5 (w + 2) then
      let qm5 := repW (2 * w) n2 (((1 : Nat) <<< (w - 2)) - 1)
      xs.map fun x =>
        let (q4, r4) := divMod4With pm4 x
        let (q3, r3) := divModOddWith2 w 3 s3 m3 pm2w qm3 q4
        let (q5, r5) := divModOddWith2 w 5 s5 m5 pm2w qm5 q3
        (q5, r4 + (r3 <<< 2) + r5 * 12)
    else
      let pm3w := repW (3 * w) ((n + 2) / 3) (((1 : Nat) <<< w) - 1)
      xs.map fun x =>
        let (q4, r4) := divMod4With pm4 x
        let (q3, r3) := divModOddWith2 w 3 s3 m3 pm2w qm3 q4
        let (q5, r5) := divModOddWith w 5 s5 m5 pm3w q3
        (q5, r4 + (r3 <<< 2) + r5 * 12)
  | _ => xs.map fun x => (x, 0)

noncomputable def laneMin2With (w pm hi a b : Nat) : Nat :=
  let a0 := a &&& pm
  let b0 := b &&& pm
  let d0 := (a0 ||| hi) - b0
  let t0 := d0 &&& hi
  let m0 := t0 - (t0 >>> w)
  let r0 := (b0 &&& m0) ||| (a0 &&& (pm - m0))
  let a1 := (a >>> w) &&& pm
  let b1 := (b >>> w) &&& pm
  let d1 := (a1 ||| hi) - b1
  let t1 := d1 &&& hi
  let m1 := t1 - (t1 >>> w)
  let r1 := (b1 &&& m1) ||| (a1 &&& (pm - m1))
  r0 ||| (r1 <<< w)

noncomputable def listLaneMin (w n : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let g := (n + 1) / 2
    let pm := repW (2 * w) g (((1 : Nat) <<< w) - 1)
    let hi := repW (2 * w) g ((1 : Nat) <<< w)
    xs.foldl (laneMin2With w pm hi) x

noncomputable def foldMinLanes (w : Nat) : Nat → Nat → Nat
  | 0, x => x
  | d + 1, x =>
    if Nat.beq x 0 then 0
    else
      let h := 1 <<< d
      let s := w * h
      let lo := x &&& (((1 : Nat) <<< s) - 1)
      let hi := x >>> s
      if Nat.beq hi 0 then 0
      else
        let g := (h + 1) / 2
        let pm := repW (2 * w) g (((1 : Nat) <<< w) - 1)
        let hb := repW (2 * w) g ((1 : Nat) <<< w)
        foldMinLanes w d (laneMin2With w pm hb lo hi)

-- Early-abort sparse counter (structural on d, caps strictly at lim + 1)
noncomputable def cnzLim (w lim : Nat) : Nat → Nat → Nat → Nat
  | 0, x, acc => if Nat.beq x 0 then acc else acc + 1
  | d + 1, x, acc =>
    if Nat.beq x 0 then acc
    else if Nat.ble (lim + 1) acc then acc
    else
      let s := w * (1 <<< d)
      let acc1 := cnzLim w lim d (x &&& (((1 : Nat) <<< s) - 1)) acc
      if Nat.ble (lim + 1) acc1 then acc1
      else cnzLim w lim d (x >>> s) acc1

noncomputable def pickDbOne (w ds ovLim dq maxB : Nat) : Nat → Nat → Nat → Nat
  | 0, bestDb, _ => bestDb
  | steps + 1, bestDb, bestCost =>
    if Nat.beq bestDb 0 then 0
    else
      let cand := bestDb - 1
      let segN := 1 <<< ds
      let hiMask := repW w segN (((1 : Nat) <<< (w - cand)) - 1)
      let h := if Nat.beq cand 0 then dq else (dq >>> cand) &&& hiMask
      let nnz := cnzLim w ovLim ds h 0
      if Nat.ble (ovLim + 1) nnz then bestDb
      else
        let cost := segN * cand + nnz * (ds + (maxB - cand))
        if Nat.ble cost bestCost then
          pickDbOne w ds ovLim dq maxB steps cand cost
        else
          bestDb

-- Ascending-order sparse collector + balanced O(n log n) packer/decoder
noncomputable def collectNZ (w : Nat) : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, base, x, acc => if Nat.beq x 0 then acc else (base, x) :: acc
  | d + 1, base, x, acc =>
    if Nat.beq x 0 then acc
    else
      let h := 1 <<< d
      let s := w * h
      let acc' := collectNZ w d (base + h) (x >>> s) acc
      collectNZ w d base (x &&& (((1 : Nat) <<< s) - 1)) acc'

noncomputable def packPairsTree (eb vb : Nat) : Nat → Nat → List (Nat × Nat) → Nat × List (Nat × Nat)
  | _, 0, ps => (0, ps)
  | _, 1, [] => (0, [])
  | _, 1, (i, v) :: rest => ((i <<< vb) ||| v, rest)
  | 0, _, ps => (0, ps)
  | fuel + 1, n, ps =>
    let h := n >>> 1
    let (a, r1) := packPairsTree eb vb fuel h ps
    let (b, r2) := packPairsTree eb vb fuel (n - h) r1
    (a ||| (b <<< (eb * h)), r2)

noncomputable def encSparse (w ds x : Nat) : Nat × Nat × Nat :=
  if Nat.beq x 0 then (0, 0, 0)
  else
    let vb := maxLaneBits w ds x
    let ps := collectNZ w ds 0 x []
    let n := ps.length
    (n, vb, (packPairsTree (ds + vb) vb 24 n ps).1)

noncomputable def addSpTree (w eb vb emask vmask : Nat) : Nat → Nat → Nat → Nat → Nat
  | _, 0, _, _ => 0
  | _, 1, base, p =>
    let e := p &&& emask
    (e &&& vmask) <<< (w * ((e >>> vb) - base))
  | 0, _, _, _ => 0
  | fuel + 1, n, base, p =>
    let h := n >>> 1
    let sh := eb * h
    let pHi := p >>> sh
    let mid := (pHi &&& emask) >>> vb
    let a := addSpTree w eb vb emask vmask fuel h base (p &&& (((1 : Nat) <<< sh) - 1))
    let b := addSpTree w eb vb emask vmask fuel (n - h) mid pHi
    a ||| (b <<< (w * (mid - base)))

noncomputable def decSparse (w ds n vb p : Nat) : Nat :=
  if Nat.beq n 0 then 0
  else
    let eb := ds + vb
    let emask := ((1 : Nat) <<< eb) - 1
    let vmask := ((1 : Nat) <<< vb) - 1
    let firstIdx := (p &&& emask) >>> vb
    addSpTree w eb vb emask vmask 24 n firstIdx p <<< (w * firstIdx)

-- Balanced binary-tree segment slice & join
noncomputable def splitSegs (sb : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, x => [x]
  | _, 0, _ => []
  | _, 1, x => [x]
  | fuel + 1, n, x =>
    let h := n >>> 1
    let sh := sb * h
    splitSegs sb fuel h (x &&& (((1 : Nat) <<< sh) - 1)) ++ splitSegs sb fuel (n - h) (x >>> sh)

noncomputable def joinSegsAux (sb : Nat) : Nat → Nat → List Nat → Nat × List Nat
  | _, 0, xs => (0, xs)
  | _, 1, [] => (0, [])
  | _, 1, x :: xs => (x, xs)
  | 0, _, xs => (xs.headD 0, xs.tail)
  | fuel + 1, n, xs =>
    let h := n >>> 1
    let (a, r1) := joinSegsAux sb fuel h xs
    let (b, r2) := joinSegsAux sb fuel (n - h) r1
    (a ||| (b <<< (sb * h)), r2)

noncomputable def joinSegs (sb : Nat) (xs : List Nat) : Nat := (joinSegsAux sb 20 xs.length xs).1

noncomputable def transposeSegs : Nat → List (List Nat) → List (List Nat)
  | 0, _ => []
  | n + 1, xss =>
    (xss.map fun xs => xs.headD 0) :: transposeSegs n (xss.map List.tail)

-- Fast zero-block codec (strictly for very sparse r2 bsh=6 and ZRow B=512/1024 — NO pop16!)
noncomputable def encZB (B : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, x => if Nat.beq x 0 then (0, 0, 0) else (1, x, 1)
  | d + 1, x =>
    if Nat.beq x 0 then (0, 0, 0)
    else
      let h := 1 <<< d
      let s := B * h
      let (m0, p0, c0) := encZB B d (x &&& (((1 : Nat) <<< s) - 1))
      let (m1, p1, c1) := encZB B d (x >>> s)
      (m0 ||| (m1 <<< h), p0 ||| (p1 <<< (B * c0)), c0 + c1)

noncomputable def decZBAux (B mask : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, m, pay => if Nat.beq m 0 then (0, pay) else (pay &&& mask, pay >>> B)
  | d + 1, m, pay =>
    if Nat.beq m 0 then (0, pay)
    else
      let h := 1 <<< d
      let (a, p1) := decZBAux B mask d (m &&& (((1 : Nat) <<< h) - 1)) pay
      let (b, p2) := decZBAux B mask d (m >>> h) p1
      (a ||| (b <<< (B * h)), p2)

-- ZRow codec: sparse zero-blocks (r=0..111, B=1024/512) + b=2,4 lane-compact (r=196..233)
inductive ZCell where
  | z
  | r (v : Nat)
  | s (d m p : Nat)
  | c (db d v : Nat)

noncomputable def encZCell (b B : Nat) (doLane : Bool) (x : Nat) : ZCell :=
  if Nat.beq x 0 then .z
  else
    let bx := bitLen x
    let (bestSz, bestC) :=
      if doLane && Nat.ble 2 b then
        let nl := (bx + b - 1) / b
        let dl := if Nat.ble nl 1 then 0 else bitLen (nl - 1)
        let db := maxLaneBits b dl x
        if Nat.ble 1 db && Nat.ble (db + 1) b then
          let v := runCmpH (mkCmpHF b db 20 dl 0) x
          let sz := bitLen v + 16
          if Nat.ble sz bx then (sz, ZCell.c db dl v) else (bx, ZCell.r x)
        else (bx, ZCell.r x)
      else (bx, ZCell.r x)
    if Nat.beq B 0 then bestC
    else
      let nb := (bx + B - 1) / B
      let d := if Nat.ble nb 1 then 0 else bitLen (nb - 1)
      let (m, p, _) := encZB B d x
      let sz := bitLen m + bitLen p + 32
      if Nat.ble sz bestSz then .s d m p else bestC

noncomputable def encRowOpt (b B : Nat) (doLane : Bool) : Option (List (List Nat)) → Option (List (List ZCell))
  | none => none
  | some rss => some (rss.map fun rs => rs.map (encZCell b B doLane))

noncomputable def decZCell (b B mask : Nat) : ZCell → Nat
  | .z => 0
  | .r v => v
  | .s d m p => (decZBAux B mask d m p).1
  | .c db d v => runExpH (mkExpHF b db 20 d 1) v

noncomputable def decRowOpt (b B : Nat) : Option (List (List ZCell)) → Option (List (List Nat))
  | none => none
  | some rss =>
    let mask := ((1 : Nat) <<< B) - 1
    some (rss.map fun rs => rs.map (decZCell b B mask))

-- Per-class Comp7 tail & FOLD8 codec (cached mkCompactMasks + auto C2 odd mod-D0 shift!)
noncomputable def encR2 (ds bsh : Nat) (bp : Nat) : Nat × Nat :=
  if Nat.beq bp 0 then (0, 0)
  else let (m, p, _) := encZB (1 <<< bsh) (ds - bsh) bp; (m, p)

noncomputable def decR2 (ds bsh m p : Nat) : Nat :=
  if Nat.beq m 0 then 0
  else let B := 1 <<< bsh; (decZBAux B (((1 : Nat) <<< B) - 1) (ds - bsh) m p).1

inductive CEnt7 where
  | z
  | lo (db v : Nat)
  | loR2 (db v m2 p2 : Nat)
  | full (h v m2 p2 pH pR : Nat)

-- hdr: dbMin:6 | addC:4 | useD0:1 | c0:rest
inductive CSeg7 where
  | zero
  | seg (hdr rminC : Nat) (es : List CEnt7)

noncomputable def addUniqNat (x : Nat) (xs : List Nat) : List Nat :=
  if Nat.beq x 0 || xs.contains x then xs else x :: xs

noncomputable def getCmEntry (db : Nat) : List (Nat × List (Nat × Nat × Nat) × Nat) → List (Nat × Nat × Nat) × Nat
  | [] => ([], 0)
  | (k, cm, lm) :: r => if Nat.beq k db then (cm, lm) else getCmEntry db r

noncomputable def encSeg7 (w ds D0 r2Mode bsh ovPerCls : Nat) (cm1 : List (Nat × Nat × Nat)) (xs : List Nat) : CSeg7 :=
  if xs.all (fun x => Nat.beq x 0) then .zero
  else
    let segN := 1 <<< ds
    let laneMask := ((1 : Nat) <<< w) - 1
    -- Auto mod-D0 bias shift for C2 odd halves (majority of 3 lanes avoids rare diagonal lane 0!)
    let x0 := xs.headD 0
    let rm0 := (x0 &&& laneMask) % D0
    let rm1 := ((x0 >>> w) &&& laneMask) % D0
    let rm2 := ((x0 >>> (2 * w)) &&& laneMask) % D0
    let rem0 := if Nat.beq rm1 rm2 then rm1 else rm0
    let isFull := !(Nat.beq (x0 >>> (w * (segN - 1))) 0)
    let safeAdd :=
      if (Nat.beq D0 3 || Nat.beq D0 5) && !(Nat.beq rem0 0) && isFull then
        let m1 := repW w segN (1 <<< (w - 1))
        let m2 := repW w segN (1 <<< (w - 2))
        xs.all fun x => Nat.beq ((x &&& m1) &&& ((x &&& m2) <<< 1)) 0
      else false
    -- For short last segment of odd biased half, skip D0 to avoid huge remainder on zeros
    let (effD, addC) :=
      if (Nat.beq D0 3 || Nat.beq D0 5) && !(Nat.beq rem0 0) then
        if safeAdd then (D0, D0 - rem0) else (1, 0)
      else (D0, 0)
    let xsAdj := if Nat.beq addC 0 then xs else
      let addW := repW w segN addC
      xs.map (· + addW)
    let qrs0 := divModList w segN effD xsAdj
    let qs0 := qrs0.map Prod.fst
    let rs0 := qrs0.map Prod.snd
    let qr2 :=
      if Nat.beq r2Mode 0 then qs0.map fun q => (q, 0)
      else
        let pm2 := repW w segN (((1 : Nat) <<< (w - 1)) - 1)
        qs0.map (divMod2With pm2)
    let qs := qr2.map Prod.fst
    let r2s := qr2.map Prod.snd
    let rmin := if Nat.ble 30 D0 then 0 else listLaneMin w segN qs
    let c0 := if Nat.beq rmin 0 then 0 else foldMinLanes w ds rmin
    let rminSub := if Nat.beq c0 0 then rmin else rmin - repW w segN c0
    let dbMin := maxLaneBits w ds rminSub
    let rminC :=
      if Nat.beq dbMin 0 then 0
      else if Nat.ble w dbMin then rminSub
      else runCmpH (mkCmpHF w dbMin 20 ds 0) rminSub
    let dqs := if Nat.beq rmin 0 then qs else qs.map (· - rmin)
    let prep := dqs.map fun dq =>
      let maxB := maxLaneBits w ds dq
      let db :=
        if Nat.beq maxB 0 then 0
        else if Nat.beq ovPerCls 0 then maxB
        else pickDbOne w ds ovPerCls dq maxB 2 maxB (segN * maxB)
      (dq, maxB, db)
    let uniqD := prep.foldl (fun acc t =>
      let db := t.2.2
      if Nat.ble w db then acc else addUniqNat db acc) []
    let cmTab := uniqD.map fun db =>
      (db, mkCmpHF w db 20 ds 0, repW w segN (((1 : Nat) <<< db) - 1))
    let rec go : List (Nat × Nat × Nat) → List Nat → List Nat → List CEnt7
      | (dq, maxB, db) :: pr, r2 :: r2r, r0 :: r0r =>
        let (m2, p2) :=
          if Nat.beq r2 0 then (0, 0)
          else encR2 ds bsh (runCmpH cm1 r2)
        let (nR, vbR, pR) :=
          if Nat.beq effD 1 || Nat.beq r0 0 then (0, 0, 0)
          else encSparse w ds r0
        let lo :=
          if Nat.beq db 0 then 0
          else if Nat.ble w db then dq
          else
            let (cm, loMask) := getCmEntry db cmTab
            runCmpH cm (dq &&& loMask)
        let (nH, vbH, pH) :=
          if Nat.ble maxB db then (0, 0, 0)
          else encSparse w ds ((dq >>> db) &&& repW w segN (((1 : Nat) <<< (w - db)) - 1))
        let ent :=
          if Nat.beq nH 0 && Nat.beq nR 0 then
            if Nat.beq m2 0 then (if Nat.beq lo 0 then .z else .lo db lo)
            else .loR2 db lo m2 p2
          else
            .full (db ||| (nH <<< 6) ||| (vbH <<< 24) ||| (nR <<< 30) ||| (vbR <<< 48)) lo m2 p2 pH pR
        ent :: go pr r2r r0r
      | _, _, _ => []
    let useD := if Nat.beq effD 1 then 0 else 1
    .seg (dbMin ||| (addC <<< 6) ||| (useD <<< 10) ||| (c0 <<< 11)) rminC (go prep r2s rs0)

noncomputable def uniqDbs7 : List CEnt7 → List Nat → List Nat
  | [], a => a
  | .z :: r, a => uniqDbs7 r a
  | .lo db _ :: r, a => uniqDbs7 r (addUniqNat db a)
  | .loR2 db _ _ _ :: r, a => uniqDbs7 r (addUniqNat db a)
  | .full h _ _ _ _ _ :: r, a => uniqDbs7 r (addUniqNat (h &&& 0x3f) a)

noncomputable def getEmH (db : Nat) : List (Nat × List (Nat × Nat × Nat)) → List (Nat × Nat × Nat)
  | [] => []
  | (k, em) :: r => if Nat.beq k db then em else getEmH db r

noncomputable def decSeg7 (w ds D0 useR2 bsh phi : Nat) (em1 : List (Nat × Nat × Nat)) : CSeg7 → List Nat
  | .zero => List.replicate phi 0
  | .seg hdr rminC es =>
    let dbMin := hdr &&& 0x3f
    let addC := (hdr >>> 6) &&& 0xf
    let useD := (hdr >>> 10) &&& 1
    let c0 := hdr >>> 11
    let effD := if Nat.beq useD 0 then 1 else D0
    let segN := 1 <<< ds
    let addW := if Nat.beq addC 0 then 0 else repW w segN addC
    let rSub :=
      if Nat.beq dbMin 0 then 0
      else if Nat.ble w dbMin then rminC
      else runExpH (mkExpHF w dbMin 20 ds 1) rminC
    let rmin := if Nat.beq c0 0 then rSub else repW w segN c0 + rSub
    let ems := (uniqDbs7 es []).map fun db => (db, if Nat.ble w db then [] else mkExpHF w db 20 ds 1)
    let exp := fun db lo =>
      if Nat.beq db 0 then 0
      else if Nat.ble w db then lo
      else runExpH (getEmH db ems) lo
    let finish := fun v => if Nat.beq addC 0 then v else v - addW
    es.map fun
      | .z =>
        let q0 := if Nat.beq useR2 0 then rmin else rmin <<< 1
        finish (if Nat.beq effD 1 then q0 else q0 * effD)
      | .lo db lo =>
        let q := rmin + exp db lo
        let q0 := if Nat.beq useR2 0 then q else q <<< 1
        finish (if Nat.beq effD 1 then q0 else q0 * effD)
      | .loR2 db lo m2 p2 =>
        let q := rmin + exp db lo
        let q0 := (q <<< 1) ||| runExpH em1 (decR2 ds bsh m2 p2)
        finish (if Nat.beq effD 1 then q0 else q0 * effD)
      | .full h lo m2 p2 pH pR =>
        let db := h &&& 0x3f
        let nH := (h >>> 6) &&& 0x3ffff
        let vbH := (h >>> 24) &&& 0x3f
        let nR := (h >>> 30) &&& 0x3ffff
        let vbR := h >>> 48
        let b0 := rmin + exp db lo
        let q := if Nat.beq nH 0 then b0 else b0 + (decSparse w ds nH vbH pH <<< db)
        let q0 :=
          if Nat.beq useR2 0 then q
          else if Nat.beq m2 0 then q <<< 1
          else (q <<< 1) ||| runExpH em1 (decR2 ds bsh m2 p2)
        let base := if Nat.beq effD 1 then q0 else q0 * effD
        finish (if Nat.beq nR 0 then base else base + decSparse w ds nR vbR pR)

noncomputable def encWL7 (w ds D0 ur2 bsh ovPerCls : Nat) (cm1 : List (Nat × Nat × Nat)) (ws : List Nat) : Nat × List CSeg7 :=
  let maxBits := ws.foldl (fun a x => Nat.max a (bitLen x)) 0
  let sb := w * (1 <<< ds)
  let nSeg := if Nat.beq maxBits 0 then 0 else (maxBits + sb - 1) / sb
  let bySeg := transposeSegs nSeg (ws.map (splitSegs sb 20 nSeg))
  (ws.length, bySeg.map (encSeg7 w ds D0 ur2 bsh ovPerCls cm1))

noncomputable def decWL7 (w ds D0 ur2 bsh : Nat) (em1 : List (Nat × Nat × Nat)) (c : Nat × List CSeg7) : List Nat :=
  let (phi, segs) := c
  let sb := w * (1 <<< ds)
  (transposeSegs phi (segs.map (decSeg7 w ds D0 ur2 bsh phi em1))).map (joinSegs sb)

-- (k, D0, ds, ur2, bsh, hdrs, cw) — supports per-level ds (e.g. ds6 = ds - 1 for k=6!)
abbrev CTail7 := Nat × Nat × Nat × Nat × Nat × List (List Nat) × (Nat × List CSeg7)

noncomputable def encTail7 (w ds ds6 d6 r2Flags bsh ovPerCls : Nat) (xs : List (List (List Nat))) : List CTail7 :=
  let cm1 := if Nat.beq r2Flags 0 then [] else mkCmpHF w 1 20 ds 0
  xs.map fun grp => match grp with
  | [k] :: rows =>
    if Nat.beq k 1 then (1, 1, ds, 0, bsh, rows, (0, []))
    else if Nat.ble k 6 then
      let D0 := match k with | 3 => 3 | 4 => 2 | 5 => 5 | 6 => d6 | _ => 1
      let dsk := if Nat.beq k 6 then ds6 else ds
      let ur2 := if Nat.beq k 6 then 0 else (r2Flags >>> k) &&& 1
      let hdrs := rows.map fun (r : List Nat) => r.take 5
      let ws := rows.map fun (r : List Nat) => r.getD 5 0
      let ovk := if Nat.beq k 6 then 0 else ovPerCls
      (k, D0, dsk, ur2, bsh, hdrs, encWL7 w dsk D0 ur2 bsh ovk cm1 ws)
    else
      let ws := rows.map fun (r : List Nat) => r.getD 0 0
      (k, d6, ds6, 0, bsh, [], encWL7 w ds6 d6 0 bsh 0 cm1 ws)
  | _ => (0, 1, ds, 0, bsh, grp, (0, []))

noncomputable def decTail7 (w : Nat) (cs : List CTail7) : List (List (List Nat)) :=
  cs.map fun (k, D0, ds, ur2, bsh, hdrs, cw) =>
    if Nat.beq k 1 then [1] :: hdrs
    else if Nat.beq k 0 then hdrs
    else
      let em1 := if Nat.beq ur2 0 then [] else mkExpHF w 1 20 ds 1
      let ws := decWL7 w ds D0 ur2 bsh em1 cw
      if Nat.ble k 6 then [k] :: (hdrs.zip ws).map fun (h, x) => h ++ [x]
      else [k] :: ws.map fun x => [x]

-- FOLD8 Direct & Body/Tail codecs backed by Comp7 (works on both full & C2 halves!)
abbrev CFold7 :=
  Nat × Nat × Nat × Nat × List (List Nat) ×
  (Nat × List CSeg7) × (Nat × List CSeg7) × (Nat × List CSeg7) × (Nat × List CSeg7)

noncomputable def foldBTCh (w k m : Nat) (cm25 : List (Nat × Nat × Nat)) (raw : Nat) : Nat × Nat × Nat × Nat :=
  let a0 := raw &&& m
  let a1 := (raw >>> w) &&& m
  let a2 := (raw >>> (2 * w)) &&& m
  let a3 := (raw >>> (3 * w)) &&& m
  let a4 := (raw >>> (4 * w)) &&& m
  let a5 := (raw >>> (5 * w)) &&& m
  let a6 := (raw >>> (6 * w)) &&& m
  let a7 := (raw >>> (7 * w)) &&& m
  let (bS, bW, tS, tW) :=
    if Nat.beq k 2 then
      (a0+a1+a2+a3+a4+a5, 5*a0+4*a1+3*a2+2*a3+a4, a6+a7, a6)
    else if Nat.beq k 3 then
      (a0+a1+a2+a3+a4, 4*a0+3*a1+2*a2+a3, a5+a6+a7, 2*a5+a6)
    else
      (a0+a1+a2+a3, 3*a0+2*a1+a2, a4+a5+a6+a7, 3*a4+2*a5+a6)
  let c := runCmpH cm25
  (c bS, c bW, c tS, c tW)

noncomputable def prevBT (w k prevK0 : Nat) : Nat × Nat :=
  let m := ((1 : Nat) <<< w) - 1
  let p0 := prevK0 &&& m
  let p1 := (prevK0 >>> w) &&& m
  let p2 := (prevK0 >>> (2 * w)) &&& m
  let p3 := (prevK0 >>> (3 * w)) &&& m
  if Nat.beq k 2 then (p0 + p1, p0)
  else if Nat.beq k 3 then (p0 + p1 + p2, 2 * p0 + p1)
  else (p0 + p1 + p2 + p3, 3 * p0 + 2 * p1 + p2)

noncomputable def mapBTCh (w k m : Nat) (cm25 : List (Nat × Nat × Nat)) : List Nat → List Nat × List Nat × List Nat × List Nat
  | [] => ([], [], [], [])
  | ch :: rest =>
    let (a, b, c, d) := foldBTCh w k m cm25 ch
    let (as, bs, cs, ds) := mapBTCh w k m cm25 rest
    (a :: as, b :: bs, c :: cs, d :: ds)

noncomputable def encFBT7 (st0 w ds r2Flags bsh ovPerCls : Nat) (useD : Bool)
    (tailOut : List (List (List Nat))) : List CFold7 :=
  let nc := nChunkW st0
  let lc := 8 * KW
  let m := repW (8 * w) KW (((1 : Nat) <<< w) - 1)
  let cm25 := mkCmpHF (8 * w) 25 20 KPOW 0
  let cm1 := if Nat.beq r2Flags 0 then [] else mkCmpHF 25 1 20 ds 0
  tailOut.map fun grp => match grp with
  | [k] :: rows =>
    if Nat.beq k 1 then (1, 1, 0, bsh, rows, (0,[]), (0,[]), (0,[]), (0,[]))
    else
      let D0 := if useD then (match k with | 3 => 3 | 4 => 2 | _ => 1) else 1
      let ur2 := (r2Flags >>> k) &&& 1
      let btRows := rows.map fun r =>
        let (tS0, tW0) := prevBT w k (r.getD 4 0)
        let chs := splitRaw (w * lc) 9 nc (r.getD 5 0)
        let (bSs, bWs, tSs, tWs) := mapBTCh w k m cm25 chs
        let j := joinSegs (25 * KW)
        (r.take 4 ++ [tS0, tW0], j bSs, j bWs, j tSs, j tWs)
      let hdrs := btRows.map fun t => t.1
      let e := encWL7 25 ds D0 ur2 bsh ovPerCls cm1
      (k, D0, ur2, bsh, hdrs,
        e (btRows.map fun t => t.2.1),
        e (btRows.map fun t => t.2.2.1),
        e (btRows.map fun t => t.2.2.2.1),
        e (btRows.map fun t => t.2.2.2.2))
  | _ => (0, 1, 0, bsh, grp, (0,[]), (0,[]), (0,[]), (0,[]))

noncomputable def decFBT7 (st0 ds : Nat) (cs : List CFold7) : List (List (List Nat)) :=
  let nK := nChunkW st0 * KW
  let prevMask := ((1 : Nat) <<< (25 * (nK - 1))) - 1
  let needR2 := cs.any fun t => !(Nat.beq t.2.2.1 0)
  let em1 := if needR2 then mkExpHF 25 1 20 ds 1 else []
  cs.map fun (k, D0, ur2, bsh, hdrs, ebS, ebW, etS, etW) =>
    if Nat.beq k 1 then [1] :: hdrs
    else if Nat.beq k 0 then hdrs
    else
      let d := decWL7 25 ds D0 ur2 bsh em1
      let rec go : List (List Nat) → List Nat → List Nat → List Nat → List Nat → List (List Nat)
        | h :: hs, bS :: bSr, bW :: bWr, tS :: tSr, tW :: tWr =>
          let tSp := h.getD 4 0 + ((tS &&& prevMask) <<< 25)
          let tWp := h.getD 5 0 + ((tW &&& prevMask) <<< 25)
          (h.take 4 ++ [bS + tS, k * bS + bW + tW, tSp + bS, (8 - k) * tSp + tWp + bW]) ::
            go hs bSr bWr tSr tWr
        | _, _, _, _, _ => []
      [k] :: go hdrs (d ebS) (d ebW) (d etS) (d etW)

noncomputable def encFD7 (ds r2Flags bsh ovPerCls : Nat) (useD : Bool)
    (xs : List (List (List Nat))) : List CFold7 :=
  let cm1 := if Nat.beq r2Flags 0 then [] else mkCmpHF 25 1 20 ds 0
  xs.map fun grp => match grp with
  | [k] :: rows =>
    if Nat.beq k 1 then (1, 1, 0, bsh, rows, (0,[]), (0,[]), (0,[]), (0,[]))
    else
      let D0 := if useD then (match k with | 3 => 3 | 4 => 2 | _ => 1) else 1
      let ur2 := (r2Flags >>> k) &&& 1
      let hdrs := rows.map fun (r : List Nat) => r.take 4
      let e := fun idx => encWL7 25 ds D0 ur2 bsh ovPerCls cm1 (rows.map fun (r : List Nat) => r.getD idx 0)
      (k, D0, ur2, bsh, hdrs, e 4, e 5, e 6, e 7)
  | _ => (0, 1, 0, bsh, grp, (0,[]), (0,[]), (0,[]), (0,[]))

noncomputable def decFD7 (ds : Nat) (cs : List CFold7) : List (List (List Nat)) :=
  let needR2 := cs.any fun t => !(Nat.beq t.2.2.1 0)
  let em1 := if needR2 then mkExpHF 25 1 20 ds 1 else []
  cs.map fun (k, D0, ur2, bsh, hdrs, a, b, c, d) =>
    if Nat.beq k 1 then [1] :: hdrs
    else if Nat.beq k 0 then hdrs
    else
      let dec := decWL7 25 ds D0 ur2 bsh em1
      let rec go : List (List Nat) → List Nat → List Nat → List Nat → List Nat → List (List Nat)
        | h :: hs, x :: xr, y :: yr, z :: zr, w :: wr => (h ++ [x, y, z, w]) :: go hs xr yr zr wr
        | _, _, _, _, _ => []
      [k] :: go hdrs (dec a) (dec b) (dec c) (dec d)

end
end Comp
end F260

namespace F260
namespace CompSlice
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream Comp

noncomputable def cSegLenOk (phi : Nat) : CSeg7 → Bool
  | .zero => true
  | .seg _ _ es => Nat.beq es.length phi

noncomputable def cWLLenOk (phi : Nat) (cw : Nat × List CSeg7) : Bool :=
  Nat.beq cw.1 phi && cw.2.all (cSegLenOk phi)

noncomputable def tail7LenOk (k phi : Nat) : List CTail7 → Bool
  | [] => false
  | (k0, _, _, _, _, hdrs, cw) :: rest =>
    if Nat.beq k0 k then
      if Nat.beq k0 1 then Nat.beq hdrs.length phi
      else if Nat.beq k0 0 then false
      else if Nat.ble k0 6 then Nat.beq hdrs.length phi && cWLLenOk phi cw
      else cWLLenOk phi cw
    else if Nat.beq k0 0 then false
    else tail7LenOk k phi rest

noncomputable def fbt7LenOk (k phi : Nat) : List CFold7 → Bool
  | [] => false
  | (k0, _, ur2, _, hdrs, ebS, ebW, etS, etW) :: rest =>
    if Nat.beq k0 k then
      if Nat.beq k0 1 then Nat.beq hdrs.length phi
      else if Nat.beq k0 0 then false
      else Nat.beq ur2 0 && Nat.beq hdrs.length phi &&
        cWLLenOk phi ebS && cWLLenOk phi ebW && cWLLenOk phi etS && cWLLenOk phi etW
    else if Nat.beq k0 0 then false
    else fbt7LenOk k phi rest

noncomputable def decSeg7Idx (idxs : List Nat) (w ds D0 useR2 bsh _phi : Nat) (em1 : List (Nat × Nat × Nat)) : CSeg7 → List Nat
  | .zero => List.replicate idxs.length 0
  | .seg hdr rminC es =>
    decSeg7 w ds D0 useR2 bsh idxs.length em1 (.seg hdr rminC (idxs.map fun i => es.getD i .z))

noncomputable def decWL7Idx (idxs : List Nat) (w ds D0 ur2 bsh : Nat) (em1 : List (Nat × Nat × Nat)) (c : Nat × List CSeg7) : List Nat :=
  let (phi, segs) := c
  let sb := w * (1 <<< ds)
  (transposeSegs idxs.length (segs.map (decSeg7Idx idxs w ds D0 ur2 bsh phi em1))).map (joinSegs sb)

noncomputable def decTail7LvlIdx (idxs : List Nat) (w k : Nat) : List CTail7 → List (List Nat)
  | [] => []
  | (k0, D0, ds, ur2, bsh, hdrs, cw) :: rest =>
    if Nat.beq k0 k then
      if Nat.beq k0 1 then idxs.map fun i => hdrs.getD i []
      else if Nat.beq k0 0 then []
      else
        let em1 := if Nat.beq ur2 0 then [] else mkExpHF w 1 20 ds 1
        let ws := decWL7Idx idxs w ds D0 ur2 bsh em1 cw
        if Nat.ble k0 6 then (idxs.zip ws).map fun p => hdrs.getD p.1 [] ++ [p.2]
        else ws.map fun x => [x]
    else decTail7LvlIdx idxs w k rest

noncomputable def decFBT7LvlIdxAux (k prevMask : Nat) (hdrs : List (List Nat)) :
    List Nat → List Nat → List Nat → List Nat → List Nat → List (List Nat)
  | i :: ir, bS :: bSr, bW :: bWr, tS :: tSr, tW :: tWr =>
    let h := hdrs.getD i []
    let tSp := h.getD 4 0 + ((tS &&& prevMask) <<< 25)
    let tWp := h.getD 5 0 + ((tW &&& prevMask) <<< 25)
    (h.take 4 ++ [bS + tS, k * bS + bW + tW, tSp + bS, (8 - k) * tSp + tWp + bW]) ::
      decFBT7LvlIdxAux k prevMask hdrs ir bSr bWr tSr tWr
  | _, _, _, _, _ => []

noncomputable def decFBT7LvlIdx (idxs : List Nat) (st0 ds k : Nat) : List CFold7 → List (List Nat)
  | [] => []
  | (k0, D0, ur2, bsh, hdrs, ebS, ebW, etS, etW) :: rest =>
    if Nat.beq k0 k then
      if Nat.beq k0 1 then idxs.map fun i => hdrs.getD i []
      else if Nat.beq k0 0 then []
      else
        let nK := nChunkW st0 * KW
        let prevMask := ((1 : Nat) <<< (25 * (nK - 1))) - 1
        let d := decWL7Idx idxs 25 ds D0 ur2 bsh []
        decFBT7LvlIdxAux k0 prevMask hdrs idxs (d ebS) (d ebW) (d etS) (d etW)
    else decFBT7LvlIdx idxs st0 ds k rest

noncomputable def lookupTailIdx (idxs : List Nat) (st0 sh w k : Nat) (cs : List CTail7) : List LevelSum :=
  (decTail7LvlIdx idxs w k cs).map (uTail st0 sh w)

noncomputable def combC2TailIdx (idxs0 : List Nat) (st0 k sh w wOut : Nat) (evC odC : List CTail7) : List LevelSum :=
  let evs := decTail7LvlIdx idxs0 w k evC
  let ods := decTail7LvlIdx idxs0 w k odC
  let br := tailBiasRow st0 k sh w
  let st := st0 >>> sh
  let d := KPOW + stPowOf st
  let cm := if w = wOut then [] else mkCompactMasks w wOut (st * KW) 0 d
  let mk := fun isHi => (evs.zip ods).map fun p => uTailRepack st0 k sh w wOut cm (combC2Row isHi br p.1 p.2)
  mk false ++ mk true

noncomputable def combC2Fold8Idx (idxs0 : List Nat) (st0 k sh w ds : Nat) (evC odC : List CFold7) : List FoldSum :=
  let evs := decFBT7LvlIdx idxs0 st0 ds k evC
  let ods := decFBT7LvlIdx idxs0 st0 ds k odC
  let m := repW (8 * w) KW (((1 : Nat) <<< w) - 1)
  let cm25 := mkCompactMasks (8 * w) 25 KW 0 KPOW
  let br := fold8Row st0 k w m cm25 (tailBiasRow st0 k sh w)
  let mk := fun isHi => (evs.zip ods).map fun p => uFold8 st0 (combC2Row isHi br p.1 p.2)
  mk false ++ mk true

noncomputable def checkOneClassAt (sp : ModSpec) (cm : ClassMasks6) (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat)
    (s1 s2 s3 s4 s5 s6 s7 : LevelSum) (c : Nat) : Bool :=
  match buildLongTable sp logDs h1Totals c with
  | none => false
  | some [] => false
  | some ((_, e0) :: rest) =>
    let k4096 := 1260 * 4096
    let p1 := 1 <<< shOf sp 1
    let scLP := p1 * k4096 * s1.w0L +
      cm.m3.pk * cm.m3.ck * s3.w0L + cm.m5.pk * cm.m5.ck * s5.w0L + cm.m7.pk * cm.m7.ck * s7.w0L
    let scLN := p1 * 1260 * s1.cbL +
      cm.m2.pk * (cm.m2.ck * s2.w0U + k4096 * s2.cbU) + cm.m3.pk * 1260 * s3.cbL +
      cm.m4.pk * (cm.m4.ck * s4.w0U + k4096 * s4.cbU) + cm.m5.pk * 1260 * s5.cbL +
      cm.m6.pk * (cm.m6.ck * s6.w0U + k4096 * s6.cbU) + cm.m7.pk * 1260 * s7.cbL
    let scHP := p1 * (k4096 * s1.w0L + k4096 * s1.cbL) +
      cm.m2.pk * 1260 * s2.cbL + cm.m3.pk * (cm.m3.ck * s3.w0U + k4096 * s3.cbU) +
      cm.m4.pk * 1260 * s4.cbL + cm.m5.pk * (cm.m5.ck * s5.w0U + k4096 * s5.cbU) +
      cm.m6.pk * 1260 * s6.cbL + cm.m7.pk * (cm.m7.ck * s7.w0U + k4096 * s7.cbU)
    let scHN := cm.m2.pk * cm.m2.ck * s2.w0L + cm.m4.pk * cm.m4.ck * s4.w0L + cm.m6.pk * cm.m6.ck * s6.w0L
    checkClassStream sp cm kcs preps e0 rest scLP scLN scHP scHN
      s2.prevK0 s3.prevK0 s4.prevK0 s5.prevK0 s6.prevK0 s7.prevK0
      s2.chunks s3.chunks s4.chunks s5.chunks s6.chunks s7.chunks

noncomputable def checkClassSliceLoop (sp : ModSpec) (cm : ClassMasks6) (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat) (l1 : List LevelSum)
    (s2 s3 s4 s5 s6 s7 : List LevelSum) : List Nat → Nat → Bool
  | [], _ => true
  | c :: cs, j =>
    if checkOneClassAt sp cm kcs preps logDs h1Totals
        (l1.getD c emptyLevelSum)
        (s2.getD j emptyLevelSum) (s3.getD j emptyLevelSum) (s4.getD j emptyLevelSum)
        (s5.getD j emptyLevelSum) (s6.getD j emptyLevelSum) (s7.getD j emptyLevelSum) c then
      checkClassSliceLoop sp cm kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 cs (j + 1)
    else false

noncomputable def checkClassSliceOpt (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat)
    (kcsOpt : Option (List KnotChunk)) (logDs : List (Nat × Int × Nat × Nat)) (l1 : List LevelSum)
    (s2 s3 s4 s5 s6 s7 : List LevelSum) (idxs : List Nat) : Bool :=
  match kcsOpt with
  | none => false
  | some kcs =>
    let cm := mkModMasks sp w2 w3 w4 w5 w6 w7
    let preps := kcs.map (mkChunkPrep sp logDs)
    let h1Totals := mkH1Totals sp l1
    checkClassSliceLoop sp cm kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 idxs 0

noncomputable def checkClassSliceAuto (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat)
    (logDs : List (Nat × Int × Nat × Nat)) (l1 : List LevelSum)
    (s2 s3 s4 s5 s6 s7 : List LevelSum) (idxs : List Nat) : Bool :=
  checkClassSliceOpt sp w2 w3 w4 w5 w6 w7 (buildKnotChunks sp.st0) logDs l1 s2 s3 s4 s5 s6 s7 idxs

noncomputable def checkOneClassF8At (sp : ModSpec) (cm : ClassMasks6) (e25 : List Nat)
    (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat)
    (s1 : LevelSum) (s2 s3 s4 : FoldSum) (s5 s6 s7 : LevelSum) (c : Nat) : Bool :=
  match buildLongTable sp logDs h1Totals c with
  | none => false
  | some [] => false
  | some ((_, e0) :: rest) =>
    let k4096 := 1260 * 4096
    let p1 := 1 <<< shOf sp 1
    let scLP := p1 * k4096 * s1.w0L +
      cm.m3.pk * cm.m3.ck * s3.w0L + cm.m5.pk * cm.m5.ck * s5.w0L + cm.m7.pk * cm.m7.ck * s7.w0L
    let scLN := p1 * 1260 * s1.cbL +
      cm.m2.pk * (cm.m2.ck * s2.w0U + k4096 * s2.cbU) + cm.m3.pk * 1260 * s3.cbL +
      cm.m4.pk * (cm.m4.ck * s4.w0U + k4096 * s4.cbU) + cm.m5.pk * 1260 * s5.cbL +
      cm.m6.pk * (cm.m6.ck * s6.w0U + k4096 * s6.cbU) + cm.m7.pk * 1260 * s7.cbL
    let scHP := p1 * (k4096 * s1.w0L + k4096 * s1.cbL) +
      cm.m2.pk * 1260 * s2.cbL + cm.m3.pk * (cm.m3.ck * s3.w0U + k4096 * s3.cbU) +
      cm.m4.pk * 1260 * s4.cbL + cm.m5.pk * (cm.m5.ck * s5.w0U + k4096 * s5.cbU) +
      cm.m6.pk * 1260 * s6.cbL + cm.m7.pk * (cm.m7.ck * s7.w0U + k4096 * s7.cbU)
    let scHN := cm.m2.pk * cm.m2.ck * s2.w0L + cm.m4.pk * cm.m4.ck * s4.w0L + cm.m6.pk * cm.m6.ck * s6.w0L
    checkClassStreamF8 sp cm e25 kcs preps e0 rest scLP scLN scHP scHN
      s2.toStream s3.toStream s4.toStream s5.prevK0 s6.prevK0 s7.prevK0
      s5.chunks s6.chunks s7.chunks

noncomputable def checkClassSliceLoopF8 (sp : ModSpec) (cm : ClassMasks6) (e25 : List Nat)
    (kcs : List KnotChunk) (preps : List ChunkPrep)
    (logDs : List (Nat × Int × Nat × Nat)) (h1Totals : List Nat) (l1 : List LevelSum)
    (s2 s3 s4 : List FoldSum) (s5 s6 s7 : List LevelSum) : List Nat → Nat → Bool
  | [], _ => true
  | c :: cs, j =>
    if checkOneClassF8At sp cm e25 kcs preps logDs h1Totals
        (l1.getD c emptyLevelSum)
        (s2.getD j emptyFoldSum) (s3.getD j emptyFoldSum) (s4.getD j emptyFoldSum)
        (s5.getD j emptyLevelSum) (s6.getD j emptyLevelSum) (s7.getD j emptyLevelSum) c then
      checkClassSliceLoopF8 sp cm e25 kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 cs (j + 1)
    else false

noncomputable def checkClassSliceAutoF8 (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat)
    (logDs : List (Nat × Int × Nat × Nat)) (l1 : List LevelSum)
    (s2 s3 s4 : List FoldSum) (s5 s6 s7 : List LevelSum) (idxs : List Nat) : Bool :=
  match buildKnotChunks sp.st0 with
  | none => false
  | some kcs =>
    let cm := mkModMasks sp w2 w3 w4 w5 w6 w7
    let e25 := mkExpandMasks 128 25 KPOW 1
    let preps := kcs.map (mkChunkPrep sp logDs)
    let h1Totals := mkH1Totals sp l1
    checkClassSliceLoopF8 sp cm e25 kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 idxs 0

noncomputable def decRowOptAt (b B qi : Nat) : Option (List (List ZCell)) → List Nat
  | none => []
  | some rss =>
    let mask := ((1 : Nat) <<< B) - 1
    (rss.getD qi []).map (decZCell b B mask)

noncomputable def optZLen : Option (List (List ZCell)) → Nat
  | none => 0
  | some rss => rss.length

noncomputable def decRowOpt2At (b B qi : Nat) (x0 x1 : Option (List (List ZCell))) : List Nat :=
  let n0 := optZLen x0
  if qi < n0 then decRowOptAt b B qi x0 else decRowOptAt b B (qi - n0) x1

noncomputable def decRowOpt4At (b B qi : Nat) (x0 x1 x2 x3 : Option (List (List ZCell))) : List Nat :=
  let n0 := optZLen x0
  if qi < n0 then decRowOptAt b B qi x0
  else
    let q1 := qi - n0
    let n1 := optZLen x1
    if q1 < n1 then decRowOptAt b B q1 x1
    else
      let q2 := q1 - n1
      let n2 := optZLen x2
      if q2 < n2 then decRowOptAt b B q2 x2
      else decRowOptAt b B (q2 - n2) x3

noncomputable def findTail7Lvl1 (st0 sh w : Nat) : List CTail7 → List LevelSum
  | [] => []
  | (k0, _, _, _, _, hdrs, _) :: rest =>
    if Nat.beq k0 1 then hdrs.map (uTail st0 sh w) else findTail7Lvl1 st0 sh w rest

noncomputable def findFBT7Lvl1 (st0 sh w : Nat) : List CFold7 → List LevelSum
  | [] => []
  | (k0, _, _, _, hdrs, _, _, _, _) :: rest =>
    if Nat.beq k0 1 then hdrs.map (uTail st0 sh w) else findFBT7Lvl1 st0 sh w rest

noncomputable def exBatch (b : Nat) (s : List ModSpec) (rs : List Nat) : List (Option (List (List Nat))) :=
  let rm := mkRowMasks b
  rs.map (extractOneRowF rm s)

end
end CompSlice
end F260

