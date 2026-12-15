import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundThetaCore (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

def repMask : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | d + 1, w, m => repMask d (2 * w) (m ||| (m <<< w))

def M1_8K    : Nat := repMask 12 2 0x1
def M2_8K    : Nat := repMask 11 4 0x3
def M4_8K    : Nat := repMask 10 8 0x0f
def M8_8K    : Nat := repMask 9 16 0x00ff
def M16_8K   : Nat := repMask 8 32 0x0000ffff
def M32_8K   : Nat := repMask 7 64 0xffffffff
def M64_8K   : Nat := repMask 6 128 ((1 <<< 64) - 1)
def M128_8K  : Nat := repMask 5 256 ((1 <<< 128) - 1)
def M256_8K  : Nat := repMask 4 512 ((1 <<< 256) - 1)
def M512_8K  : Nat := repMask 3 1024 ((1 <<< 512) - 1)
def M1024_8K : Nat := repMask 2 2048 ((1 <<< 1024) - 1)
def M2048_8K : Nat := repMask 1 4096 ((1 <<< 2048) - 1)

def swarStep (w mask x : Nat) : Nat :=
  (x &&& mask) + ((x >>> w) &&& mask)

def pop8192 (x : Nat) : Nat :=
  let x := swarStep 1 M1_8K x
  let x := swarStep 2 M2_8K x
  let x := swarStep 4 M4_8K x
  let x := swarStep 8 M8_8K x
  let x := swarStep 16 M16_8K x
  let x := swarStep 32 M32_8K x
  let x := swarStep 64 M64_8K x
  let x := swarStep 128 M128_8K x
  let x := swarStep 256 M256_8K x
  let x := swarStep 512 M512_8K x
  let x := swarStep 1024 M1024_8K x
  let x := swarStep 2048 M2048_8K x
  (x &&& BLOCK_MASK4096) + (x >>> 4096)

def pop2048 (x : Nat) : Nat := pop8192 x

def pop256 (x : Nat) : Nat :=
  pop64 (x &&& MASK64) + pop64 ((x >>> 64) &&& MASK64) +
  pop64 ((x >>> 128) &&& MASK64) + pop64 (x >>> 192)

def extractCounts (popFn : Nat → Nat) (leafW : Nat) : Nat → Nat → List Nat → List Nat
  | 0, x, acc => popFn x :: acc
  | d + 1, x, acc =>
    let half := leafW <<< d
    let mask := (1 <<< half) - 1
    extractCounts popFn leafW d (x &&& mask) (extractCounts popFn leafW d (x >>> half) acc)

def segCounts64   (L0 depth : Nat) : List Nat := extractCounts pop64   64   depth (segPrimeMask L0 (64   <<< depth)) []
def segCounts256  (L0 depth : Nat) : List Nat := extractCounts pop256  256  depth (segPrimeMask L0 (256  <<< depth)) []
def segCounts2048 (L0 depth : Nat) : List Nat := extractCounts pop2048 2048 depth (segPrimeMask L0 (2048 <<< depth)) []
def segCounts8192 (L0 depth : Nat) : List Nat := extractCounts pop8192 8192 depth (segPrimeMask L0 (8192 <<< depth)) []
def segCounts8    (L0 depth : Nat) : List Nat := extractCounts pop64   8    depth (segPrimeMask L0 (8    <<< depth)) []
def segCounts16   (L0 depth : Nat) : List Nat := extractCounts pop64   16   depth (segPrimeMask L0 (16   <<< depth)) []

def C0_SW18 : Int := 261697226730647000

def TAIL_U0_SW18 : Int := 3150000000000000

structure SmallAcc where
  ok   : Bool
  pos  : Nat
  thLo : Int
  thHi : Int
  sLo  : Int
  sHi  : Int
  deriving DecidableEq, Repr

def checkExactBit (isP : Bool) (st : SmallAcc) : SmallAcc :=
  if !st.ok then st
  else
    let x0 : Nat := 2 * st.pos
    let p  : Nat := 2 * st.pos + 1
    let x2 : Nat := 2 * st.pos + 2
    let x0I : Int := (x0 : Int)
    let pI  : Int := (p : Int)
    let log0Lo := logPosLo18 x0 1
    let logPLo := logPosLo18 p 1
    let logPHi := logPosHi18 p 1
    let log2Lo := logPosLo18 x2 1
    let log2Hi := logPosHi18 x2 1
    let thLo' := if isP then st.thLo + logPLo else st.thLo
    let thHi' := if isP then st.thHi + logPHi else st.thHi
    let sLo'  := if isP then st.sLo + SW18 / pI else st.sLo
    let sHi'  := if isP then st.sHi + ceilDiv SW18 pI else st.sHi
    let okS1 :=
      if !Nat.ble 25 x0 then true
      else
        let ll0Lo := logPosLo18 log0Lo.toNat SW18_NAT
        let llPHi := logPosHi18 logPHi.toNat SW18_NAT
        let sqHi1000 : Int := (Nat.sqrt (p * 1000000) + 1 : Int)
        let budS := (120 * logPLo) / sqHi1000
        bleInt (st.sHi - ll0Lo - C0_SW18) budS &&
        bleInt (C0_SW18 + llPHi - st.sLo + TAIL_U0_SW18) budS
    let okS2 :=
      if !Nat.ble 25 p then true
      else
        let llPLo := logPosLo18 logPLo.toNat SW18_NAT
        let ll2Hi := logPosHi18 log2Hi.toNat SW18_NAT
        let sqHi1000 : Int := (Nat.sqrt (x2 * 1000000) + 1 : Int)
        let budS := (120 * log2Lo) / sqHi1000
        bleInt (sHi' - llPLo - C0_SW18) budS &&
        bleInt (C0_SW18 + ll2Hi - sLo' + TAIL_U0_SW18) budS
    let okT1 :=
      if !Nat.ble 2980 x0 then true
      else
        let sqLo : Int := (Nat.sqrt x0 : Int)
        let budT := (199 * sqLo * mulLo18 log0Lo log0Lo) / 5000
        bleInt (st.thHi - x0I * SW18) budT && bleInt (pI * SW18 - st.thLo) budT
    let okT2 :=
      if !Nat.ble 2980 x0 then true
      else
        let sqLo : Int := (Nat.sqrt p : Int)
        let budT := (199 * sqLo * mulLo18 logPLo logPLo) / 5000
        bleInt (thHi' - pI * SW18) budT && bleInt ((x2 : Int) * SW18 - thLo') budT
    { ok := okS1 && okS2 && okT1 && okT2, pos := st.pos + 1,
      thLo := thLo', thHi := thHi', sLo := sLo', sHi := sHi' }

def scanExactBits : Nat → Nat → SmallAcc → SmallAcc
  | 0, _, st => st
  | k + 1, w, st =>
    if !st.ok then st
    else scanExactBits k (w >>> 1) (checkExactBit (w &&& 1 == 1) st)

def walkExactBits : Nat → Nat → SmallAcc → SmallAcc
  | 0, w, st => scanExactBits 64 w st
  | d + 1, x, st =>
    if !st.ok then st
    else
      let half := 64 <<< d
      let mask := (1 <<< half) - 1
      let st1 := walkExactBits d (x &&& mask) st
      walkExactBits d (x >>> half) st1

def checkInterval245 (sLo24 sHi24 : Int) : Bool :=
  let log245Lo := logPosLo18 49 2
  let log25Lo  := logPosLo18 25 1
  let log25Hi  := logPosHi18 25 1
  let ll245Lo  := logPosLo18 log245Lo.toNat SW18_NAT
  let ll25Hi   := logPosHi18 log25Hi.toNat SW18_NAT
  let budS     := (3 * log25Lo) / (25 * 5)
  bleInt (sHi24 - ll245Lo - C0_SW18) budS &&
  bleInt (C0_SW18 + ll25Hi - sLo24 + TAIL_U0_SW18) budS

structure MidSmallAcc where
  ok    : Bool
  pos   : Nat
  thLo  : Int
  thHi  : Int
  sLo   : Int
  sHi   : Int
  logLo : Int
  logHi : Int
  llLo  : Int
  llHi  : Int
  deriving DecidableEq, Repr

def refreshMidSmall (st : MidSmallAcc) : MidSmallAcc :=
  let x := 2 * st.pos
  let lLo := logPosLo18 x 1
  let lHi := logPosHi18 x 1
  let llLo := logPosLo18 lLo.toNat SW18_NAT
  let llHi := logPosHi18 lHi.toNat SW18_NAT
  { st with logLo := lLo, logHi := lHi, llLo := llLo, llHi := llHi }

def checkMidSmallList (w : Nat) : List Nat → MidSmallAcc → MidSmallAcc
  | [], st => st
  | c :: cs, st =>
    if !st.ok then st
    else
      let xL : Nat := 2 * st.pos
      let xR : Nat := 2 * (st.pos + w)
      let xLI : Int := (xL : Int)
      let xRI : Int := (xR : Int)
      let wI  : Int := (w : Int)
      let dHi := ceilDiv (2 * wI * SW18) xLI
      let dLo := (2 * wI * SW18) / xLI - ceilDiv (2 * wI * wI * SW18) (xLI * xLI)
      let logRLo := st.logLo + dLo
      let logRHi := st.logHi + dHi
      let dlHi := divHi18 dHi st.logLo
      let dlLo := divLo18 dLo st.logHi - ceilDiv (mulHi18 dlHi dlHi) 2
      let llRLo := st.llLo + dlLo
      let llRHi := st.llHi + dlHi
      let cI : Int := (c : Int)
      let L : Int := (2 * st.pos + 1 : Int)
      let R : Int := (2 * (st.pos + w) - 1 : Int)
      let thLo' := st.thLo + cI * st.logLo
      let thHi' := st.thHi + cI * logRHi
      let sLo'  := st.sLo + (cI * SW18) / R
      let sHi'  := st.sHi + ceilDiv (cI * SW18) L
      let sqHi1000 : Int := (Nat.sqrt (xR * 1000000) + 1 : Int)
      let budS := (120 * logRLo) / sqHi1000
      let okS := bleInt (sHi' - st.llLo - C0_SW18) budS &&
                 bleInt (C0_SW18 + llRHi - st.sLo + TAIL_U0_SW18) budS
      let sqLo : Int := (Nat.sqrt xL : Int)
      let budT := (199 * sqLo * mulLo18 st.logLo st.logLo) / 5000
      let okT := bleInt (thHi' - xLI * SW18) budT && bleInt (xRI * SW18 - st.thLo) budT
      checkMidSmallList w cs
        { ok := okS && okT, pos := st.pos + w, thLo := thLo', thHi := thHi',
          sLo := sLo', sHi := sHi', logLo := logRLo, logHi := logRHi,
          llLo := llRLo, llHi := llRHi }

structure LargeThetaAcc where
  ok    : Bool
  pos   : Nat
  thLo  : Int
  thHi  : Int
  logLo : Int
  logHi : Int
  deriving DecidableEq, Repr

def checkLargeThetaList (w : Nat) : List Nat → LargeThetaAcc → LargeThetaAcc
  | [], st => st
  | c :: cs, st =>
    if !st.ok then st
    else
      let xL : Nat := 2 * st.pos
      let xR : Nat := 2 * (st.pos + w)
      let xLI : Int := (xL : Int)
      let xRI : Int := (xR : Int)
      let wI  : Int := (w : Int)
      let dHi := ceilDiv (2 * wI * SW18) xLI
      let dLo := (2 * wI * SW18) / xLI - ceilDiv (2 * wI * wI * SW18) (xLI * xLI)
      let logRLo := st.logLo + dLo
      let logRHi := st.logHi + dHi
      let cI : Int := (c : Int)
      let thLo' := st.thLo + cI * st.logLo
      let thHi' := st.thHi + cI * logRHi
      let sqLo : Int := (Nat.sqrt xL : Int)
      let bud := (sqLo * mulLo18 st.logLo st.logLo) / 50
      let ok1 := bleInt (thHi' - xLI * SW18) bud
      let ok2 := bleInt (xRI * SW18 - st.thLo) bud
      checkLargeThetaList w cs
        { ok := ok1 && ok2, pos := st.pos + w, thLo := thLo', thHi := thHi',
          logLo := logRLo, logHi := logRHi }

def checkLargeThetaSeg (w : Nat) (cs : List Nat) (pos : Nat) (thLo thHi : Int) : LargeThetaAcc :=
  let lLo := logPosLo18 (2 * pos) 1
  let lHi := logPosHi18 (2 * pos) 1
  checkLargeThetaList w cs { ok := true, pos := pos, thLo := thLo, thHi := thHi,
                             logLo := lLo, logHi := lHi }

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
