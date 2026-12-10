import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB14

noncomputable section
namespace Ap2PowWalk
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowLogShort Ap2PowBoxes Ap2PowEdges Ap2PowNode
open Ap2PowDensity Ap2PowLong Ap2PowSharpLong Ap2PowEndpointRank Ap2PowShortInt
open Ap2PowCenter Ap2PowRegisters Ap2PowResolvedCoarse Ap2PowGrid Ap2PowWheelData
open Ap2PowTiles Ap2PowTilesChecked Ap2PowHistBank Ap2PowHistTile Ap2PowHistLanes
open Ap2PowGroupFFT Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowAtomTuples
open scoped ArithmeticFunction.Moebius

def stepBoundsOk (bHi aHi loN hiN c201v : ℕ) (v : Bool) : Bool :=
  match v with
  | false => false
  | true =>
    match Nat.ble bHi aHi with
    | false => false
    | true =>
      match Nat.ble c201v loN with
      | true => false
      | false =>
        match Nat.ble c201v hiN with
        | true => false
        | false => true

def leafLoop (lt : Tree32) (stepBin facQ facQm1 h840 f840d f840_11 shift120H uSc capBv c224m1v c201v fac200Neg fac200Pos shPos shNeg : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Reg → List (ℕ × ℤ × ℕ) → RegFast → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    Option (ℕ × ℕ × ℕ × WalkState × RegFast)
  | 0, jl, l, _, _, reg, rest, rf, _, _, _, loW, hiW, _ =>
    some (loW, hiW, Nat.div l capBv, ⟨Nat.div l capBv, reg, rest⟩, rf)
  | rem + 1, jl, l, tI, sV, reg, rest, rf, nextU, cLoP, cLoN, loW, hiW, sh =>
    let ju := Nat.add jl stepBin
    let bTile := Nat.shiftRight ju 9
    let low := lowerAt16 lt ju
    let sV' := match Nat.beq bTile tI with | true => sV | false => (seedAt bTile).1
    let u := Nat.shiftRight (Nat.add (Nat.mul sV' low) c224m1v) 224
    let lEff := match Nat.ble 1000000000000 l with | true => l | false => 1000000000000
    let a := Nat.sub ju 4194304
    let ju1 := Nat.add ju 1
    match Nat.ble nextU u with
    | false =>
      let cHiP := Nat.add (Nat.add shift120H (Nat.mul rf.fNz11 ju1))
        (match rf.iuNn with | true => Nat.mul rf.hIu (Nat.mul u (Nat.add a 1)) | false => 0)
      let cHiN := match rf.iuNn with | true => rf.hConstLo | false => Nat.add rf.hConstLo (Nat.mul rf.hIu (Nat.mul u a))
      let cLoP' := match rf.ilNn with | true => Nat.add shift120H (Nat.mul rf.hIl (Nat.mul u a)) | false => shift120H
      let cLoN' := Nat.add (Nat.add rf.hConstHi (Nat.mul rf.fNz ju1))
        (match rf.ilNn with | true => 0 | false => Nat.mul rf.hIl (Nat.mul u (Nat.add a 1)))
      let numLo := Nat.sub (Nat.add (Nat.add fac200Neg (Nat.mul u uSc)) cLoN) (Nat.add cLoP shPos)
      let loN := Nat.div (Nat.add numLo facQm1) facQ
      let aHi := Nat.add (Nat.add fac200Pos (Nat.mul lEff uSc)) cHiN
      let bHi := Nat.add cHiP shNeg
      let numHi := Nat.sub aHi bHi
      let hiN := Nat.div numHi facQ
      match stepBoundsOk bHi aHi loN hiN c201v true with
      | false => none
      | true =>
        leafLoop lt stepBin facQ facQm1 h840 f840d f840_11 shift120H uSc capBv c224m1v c201v fac200Neg fac200Pos shPos shNeg
          rem ju u bTile sV' reg rest rf nextU cLoP' cLoN'
          (Nat.add loW (Nat.shiftLeft loN sh)) (Nat.add hiW (Nat.shiftLeft hiN sh)) (Nat.add sh 240)
    | true =>
      let du := Nat.div u capBv
      let res := stepRegList du reg rest
      let rf' := mkRegFast h840 f840d f840_11 res.1
      let nextU' := nextThresh capBv res.2
      let cHiP := Nat.add (Nat.add shift120H (Nat.mul rf'.fNz11 ju1))
        (match rf'.iuNn with | true => Nat.mul rf'.hIu (Nat.mul u (Nat.add a 1)) | false => 0)
      let cHiN := match rf'.iuNn with | true => rf'.hConstLo | false => Nat.add rf'.hConstLo (Nat.mul rf'.hIu (Nat.mul u a))
      let cLoP' := match rf'.ilNn with | true => Nat.add shift120H (Nat.mul rf'.hIl (Nat.mul u a)) | false => shift120H
      let cLoN' := Nat.add (Nat.add rf'.hConstHi (Nat.mul rf'.fNz ju1))
        (match rf'.ilNn with | true => 0 | false => Nat.mul rf'.hIl (Nat.mul u (Nat.add a 1)))
      let numLo := Nat.sub (Nat.add (Nat.add fac200Neg (Nat.mul u uSc)) cLoN) (Nat.add cLoP shPos)
      let loN := Nat.div (Nat.add numLo facQm1) facQ
      let aHi := Nat.add (Nat.add fac200Pos (Nat.mul lEff uSc)) cHiN
      let bHi := Nat.add cHiP shNeg
      let numHi := Nat.sub aHi bHi
      let hiN := Nat.div numHi facQ
      match stepBoundsOk bHi aHi loN hiN c201v rf'.valid with
      | false => none
      | true =>
        leafLoop lt stepBin facQ facQm1 h840 f840d f840_11 shift120H uSc capBv c224m1v c201v fac200Neg fac200Pos shPos shNeg
          rem ju u bTile sV' res.1 res.2 rf' nextU' cLoP' cLoN'
          (Nat.add loW (Nat.shiftLeft loN sh)) (Nat.add hiW (Nat.shiftLeft hiN sh)) (Nat.add sh 240)

def checkWordsAll (biasShift gMask topMask mLen loW hiW : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p1, p2) :: rest =>
    let pLo := Nat.land p1 mLen
    let pHi := Nat.land (Nat.shiftRight p2 240) mLen
    match Nat.ble biasShift pLo with
    | false => false
    | true =>
      match Nat.ble biasShift pHi with
      | false => false
      | true =>
        let xLo := Nat.sub pLo biasShift
        let xHi := Nat.sub pHi biasShift
        match Nat.beq (Nat.land xLo topMask) 0 with
        | false => false
        | true =>
          match Nat.beq (Nat.land xHi topMask) 0 with
          | false => false
          | true =>
            match Nat.beq (Nat.land (Nat.sub (Nat.add xLo gMask) loW) gMask) gMask with
            | false => false
            | true =>
              match Nat.beq (Nat.land (Nat.sub (Nat.add hiW gMask) xHi) gMask) gMask with
              | false => false
              | true => checkWordsAll biasShift gMask topMask mLen loW hiW rest

structure QuadLoCoeffs where
  P0 : ℕ
  P1 : ℕ
  P2 : ℕ
  N0 : ℕ
  N1 : ℕ
  N2 : ℕ

structure QuadHiCoeffs where
  P0 : ℕ
  P1 : ℕ
  P2 : ℕ
  N0 : ℕ
  N1 : ℕ
  N2 : ℕ

def mkQuadLo (kc : KConsts) (jl0 l0 budPosSc budNegSc : ℕ) (rf0 : RegFast)
    (S l0Lo e1Lo e2Lo e1Hi e2Hi : ℕ) : QuadLoCoeffs :=
  let a0 := jl0 - 4194304
  let u0Hi := l0 + e1Hi + e2Hi
  let u1Hi := e1Hi + 2 * e2Hi
  let bLoP0 := kc.fac200 + budNegSc + u0Hi * kc.uSc + rf0.hConstHi + rf0.fNz * (jl0 + 1)
  let bLoP1 := u1Hi * kc.uSc + rf0.fNz * S
  let bLoP2 := e2Hi * kc.uSc
  match rf0.ilNn with
  | true =>
    ⟨bLoP0, bLoP1, bLoP2,
     budPosSc + kc.shift120H + rf0.hIl * (l0Lo * a0),
     rf0.hIl * (l0Lo * S + e1Lo * a0),
     rf0.hIl * (e1Lo * S + e2Lo * a0)⟩
  | false =>
    ⟨bLoP0 + rf0.hIl * (l0 * (a0 + 1)),
     bLoP1 + rf0.hIl * (l0 * S + e1Hi * (a0 + 1)),
     bLoP2 + rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + 63 * (e2Hi * S)),
     budPosSc + kc.shift120H, 0, 0⟩

def mkQuadHi (kc : KConsts) (jl0 budPosSc budNegSc : ℕ) (rf0 : RegFast)
    (S l0 l0Lo e1Lo e2Lo e1Hi e2Hi : ℕ) : QuadHiCoeffs :=
  let a0 := jl0 - 4194304
  let ju0 := jl0 + S
  let a1 := a0 + S
  let u0Lo := l0Lo + e1Lo + e2Lo
  let u1Lo := e1Lo + 2 * e2Lo
  let u0Hi := l0 + e1Hi + e2Hi
  let u1Hi := e1Hi + 2 * e2Hi
  let bHiP0 := kc.fac200 + budPosSc + l0Lo * kc.uSc + rf0.hConstLo
  let bHiP1 := e1Lo * kc.uSc
  let bHiP2 := e2Lo * kc.uSc
  let bHiN0 := budNegSc + kc.shift120H + rf0.fNz11 * (ju0 + 1)
  let bHiN1 := rf0.fNz11 * S
  match rf0.iuNn with
  | true =>
    ⟨bHiP0, bHiP1, bHiP2,
     bHiN0 + rf0.hIu * (u0Hi * (a1 + 1)),
     bHiN1 + rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1)),
     rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + 63 * (e2Hi * S))⟩
  | false =>
    ⟨bHiP0 + rf0.hIu * (u0Lo * a1),
     bHiP1 + rf0.hIu * (u0Lo * S + u1Lo * a1),
     bHiP2 + rf0.hIu * (u1Lo * S + e2Lo * a1),
     bHiN0, bHiN1, 0⟩

def checkQuadCoeffs (kc : KConsts) (wsL : List (ℕ × ℕ)) (lo : QuadLoCoeffs) (hi : QuadHiCoeffs) : Bool :=
  let loP0 := (lo.P0 + kc.facQm1) / kc.facQ
  let loP1 := (lo.P1 + kc.facQm1) / kc.facQ
  let loP2 := (lo.P2 + kc.facQm1) / kc.facQ
  let loN0 := lo.N0 / kc.facQ
  let loN1 := lo.N1 / kc.facQ
  let loN2 := lo.N2 / kc.facQ
  let hiP0 := hi.P0 / kc.facQ
  let hiP1 := hi.P1 / kc.facQ
  let hiP2 := hi.P2 / kc.facQ
  let hiN0 := (hi.N0 + kc.facQm1) / kc.facQ
  let hiN1 := (hi.N1 + kc.facQm1) / kc.facQ
  let hiN2 := (hi.N2 + kc.facQm1) / kc.facQ
  match Nat.ble kc.c201v (loP0 + 63 * loP1 + 3969 * loP2) with
  | true => false
  | false =>
    match Nat.ble kc.c201v (loN0 + 63 * loN1 + 3969 * loN2) with
    | true => false
    | false =>
      match Nat.ble kc.c201v (hiP0 + 63 * hiP1 + 3969 * hiP2) with
      | true => false
      | false =>
        match Nat.ble kc.c201v (hiN0 + 63 * hiN1 + 3969 * hiN2) with
        | true => false
        | false =>
          let loPosW := loP0 * kc.ones64 + loP1 * kc.ramp64 + loP2 * kc.quad64
          let loNegW := loN0 * kc.ones64 + loN1 * kc.ramp64 + loN2 * kc.quad64
          let hiPosW := hiP0 * kc.ones64 + hiP1 * kc.ramp64 + hiP2 * kc.quad64
          let hiNegW := hiN0 * kc.ones64 + hiN1 * kc.ramp64 + hiN2 * kc.quad64
          match Nat.beq (Nat.land (loPosW + kc.gMask64 - loNegW) kc.gMask64) kc.gMask64 with
          | false => false
          | true =>
            match Nat.beq (Nat.land (hiPosW + kc.gMask64 - hiNegW) kc.gMask64) kc.gMask64 with
            | false => false
            | true =>
              checkWordsAll kc.biasShift64 kc.gMask64 kc.topMask64 kc.m64 (loPosW - loNegW) (hiPosW - hiNegW) wsL

def checkLeafQuadFast (kc : KConsts) (jl0 l0 budPosSc budNegSc : ℕ)
    (wsL : List (ℕ × ℕ)) (rf0 : RegFast) : Bool :=
  let S := kc.stepBin
  let l0Lo := l0 - 1
  let e1Lo := (l0Lo * S) >>> 22
  let e2Lo := (l0Lo * (S * S)) >>> 45
  let e1Hi := (l0 * S + 4194303) >>> 22
  let e2Hi := (513 * l0 * (S * S) + 18014398509481983) >>> 54
  checkQuadCoeffs kc wsL
    (mkQuadLo kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi)
    (mkQuadHi kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi)

def checkLeafFastBody (lt : Tree32) (kc : KConsts) (len jl0 juEnd b0 l0 uE : ℕ)
    (wsL : List (ℕ × ℕ)) (st0 : WalkState) (rf0 : RegFast) : Option (WalkState × RegFast) :=
  match rf0.valid with
  | false => none
  | true =>
    let suEnd := Nat.add (Nat.sqrt uE) 1
    let cuEnd :=
      match Nat.ble uE 1728000000000 with
      | true => 12000
      | false =>
        match Nat.ble uE 4096000000000 with
        | true => 16000
        | false =>
          match Nat.ble uE 8000000000000 with
          | true => 20000
          | false => 24000
    let lEff0 := match Nat.ble 1000000000000 l0 with | true => l0 | false => 1000000000000
    let bPos := Nat.div (Nat.shiftLeft lEff0 22) (Nat.mul 3360 (Nat.add juEnd 1))
    let bNeg := Nat.add (Nat.div (Nat.add (Nat.mul 243 suEnd) 99) 100)
      (Nat.shiftRight (Nat.add (Nat.mul (Nat.mul 2 cuEnd) (Nat.add juEnd 1)) 4194303) 22)
    let budPosSc := Nat.mul bPos kc.boxScaleQ
    let budNegSc := Nat.mul bNeg kc.boxScaleQ
    let nextU0 := nextThresh kc.capBv st0.rest
    let tryFast :=
      match Nat.beq len 64 with
      | false => false
      | true =>
        match Nat.ble 1000000000000 l0 with
        | false => false
        | true =>
          match Nat.ble nextU0 uE with
          | true => false
          | false =>
            match Nat.ble 4194304 jl0 with
            | false => false
            | true => checkLeafQuadFast kc jl0 l0 budPosSc budNegSc wsL rf0
    match tryFast with
    | true => some (⟨Nat.div uE kc.capBv, st0.reg, st0.rest⟩, rf0)
    | false =>
      let a0 := Nat.sub jl0 4194304
      let cLoP0 := match rf0.ilNn with | true => Nat.add kc.shift120H (Nat.mul rf0.hIl (Nat.mul l0 a0)) | false => kc.shift120H
      let cLoN0 := Nat.add (Nat.add rf0.hConstHi (Nat.mul rf0.fNz (Nat.add jl0 1)))
        (match rf0.ilNn with | true => 0 | false => Nat.mul rf0.hIl (Nat.mul l0 (Nat.add a0 1)))
      match leafLoop lt kc.stepBin kc.facQ kc.facQm1 kc.h840 kc.f840d kc.f840_11 kc.shift120H kc.uSc kc.capBv kc.c224m1v kc.c201v
          (Nat.add kc.fac200 budNegSc) (Nat.add kc.fac200 budPosSc) budPosSc budNegSc
          len jl0 l0 b0 (seedAt b0).1 st0.reg st0.rest rf0 nextU0 cLoP0 cLoN0 0 0 0 with
      | none => none
      | some (loW, hiW, _, stE, rfE) =>
        let (biasShift, gMask, topMask, mLen) :=
          match Nat.beq len 64 with
          | true => (kc.biasShift64, kc.gMask64, kc.topMask64, kc.m64)
          | false =>
            let oN := onesFuel 240 8 len
            (Nat.mul oN kc.c239m200v, Nat.shiftLeft oN 239, Nat.mul oN kc.top39Unit, Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 len)) 1)
        match checkWordsAll biasShift gMask topMask mLen loW hiW wsL with
        | true => some (stE, rfE)
        | false => none

def checkLeafFast (lt : Tree32) (kc : KConsts) (j0Start i0 len : ℕ) (wsL : List (ℕ × ℕ)) (st : WalkState) (rf : RegFast) :
    Option (WalkState × RegFast) :=
  let jl0 := Nat.add j0Start (Nat.mul kc.stepBin i0)
  let juEnd := Nat.add jl0 (Nat.mul kc.stepBin len)
  let b0 := Nat.shiftRight jl0 9
  let bE := Nat.shiftRight juEnd 9
  let s0 := (seedAt b0).1
  let sE := (seedAt bE).1
  let l0 := Nat.shiftRight (Nat.add (Nat.mul s0 (lowerAt16 lt jl0)) kc.c224m1v) 224
  let uE := Nat.shiftRight (Nat.add (Nat.mul sE (lowerAt16 lt juEnd)) kc.c224m1v) 224
  let d0 := Nat.div l0 kc.capBv
  let dE := Nat.div uE kc.capBv
  if Nat.ble 226353 b0 && Nat.ble bE 247754 && Nat.ble 4194305 l0 && Nat.ble uE 13824000000000 &&
     Nat.ble dE 27200 && Nat.ble st.dCur d0 then
    let needAdv0 := match st.rest with | [] => false | (d', _, _) :: _ => Nat.ble d' d0
    let st0 : WalkState := match needAdv0 with | false => ⟨d0, st.reg, st.rest⟩ | true => advanceReg d0 st
    let rf0 : RegFast := match needAdv0 with | false => rf | true => mkRegFast kc.h840 kc.f840d kc.f840_11 st0.reg
    checkLeafFastBody lt kc len jl0 juEnd b0 l0 uE wsL st0 rf0
  else none

def splitLeft (mask1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: rest => (Nat.land a mask1, Nat.land b mask1) :: splitLeft mask1 rest

def splitRight (sh : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: rest => (Nat.shiftRight a sh, Nat.shiftRight b sh) :: splitRight sh rest

def checkRangeFast (lt : Tree32) (kc : KConsts) (j0Start : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ) → WalkState → RegFast → Option (WalkState × RegFast)
  | _, _, 0, _, st, rf => some (st, rf)
  | 0, i0, len, wsL, st, rf =>
    match Nat.ble len 64 with
    | true => checkLeafFast lt kc j0Start i0 len wsL st rf
    | false => none
  | fuel + 1, i0, len, wsL, st, rf =>
    match Nat.ble len 64 with
    | true => checkLeafFast lt kc j0Start i0 len wsL st rf
    | false =>
      let m1 := Nat.shiftRight len 1
      let m2 := Nat.sub len m1
      let mask1 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 (Nat.add m1 1))) 1
      let sh := Nat.mul 240 m1
      match checkRangeFast lt kc j0Start fuel i0 m1 (splitLeft mask1 wsL) st rf with
      | none => none
      | some (st1, rf1) => checkRangeFast lt kc j0Start fuel (Nat.add i0 m1) m2 (splitRight sh wsL) st1 rf1

def checkChunkFast (k i0 len : ℕ) (words : List (ℕ × ℕ)) : Bool :=
  let kc := kConstsOf k
  let rf := rf0Of k
  let j0Start := Nat.mul (Nat.shiftLeft 1 k) (JStart k)
  let wsSlice := splitLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 (Nat.add len 1))) 1) (splitRight (Nat.mul 240 i0) words)
  decide (k ≤ 4 ∧ i0 + len ≤ NGrid k - 1 ∧ words.length = 2 * 2 ^ k) &&
  (checkRangeFast lowerTree32.1 kc j0Start 20 i0 len wsSlice initWalkState rf).isSome



private theorem stepBoundsOk_true {bHi aHi loN hiN c201v : ℕ} {v : Bool}
    (h : stepBoundsOk bHi aHi loN hiN c201v v = true) :
    v = true ∧ bHi ≤ aHi ∧ loN < c201v ∧ hiN < c201v := by
  unfold stepBoundsOk at h
  cases hv : v <;> rw [hv] at h
  · cases h
  · cases hba : Nat.ble bHi aHi <;> rw [hba] at h
    · cases h
    · cases hlo : Nat.ble c201v loN <;> rw [hlo] at h
      · cases hhi : Nat.ble c201v hiN <;> rw [hhi] at h
        · exact ⟨rfl, Nat.ble_eq.mp hba, ble_eq_false_lt hlo, ble_eq_false_lt hhi⟩
        · cases h
      · cases h

theorem cbrtApprox_ble (uE : ℕ) :
    (match Nat.ble uE 1728000000000 with | true => 12000 | false => match Nat.ble uE 4096000000000 with | true => 16000 | false => match Nat.ble uE 8000000000000 with | true => 20000 | false => 24000) =
      cbrtApprox uE := by
  unfold cbrtApprox
  cases h1 : Nat.ble uE 1728000000000 with
  | true => simp [Nat.ble_eq.mp h1]
  | false =>
    simp [Nat.not_le_of_gt (ble_eq_false_lt h1)]
    cases h2 : Nat.ble uE 4096000000000 with
    | true => simp [Nat.ble_eq.mp h2]
    | false =>
      simp [Nat.not_le_of_gt (ble_eq_false_lt h2)]
      cases h3 : Nat.ble uE 8000000000000 with
      | true => simp [Nat.ble_eq.mp h3]
      | false => simp [Nat.not_le_of_gt (ble_eq_false_lt h3)]

theorem leafLoop_sound {k i0 : ℕ} (hk : k ≤ 4) :
    ∀ (rem idx jl l tI sV : ℕ) (reg : Reg) (rest : List (ℕ × ℤ × ℕ)) (rf : RegFast)
      (nextU cLoP cLoN loW hiW sh : ℕ)
      (l0 bPos bNeg : ℕ)
      (loWEnd hiWEnd dEnd : ℕ) (stEnd : WalkState) (rfEnd : RegFast),
      let kc := mkKConsts k
      let budPosSc := bPos * kc.boxScaleQ
      let budNegSc := bNeg * kc.boxScaleQ
      let fac200Neg := kc.fac200 + budNegSc
      let fac200Pos := kc.fac200 + budPosSc
      jl = 2 ^ k * (JStart k + ws k * (i0 + idx)) →
      226353 ≤ jl / 512 →
      (jl + kc.stepBin * rem) / 512 < 247755 →
      l = edge jl →
      4194305 ≤ l →
      edge (jl + kc.stepBin * rem) ≤ 13824000000000 →
      edge (jl + kc.stepBin * rem) / capB ≤ 27200 →
      l0 ≤ l →
      bPos = (max 1000000000000 l0 <<< 22) / (3360 * (jl + kc.stepBin * rem + 1)) →
      (243 * (Nat.sqrt (edge (jl + kc.stepBin * rem)) + 1) + 99) / 100 +
        (2 * cbrtApprox (edge (jl + kc.stepBin * rem)) * (jl + kc.stepBin * rem + 1) + 4194303) >>> 22 ≤ bNeg →
      WalkInv ⟨l / capB, reg, rest⟩ →
      tI = jl / 512 →
      sV = (seedAt tI).1 →
      rf = mkRegFast kc.h840 kc.f840d kc.f840_11 reg →
      rf.valid = true →
      nextU = nextThresh capB rest →
      cLoP = (match rf.ilNn with | true => kc.shift120H + rf.hIl * (l * (jl - 4194304)) | false => kc.shift120H) →
      cLoN = (rf.hConstHi + rf.fNz * (jl + 1) + match rf.ilNn with | true => 0 | false => rf.hIl * (l * (jl - 4194304 + 1))) →
      sh = 240 * idx →
      loW < (2 ^ 240) ^ idx →
      hiW < (2 ^ 240) ^ idx →
      leafLoop lowerTree32.1 kc.stepBin kc.facQ kc.facQm1 kc.h840 kc.f840d kc.f840_11 kc.shift120H kc.uSc kc.capBv kc.c224m1v kc.c201v
          fac200Neg fac200Pos budPosSc budNegSc rem jl l tI sV reg rest rf nextU cLoP cLoN loW hiW sh =
        some (loWEnd, hiWEnd, dEnd, stEnd, rfEnd) →
      WalkInv stEnd ∧ rfEnd = mkRegFast kc.h840 kc.f840d kc.f840_11 stEnd.reg ∧
      stEnd.dCur = edge (2 ^ k * (JStart k + ws k * (i0 + idx + rem))) / capB ∧
      loWEnd < (2 ^ 240) ^ (idx + rem) ∧ hiWEnd < (2 ^ 240) ^ (idx + rem) ∧
      (∀ m < idx, lane 240 m loWEnd = lane 240 m loW ∧ lane 240 m hiWEnd = lane 240 m hiW) ∧
      (∀ m < rem,
        lane 240 (idx + m) loWEnd < 2 ^ 201 ∧ lane 240 (idx + m) hiWEnd < 2 ^ 201 ∧
        let jl_m := 2 ^ k * (JStart k + ws k * (i0 + idx + m))
        let ju_m := 2 ^ k * (JStart k + ws k * (i0 + idx + m + 1))
        let l_m := edge jl_m
        let u_m := edge ju_m
        let lEff_m := max 1000000000000 l_m
        let q := 4 * 2 ^ k
        226353 ≤ jl_m / 512 ∧ jl_m / 512 < 247755 ∧
        226353 ≤ ju_m / 512 ∧ ju_m / 512 < 247755 ∧
        4194305 ≤ l_m ∧ 4194305 ≤ u_m ∧ l_m ≤ u_m ∧ u_m ≤ 13824000000000 ∧ u_m / capB ≤ 27200 ∧
        loLimit q u_m
          (840 * (phiWheel : ℤ) * (centerUse capB l_m jl_m jbCapB (record (l_m / capB))).lo -
           840 * (fac q : ℤ) * ((record (l_m / capB)).nz : ℤ) * (dValK k : ℤ) * ((jl_m : ℤ) + 1))
          (budFloor lEff_m (ju_m + 1) u_m) ≤ (lane 240 (idx + m) loWEnd : ℤ) - 2 ^ 200 ∧
        (lane 240 (idx + m) hiWEnd : ℤ) - 2 ^ 200 ≤
          hiLimit q lEff_m
            (840 * (phiWheel : ℤ) * (centerUse capB u_m ju_m jbCapB (record (u_m / capB))).hi +
             840 * (fac q : ℤ) * (((record (u_m / capB)).nz : ℤ) * (dValK k : ℤ) + 11) * ((ju_m : ℤ) + 1))
            (budFloor lEff_m (ju_m + 1) u_m)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx jl l tI sV reg rest rf nextU cLoP cLoN loW hiW sh l0 bPos bNeg loWEnd hiWEnd dEnd stEnd rfEnd
      kc budPosSc budNegSc fac200Neg fac200Pos hjl_eq hj_lo hj_hi hl_eq hl_big _ _ _ _ _ hinv _ _ hrf _ _ _ _ _ hloW hhiW hgo
    simp only [leafLoop, Option.some.injEq, Prod.mk.injEq] at hgo
    rcases hgo with ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hinv, hrf, ?_, by simpa only [Nat.add_zero] using hloW, by simpa only [Nat.add_zero] using hhiW,
      fun m hm => ⟨rfl, rfl⟩, fun m hm => by omega⟩
    dsimp only
    simp only [nat_div_eq]
    rw [Nat.add_zero, ← hjl_eq, ← hl_eq]
    rfl
  | succ rem ih =>
    intro idx jl l tI sV reg rest rf nextU cLoP cLoN loW hiW sh l0 bPos bNeg loWEnd hiWEnd dEnd stEnd rfEnd
      kc budPosSc budNegSc fac200Neg fac200Pos hjl_eq hj_lo hj_hi hl_eq hl_big huE_cap huE_d hl0 hbPos hbNeg
      hinv htI hsV hrf hrf_val hnextU hcLoP hcLoN hsh hloW hhiW hgo
    have hm16 := stepBin_mod16 k hk
    have hstepBin_eq : kc.stepBin = 2 ^ k * ws k := by dsimp [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hjl_mod16 : jl % 16 = 0 := by
      rw [hjl_eq, mul_add, ← Nat.mul_assoc, Nat.add_mod, hm16.1, Nat.mul_mod, hm16.2]; simp
    set ju := jl + kc.stepBin
    have hju_eq : ju = 2 ^ k * (JStart k + ws k * (i0 + idx + 1)) := by
      dsimp only [ju]; rw [hjl_eq, hstepBin_eq]; ring
    have hju_mod16 : ju % 16 = 0 := by
      dsimp only [ju]; rw [hstepBin_eq, Nat.add_mod, hjl_mod16, hm16.2]
    have hju_end_eq : ju + kc.stepBin * rem = jl + kc.stepBin * (rem + 1) := by dsimp only [ju]; ring
    have hju_lo : 226353 ≤ ju / 512 := hj_lo.trans (Nat.div_le_div_right (Nat.le_add_right jl _))
    have hju_hi : ju / 512 < 247755 := lt_of_le_of_lt (Nat.div_le_div_right (by omega : ju ≤ jl + kc.stepBin * (rem + 1))) hj_hi
    set bTile := Nat.shiftRight ju 9
    have hbTile_eq : bTile = ju / 512 := by dsimp only [bTile]; rw [nat_shr_eq, Nat.shiftRight_eq_div_pow]
    set sV' := match Nat.beq bTile tI with | true => sV | false => (seedAt bTile).1
    have hsV' : sV' = (seedAt bTile).1 := by
      dsimp only [sV']
      cases hbeq : Nat.beq bTile tI with
      | true => rw [Nat.eq_of_beq_eq_true hbeq, hsV]
      | false => rfl
    set low := lowerAt16 lowerTree32.1 ju
    set u := Nat.shiftRight (Nat.add (Nat.mul sV' low) kc.c224m1v) 224
    have hu_eq : u = edge ju := by
      dsimp only [u, low]
      rw [hsV', hbTile_eq, ← Nat.shiftRight_eq_div_pow ju 9]
      exact fastEdge_eq hju_mod16
    have hlu : l ≤ u := by
      rw [hl_eq, hu_eq]
      exact edge_le_of_le_walk hj_lo hju_hi (Nat.le_add_right jl _)
    have hu_big : 4194305 ≤ u := hl_big.trans hlu
    have hu_le_uE : u ≤ edge (jl + kc.stepBin * (rem + 1)) := by
      rw [hu_eq]
      exact edge_le_of_le_walk hju_lo hj_hi (by omega : ju ≤ jl + kc.stepBin * (rem + 1))
    have hu_cap : u ≤ 13824000000000 := hu_le_uE.trans huE_cap
    have hu_d : u / capB ≤ 27200 := (Nat.div_le_div_right hu_le_uE).trans huE_d
    have hdu_ge : l / capB ≤ u / capB := Nat.div_le_div_right hlu
    have hq_pos : 0 < 4 * 2 ^ k := Nat.mul_pos (by decide) (Nat.two_pow_pos k)
    have hj_4194 : 4194304 ≤ jl := by
      have := (Nat.le_div_iff_mul_le (by decide : 0 < 512)).mp hj_lo; omega
    have hju_4194 : 4194304 ≤ ju := by omega
    have hshPos : budPosSc = (bPos : ℤ).toNat * boxScale (4 * 2 ^ k) := by
      dsimp [budPosSc, kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hshNeg : budNegSc = (bNeg : ℤ).toNat * boxScale (4 * 2 ^ k) := by
      dsimp [budNegSc, kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hbud := bud_leaf_le hl0 hu_le_uE (by omega : ju ≤ jl + kc.stepBin * (rem + 1)) hbPos hbNeg
    have hkc_q : kc.facQ = fac (4 * 2 ^ k) := by dsimp [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_qm1 : kc.facQm1 = fac (4 * 2 ^ k) - 1 := by dsimp [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_f200 : kc.fac200 = fac (4 * 2 ^ k) <<< 200 := by dsimp [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_uSc : kc.uSc = uScale := rfl
    have hkc_c201 : kc.c201v = 2 ^ 201 := by dsimp [kc, mkKConsts]
    have hkc_capB : kc.capBv = capB := rfl
    have hreg_l : reg = record (l / capB) := hinv.2.1
    have hcLo_eq : (cLoP : ℤ) - (cLoN : ℤ) =
        840 * (phiWheel : ℤ) * (centerUse capB l jl jbCapB (record (l / capB))).lo -
          840 * (fac (4 * 2 ^ k) : ℤ) * ((record (l / capB)).nz : ℤ) * (dValK k : ℤ) * ((jl : ℤ) + 1) := by
      rw [hcLoP, hcLoN, hrf, ← hreg_l]
      have h0 := cLo_nat_eq (x := l) hk hj_4194 (hrf ▸ hrf_val)
      dsimp only [kc] at h0 ⊢
      exact h0
    rw [leafLoop] at hgo
    have hfold_ju : Nat.add jl kc.stepBin = ju := rfl
    have hfold_bTile : Nat.shiftRight ju 9 = bTile := rfl
    have hfold_low : lowerAt16 lowerTree32.1 ju = low := rfl
    have hfold_sV' : (match Nat.beq bTile tI with | true => sV | false => (seedAt bTile).1) = sV' := rfl
    have hfold_u : Nat.shiftRight (Nat.add (Nat.mul sV' low) kc.c224m1v) 224 = u := rfl
    rw [hfold_ju, hfold_bTile, hfold_low, hfold_sV', hfold_u] at hgo
    dsimp only at hgo
    have hsplit : ∃ (reg' : Reg) (rest' : List (ℕ × ℤ × ℕ)) (rf' : RegFast) (nextU' cLoP' cLoN' loN hiN aHi bHi : ℕ),
        WalkInv ⟨u / capB, reg', rest'⟩ ∧
        rf' = mkRegFast kc.h840 kc.f840d kc.f840_11 reg' ∧
        rf'.valid = true ∧
        nextU' = nextThresh capB rest' ∧
        cLoP' = (match rf'.ilNn with | true => kc.shift120H + rf'.hIl * (u * (ju - 4194304)) | false => kc.shift120H) ∧
        cLoN' = (rf'.hConstHi + rf'.fNz * (ju + 1) + match rf'.ilNn with | true => 0 | false => rf'.hIl * (u * (ju - 4194304 + 1))) ∧
        bHi ≤ aHi ∧ loN < 2 ^ 201 ∧ hiN < 2 ^ 201 ∧
        loN = (((fac (4 * 2 ^ k) <<< 200) + u * uScale + cLoN + budNegSc) - (cLoP + budPosSc) + (fac (4 * 2 ^ k) - 1)) / fac (4 * 2 ^ k) ∧
        hiN = (aHi - bHi) / fac (4 * 2 ^ k) ∧
        (aHi = (fac (4 * 2 ^ k) <<< 200) + max 1000000000000 l * uScale + budPosSc +
          (match rf'.iuNn with | true => rf'.hConstLo | false => rf'.hConstLo + rf'.hIu * (u * (ju - 4194304)))) ∧
        (bHi = (kc.shift120H + rf'.fNz11 * (ju + 1) + match rf'.iuNn with | true => rf'.hIu * (u * (ju - 4194304 + 1)) | false => 0) + budNegSc) ∧
        leafLoop lowerTree32.1 kc.stepBin kc.facQ kc.facQm1 kc.h840 kc.f840d kc.f840_11 kc.shift120H kc.uSc kc.capBv kc.c224m1v kc.c201v
            fac200Neg fac200Pos budPosSc budNegSc rem ju u bTile sV' reg' rest' rf' nextU' cLoP' cLoN'
            (Nat.add loW (Nat.shiftLeft loN sh)) (Nat.add hiW (Nat.shiftLeft hiN sh)) (Nat.add sh 240) =
          some (loWEnd, hiWEnd, dEnd, stEnd, rfEnd) := by
      cases hnu : Nat.ble nextU u with
      | false =>
        rw [hnu] at hgo
        dsimp only at hgo
        set cHiP := Nat.add (Nat.add kc.shift120H (Nat.mul rf.fNz11 (Nat.add ju 1)))
          (match rf.iuNn with | true => Nat.mul rf.hIu (Nat.mul u (Nat.add (Nat.sub ju 4194304) 1)) | false => 0)
        set cHiN := match rf.iuNn with | true => rf.hConstLo | false => Nat.add rf.hConstLo (Nat.mul rf.hIu (Nat.mul u (Nat.sub ju 4194304)))
        set cLoP' := match rf.ilNn with | true => Nat.add kc.shift120H (Nat.mul rf.hIl (Nat.mul u (Nat.sub ju 4194304))) | false => kc.shift120H
        set cLoN' := Nat.add (Nat.add rf.hConstHi (Nat.mul rf.fNz (Nat.add ju 1)))
          (match rf.ilNn with | true => 0 | false => Nat.mul rf.hIl (Nat.mul u (Nat.add (Nat.sub ju 4194304) 1)))
        set lEff := match Nat.ble 1000000000000 l with | true => l | false => 1000000000000
        have hlEff_eq : lEff = max 1000000000000 l := by
          dsimp only [lEff]
          cases hb : Nat.ble 1000000000000 l with
          | true => dsimp only; have := Nat.ble_eq.mp hb; omega
          | false => dsimp only; have := ble_eq_false_lt hb; omega
        set numLo := Nat.sub (Nat.add (Nat.add fac200Neg (Nat.mul u kc.uSc)) cLoN) (Nat.add cLoP budPosSc)
        set loN := Nat.div (Nat.add numLo kc.facQm1) kc.facQ
        set aHi := Nat.add (Nat.add fac200Pos (Nat.mul lEff kc.uSc)) cHiN
        set bHi := Nat.add cHiP budNegSc
        set numHi := Nat.sub aHi bHi
        set hiN := Nat.div numHi kc.facQ
        cases hok : stepBoundsOk bHi aHi loN hiN kc.c201v true with
        | false => rw [hok] at hgo; dsimp only at hgo; cases hgo
        | true =>
          rw [hok] at hgo
          have hu_lt_next : u < nextU := ble_eq_false_lt hnu
          have hno_adv : stepRegList (u / capB) reg rest = (reg, rest) :=
            stepReg_no_adv_eq (hnextU ▸ hu_lt_next)
          have hinv' : WalkInv ⟨u / capB, reg, rest⟩ := by
            have ha := advanceReg_inv hinv hdu_ge hu_d
            simpa only [advanceReg, hno_adv] using ha
          obtain ⟨_, hba, hlo, hhi⟩ := stepBoundsOk_true hok
          refine ⟨reg, rest, rf, nextU, cLoP', cLoN', loN, hiN, aHi, bHi, hinv', hrf, hrf_val, hnextU, rfl, rfl,
            hba, hkc_c201 ▸ hlo, hkc_c201 ▸ hhi, ?_, ?_, ?_, rfl, hgo⟩
          · dsimp only [loN, numLo, fac200Neg, budNegSc]
            simp only [nat_div_eq, nat_add_eq, nat_sub_eq, nat_mul_eq]
            rw [← hkc_f200, ← hkc_qm1, ← hkc_q, hkc_uSc]
            have hadd : kc.fac200 + bNeg * kc.boxScaleQ + u * uScale + cLoN =
                kc.fac200 + u * uScale + cLoN + bNeg * kc.boxScaleQ := by ring
            rw [hadd]
          · dsimp only [hiN, numHi]
            simp only [nat_div_eq, nat_sub_eq]
            rw [← hkc_q]
          · dsimp only [aHi, fac200Pos, budPosSc, cHiN]
            simp only [nat_add_eq, nat_mul_eq, nat_sub_eq]
            rw [hlEff_eq, ← hkc_f200, hkc_uSc]
            have hcomm : kc.fac200 + bPos * kc.boxScaleQ + max 1000000000000 l * uScale =
                kc.fac200 + max 1000000000000 l * uScale + bPos * kc.boxScaleQ := by ring
            rw [hcomm]
      | true =>
        rw [hnu] at hgo
        dsimp only at hgo
        set du := Nat.div u kc.capBv
        set res := stepRegList du reg rest
        set rf' := mkRegFast kc.h840 kc.f840d kc.f840_11 res.1
        set nextU' := nextThresh kc.capBv res.2
        set cHiP := Nat.add (Nat.add kc.shift120H (Nat.mul rf'.fNz11 (Nat.add ju 1)))
          (match rf'.iuNn with | true => Nat.mul rf'.hIu (Nat.mul u (Nat.add (Nat.sub ju 4194304) 1)) | false => 0)
        set cHiN := match rf'.iuNn with | true => rf'.hConstLo | false => Nat.add rf'.hConstLo (Nat.mul rf'.hIu (Nat.mul u (Nat.sub ju 4194304)))
        set cLoP' := match rf'.ilNn with | true => Nat.add kc.shift120H (Nat.mul rf'.hIl (Nat.mul u (Nat.sub ju 4194304))) | false => kc.shift120H
        set cLoN' := Nat.add (Nat.add rf'.hConstHi (Nat.mul rf'.fNz (Nat.add ju 1)))
          (match rf'.ilNn with | true => 0 | false => Nat.mul rf'.hIl (Nat.mul u (Nat.add (Nat.sub ju 4194304) 1)))
        set lEff := match Nat.ble 1000000000000 l with | true => l | false => 1000000000000
        have hlEff_eq : lEff = max 1000000000000 l := by
          dsimp only [lEff]
          cases hb : Nat.ble 1000000000000 l with
          | true => dsimp only; have := Nat.ble_eq.mp hb; omega
          | false => dsimp only; have := ble_eq_false_lt hb; omega
        set numLo := Nat.sub (Nat.add (Nat.add fac200Neg (Nat.mul u kc.uSc)) cLoN) (Nat.add cLoP budPosSc)
        set loN := Nat.div (Nat.add numLo kc.facQm1) kc.facQ
        set aHi := Nat.add (Nat.add fac200Pos (Nat.mul lEff kc.uSc)) cHiN
        set bHi := Nat.add cHiP budNegSc
        set numHi := Nat.sub aHi bHi
        set hiN := Nat.div numHi kc.facQ
        cases hok : stepBoundsOk bHi aHi loN hiN kc.c201v rf'.valid with
        | false => rw [hok] at hgo; dsimp only at hgo; cases hgo
        | true =>
          rw [hok] at hgo
          have hinv' : WalkInv ⟨u / capB, res.1, res.2⟩ := advanceReg_inv hinv hdu_ge hu_d
          obtain ⟨hval', hba, hlo, hhi⟩ := stepBoundsOk_true hok
          refine ⟨res.1, res.2, rf', nextU', cLoP', cLoN', loN, hiN, aHi, bHi, hinv', rfl, hval', rfl, rfl, rfl,
            hba, hkc_c201 ▸ hlo, hkc_c201 ▸ hhi, ?_, ?_, ?_, rfl, hgo⟩
          · dsimp only [loN, numLo, fac200Neg, budNegSc]
            simp only [nat_div_eq, nat_add_eq, nat_sub_eq, nat_mul_eq]
            rw [← hkc_f200, ← hkc_qm1, ← hkc_q, hkc_uSc]
            have hadd : kc.fac200 + bNeg * kc.boxScaleQ + u * uScale + cLoN =
                kc.fac200 + u * uScale + cLoN + bNeg * kc.boxScaleQ := by ring
            rw [hadd]
          · dsimp only [hiN, numHi]
            simp only [nat_div_eq, nat_sub_eq]
            rw [← hkc_q]
          · dsimp only [aHi, fac200Pos, budPosSc, cHiN]
            simp only [nat_add_eq, nat_mul_eq, nat_sub_eq]
            rw [hlEff_eq, ← hkc_f200, hkc_uSc]
            have hcomm : kc.fac200 + bPos * kc.boxScaleQ + max 1000000000000 l * uScale =
                kc.fac200 + max 1000000000000 l * uScale + bPos * kc.boxScaleQ := by ring
            rw [hcomm]
    rcases hsplit with ⟨reg', rest', rf', nextU', cLoP', cLoN', loN, hiN, aHi, bHi,
      hinv', hrf', hrf_val', hnextU', hcLoP', hcLoN', hbHi_le, hloN_201, hhiN_201, hloN_eq, hhiN_eq, haHi_eq, hbHi_eq, hgo'⟩
    have hloN_240 : loN < 2 ^ 240 :=
      lt_trans hloN_201 (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 240))
    have hhiN_240 : hiN < 2 ^ 240 :=
      lt_trans hhiN_201 (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 240))
    have hloW1 : Nat.add loW (Nat.shiftLeft loN sh) < (2 ^ 240) ^ (idx + 1) := by
      rw [nat_add_eq, nat_shl_eq, hsh]; exact lt_pow_add_shift hloW hloN_240
    have hhiW1 : Nat.add hiW (Nat.shiftLeft hiN sh) < (2 ^ 240) ^ (idx + 1) := by
      rw [nat_add_eq, nat_shl_eq, hsh]; exact lt_pow_add_shift hhiW hhiN_240
    have hbPos' : bPos = (max 1000000000000 l0 <<< 22) / (3360 * (ju + kc.stepBin * rem + 1)) := by
      rw [hju_end_eq]; exact hbPos
    have hbNeg' : (243 * (Nat.sqrt (edge (ju + kc.stepBin * rem)) + 1) + 99) / 100 +
        (2 * cbrtApprox (edge (ju + kc.stepBin * rem)) * (ju + kc.stepBin * rem + 1) + 4194303) >>> 22 ≤ bNeg := by
      rw [hju_end_eq]; exact hbNeg
    have hih := ih (idx + 1) ju u bTile sV' reg' rest' rf' nextU' cLoP' cLoN'
      (Nat.add loW (Nat.shiftLeft loN sh)) (Nat.add hiW (Nat.shiftLeft hiN sh)) (Nat.add sh 240)
      l0 bPos bNeg loWEnd hiWEnd dEnd stEnd rfEnd
      hju_eq hju_lo (by rw [hju_end_eq]; exact hj_hi) hu_eq hu_big
      (by rw [hju_end_eq]; exact huE_cap) (by rw [hju_end_eq]; exact huE_d)
      (hl0.trans hlu) hbPos' hbNeg' hinv' hbTile_eq hsV' hrf' hrf_val' hnextU' hcLoP' hcLoN'
      (by rw [nat_add_eq, hsh]; ring) hloW1 hhiW1 hgo'
    rcases hih with ⟨hst_inv, hrfEnd, hst_d, hlo_lt, hhi_lt, hprev, hrem⟩
    refine ⟨hst_inv, hrfEnd, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [show i0 + (idx + 1) + rem = i0 + idx + (rem + 1) by omega] using hst_d
    · simpa only [show idx + 1 + rem = idx + (rem + 1) by omega] using hlo_lt
    · simpa only [show idx + 1 + rem = idx + (rem + 1) by omega] using hhi_lt
    · intro m hm
      have h1 := hprev m (by omega)
      have h2lo := lane_add_mul_lt (x := loN) (by decide : 0 < 240) hloW hm
      have h2hi := lane_add_mul_lt (x := hiN) (by decide : 0 < 240) hhiW hm
      rw [← hsh] at h2lo h2hi
      exact ⟨h1.1.trans h2lo, h1.2.trans h2hi⟩
    · intro m hm
      cases m with
      | zero =>
        simp only [Nat.add_zero]
        have hl_lo : lane 240 idx loWEnd = loN := by
          have h1 := (hprev idx (by omega)).1
          have h2 : lane 240 idx (loW + (loN <<< sh)) = loN := by
            rw [hsh]; exact lane_add_mul_eq hloW hloN_240
          exact h1.trans h2
        have hl_hi : lane 240 idx hiWEnd = hiN := by
          have h1 := (hprev idx (by omega)).2
          have h2 : lane 240 idx (hiW + (hiN <<< sh)) = hiN := by
            rw [hsh]; exact lane_add_mul_eq hhiW hhiN_240
          exact h1.trans h2
        rw [hl_lo, hl_hi]
        have hreg_u : reg' = record (u / capB) := hinv'.2.1
        have hcHi_eq :
            ((kc.shift120H + rf'.fNz11 * (ju + 1) +
              (match rf'.iuNn with | true => rf'.hIu * (u * (ju - 4194304 + 1)) | false => 0) : ℕ) : ℤ) -
            ((match rf'.iuNn with | true => rf'.hConstLo | false => rf'.hConstLo + rf'.hIu * (u * (ju - 4194304)) : ℕ) : ℤ) =
            840 * (phiWheel : ℤ) * (centerUse capB u ju jbCapB (record (u / capB))).hi +
              840 * (fac (4 * 2 ^ k) : ℤ) * (((record (u / capB)).nz : ℤ) * (dValK k : ℤ) + 11) * ((ju : ℤ) + 1) := by
          rw [← hreg_u, hrf']
          have h0 := cHi_nat_eq (x := u) hk hju_4194 (hrf' ▸ hrf_val')
          dsimp only [kc] at h0 ⊢
          exact h0
        have hlo_lim := loN_sound (q := 4 * 2 ^ k) (u := u) hq_pos hcLo_eq.symm hshPos hshNeg
          (Int.natCast_nonneg bPos) (Int.natCast_nonneg bNeg) hbud hloN_eq
        have haHi' : aHi = (fac (4 * 2 ^ k) <<< 200) + max 1000000000000 l * uScale + budPosSc +
            (match rf'.iuNn with | true => rf'.hConstLo | false => rf'.hConstLo + rf'.hIu * (u * (ju - 4194304))) := haHi_eq
        have hbHi' : bHi = (kc.shift120H + rf'.fNz11 * (ju + 1) +
            (match rf'.iuNn with | true => rf'.hIu * (u * (ju - 4194304 + 1)) | false => 0)) + budNegSc := by
          rw [hbHi_eq]
        have hhi_lim := hiN_sound (q := 4 * 2 ^ k) (lEff := max 1000000000000 l) (hiN := hiN) hq_pos
          (cHiP := kc.shift120H + rf'.fNz11 * (ju + 1) +
            (match rf'.iuNn with | true => rf'.hIu * (u * (ju - 4194304 + 1)) | false => 0))
          (cHiN := match rf'.iuNn with | true => rf'.hConstLo | false => rf'.hConstLo + rf'.hIu * (u * (ju - 4194304)))
          hcHi_eq.symm hshPos hshNeg (Int.natCast_nonneg bPos) (Int.natCast_nonneg bNeg) hbud
          (by rw [← haHi', ← hbHi']; exact hbHi_le)
          (by simp only [nat_div_eq, nat_sub_eq, nat_add_eq, nat_mul_eq]; rw [← haHi', ← hbHi']; exact hhiN_eq)
        refine ⟨hloN_201, hhiN_201, ?_⟩
        rw [← hjl_eq, ← hju_eq, ← hl_eq, ← hu_eq]
        exact ⟨hj_lo, lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_add_right jl _)) hj_hi,
          hju_lo, hju_hi, hl_big, hu_big, hlu, hu_cap, hu_d, hlo_lim, hhi_lim⟩
      | succ m' =>
        have hnext := hrem m' (by omega)
        simpa only [show idx + 1 + m' = idx + (m' + 1) by omega,
          show i0 + (idx + 1) + m' = i0 + idx + (m' + 1) by omega] using hnext

theorem exists_step_interval {f : ℕ → ℕ} :
    ∀ rem idx n, f idx ≤ n → n < f (idx + rem) → ∃ m < rem, f (idx + m) ≤ n ∧ n < f (idx + m + 1)
  | 0, _, _, hlo, hhi => by rw [Nat.add_zero] at hhi; omega
  | rem + 1, idx, n, hlo, hhi => by
    by_cases h1 : n < f (idx + 1)
    · exact ⟨0, by omega, hlo, h1⟩
    · obtain ⟨m, hm, h1', h2'⟩ := exists_step_interval rem (idx + 1) n (Nat.le_of_not_lt h1)
        (by simpa only [show idx + 1 + rem = idx + (rem + 1) by omega] using hhi)
      exact ⟨m + 1, by omega, by simpa only [show idx + 1 + m = idx + (m + 1) by omega] using h1',
        by simpa only [show idx + 1 + m + 1 = idx + (m + 1) + 1 by omega] using h2'⟩

theorem checkWordsAll_sound {len biasShift gMask topMask mLen loW hiW : ℕ}
    (hlen : 0 < len)
    (hbias : biasShift = Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
    (hg : gMask = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 len (fun _ => 1)) 239)
    (htop : topMask = Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (((1 <<< 39) - 1) <<< 201))
    (hmLen : mLen = (1 <<< (240 * len)) - 1)
    (hlo_lt : loW < (2 ^ 240) ^ len) (hhi_lt : hiW < (2 ^ 240) ^ len)
    (hlo_b : ∀ m < len, lane 240 m loW < 2 ^ 239)
    (hhi_b : ∀ m < len, lane 240 m hiW < 2 ^ 239) :
    ∀ (wsL : List (ℕ × ℕ)),
      checkWordsAll biasShift gMask topMask mLen loW hiW wsL = true →
      ∀ p ∈ wsL, ∀ m < len,
        (lane 240 m loW : ℤ) - 2 ^ 200 ≤ (lane 240 m p.1 : ℤ) - 2 ^ 239 ∧
        (lane 240 (m + 1) p.2 : ℤ) - 2 ^ 239 ≤ (lane 240 m hiW : ℤ) - 2 ^ 200 := by
  intro wsL hchk p hp m hm
  induction wsL with
  | nil => simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2⟩
    unfold checkWordsAll at hchk
    dsimp only at hchk
    set pLo := Nat.land p1 mLen
    set pHi := Nat.land (Nat.shiftRight p2 240) mLen
    cases h1 : Nat.ble biasShift pLo <;> rw [h1] at hchk <;> simp only at hchk
    · contradiction
    cases h2 : Nat.ble biasShift pHi <;> rw [h2] at hchk <;> simp only at hchk
    · contradiction
    cases h3 : Nat.beq (Nat.land (Nat.sub pLo biasShift) topMask) 0 <;> rw [h3] at hchk <;> simp only at hchk
    · contradiction
    cases h4 : Nat.beq (Nat.land (Nat.sub pHi biasShift) topMask) 0 <;> rw [h4] at hchk <;> simp only at hchk
    · contradiction
    cases h5 : Nat.beq (Nat.land (Nat.sub (Nat.add (Nat.sub pLo biasShift) gMask) loW) gMask) gMask <;> rw [h5] at hchk <;> simp only at hchk
    · contradiction
    cases h6 : Nat.beq (Nat.land (Nat.sub (Nat.add hiW gMask) (Nat.sub pHi biasShift)) gMask) gMask <;> rw [h6] at hchk <;> simp only at hchk
    · contradiction
    rcases List.mem_cons.mp hp with rfl | htl
    · have hm_lt : mLen < (2 ^ 240) ^ len := by
        rw [hmLen, Nat.one_shiftLeft, pow_mul]
        exact Nat.sub_lt (Nat.pow_pos (Nat.two_pow_pos 240)) (by omega)
      have hpLo_lt : pLo < (2 ^ 240) ^ len := by
        dsimp only [pLo]; rw [nat_land_eq]; exact Nat.lt_of_le_of_lt Nat.and_le_right hm_lt
      have hpHi_lt : pHi < (2 ^ 240) ^ len := by
        dsimp only [pHi]; rw [nat_land_eq]; exact Nat.lt_of_le_of_lt Nat.and_le_right hm_lt
      have hxLo_lt : pLo - biasShift < (2 ^ 240) ^ len := lt_of_le_of_lt (Nat.sub_le _ _) hpLo_lt
      have hxHi_lt : pHi - biasShift < (2 ^ 240) ^ len := lt_of_le_of_lt (Nat.sub_le _ _) hpHi_lt
      have h1_le : Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200) ≤ pLo := by
        rw [← hbias]; exact Nat.ble_eq.mp h1
      have h2_le : Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200) ≤ pHi := by
        rw [← hbias]; exact Nat.ble_eq.mp h2
      have h3_land : Nat.land (pLo - Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
          (Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (((1 <<< 39) - 1) <<< 201)) = 0 := by
        rw [← hbias, ← htop, ← nat_sub_eq]; exact Nat.eq_of_beq_eq_true h3
      have h4_land : Nat.land (pHi - Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
          (Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (((1 <<< 39) - 1) <<< 201)) = 0 := by
        rw [← hbias, ← htop, ← nat_sub_eq]; exact Nat.eq_of_beq_eq_true h4
      have hsubLo := swar_sub_bias len pLo hpLo_lt h1_le h3_land
      have hsubHi := swar_sub_bias len pHi hpHi_lt h2_le h4_land
      have hB_lt : 2 ^ 239 - 2 ^ 200 < 2 ^ 240 :=
        lt_trans (Nat.sub_lt (Nat.two_pow_pos 239) (Nat.two_pow_pos 200))
          (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 239 < 240))
      have hxLo_lane : ∀ r < len, lane 240 r (pLo - biasShift) = lane 240 r pLo - (2 ^ 239 - 2 ^ 200) := by
        rw [hbias]; exact lane_sub_packed_ones (2 ^ 239 - 2 ^ 200) hB_lt len pLo hpLo_lt (fun r hr => (hsubLo r hr).1)
      have hxHi_lane : ∀ r < len, lane 240 r (pHi - biasShift) = lane 240 r pHi - (2 ^ 239 - 2 ^ 200) := by
        rw [hbias]; exact lane_sub_packed_ones (2 ^ 239 - 2 ^ 200) hB_lt len pHi hpHi_lt (fun r hr => (hsubHi r hr).1)
      have hxLo_b : ∀ r < len, lane 240 r (pLo - biasShift) < 2 ^ 239 := by
        intro r hr; rw [hxLo_lane r hr]
        exact lt_trans (hsubLo r hr).2 (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239))
      have hxHi_b : ∀ r < len, lane 240 r (pHi - biasShift) < 2 ^ 239 := by
        intro r hr; rw [hxHi_lane r hr]
        exact lt_trans (hsubHi r hr).2 (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239))
      have h5' : Nat.land (pLo - biasShift + gMask - loW) gMask = gMask := by
        simpa only [nat_add_eq, nat_sub_eq] using Nat.eq_of_beq_eq_true h5
      have h6' : Nat.land (hiW + gMask - (pHi - biasShift)) gMask = gMask := by
        simpa only [nat_add_eq, nat_sub_eq] using Nat.eq_of_beq_eq_true h6
      have hle_lo := swar_le_of_mask len (pLo - biasShift) loW hxLo_lt hlo_lt hxLo_b hlo_b (hg ▸ h5') m hm
      have hle_hi := swar_le_of_mask len hiW (pHi - biasShift) hhi_lt hxHi_lt hhi_b hxHi_b (hg ▸ h6') m hm
      rw [hxLo_lane m hm] at hle_lo
      rw [hxHi_lane m hm] at hle_hi
      have hpLo_lane : lane 240 m pLo = lane 240 m p1 := by
        dsimp only [pLo]; rw [nat_land_eq, hmLen]; exact lane_and_mask hm
      have hpHi_lane : lane 240 m pHi = lane 240 (m + 1) p2 := by
        dsimp only [pHi]
        rw [nat_land_eq, hmLen, lane_and_mask hm, nat_shr_eq,
          show (240 : ℕ) = 240 * 1 by ring, lane_shiftRight, Nat.add_comm 1 m]
      have hb1 := (hsubLo m hm).1
      have hb2 := (hsubHi m hm).1
      rw [hpLo_lane] at hle_lo hb1
      rw [hpHi_lane] at hle_hi hb2
      have hpow200 : 2 ^ 200 ≤ 2 ^ 239 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by decide : 200 ≤ 239)
      exact ⟨swar_unbias_le hpow200 hb1 hle_lo, swar_unbias_ge hpow200 hb2 hle_hi⟩
    · exact ih hchk htl

private theorem checkQuadCoeffs_sound {k : ℕ}
    (kc : KConsts) (wsL : List (ℕ × ℕ)) (lo : QuadLoCoeffs) (hi : QuadHiCoeffs)
    (hkc_q : kc.facQ = fac (4 * 2 ^ k))
    (hkc_qm1 : kc.facQm1 = fac (4 * 2 ^ k) - 1)
    (hkc_c201 : kc.c201v = 2 ^ 201)
    (hkc_ones : kc.ones64 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1))
    (hkc_ramp : kc.ramp64 = Ap2PowMomentLaw.packed 240 64 (fun m => m))
    (hkc_quad : kc.quad64 = Ap2PowMomentLaw.packed 240 64 (fun m => m * m))
    (hkc_bias : kc.biasShift64 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
    (hkc_gMask : kc.gMask64 = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 64 (fun _ => 1)) 239)
    (hkc_top : kc.topMask64 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1) * (((1 <<< 39) - 1) <<< 201))
    (hkc_m64 : kc.m64 = (1 <<< (240 * 64)) - 1)
    (hfac_pos : 0 < kc.facQ)
    (hchk : checkQuadCoeffs kc wsL lo hi = true) :
    ∀ p ∈ wsL, ∀ m : ℕ, m < 64 → ∃ lo_m hi_m : ℕ,
      ((lo.P0 + m * lo.P1 + m * m * lo.P2 : ℤ) - (lo.N0 + m * lo.N1 + m * m * lo.N2 : ℤ) ≤
        (lo_m : ℤ) * (fac (4 * 2 ^ k) : ℤ)) ∧
      ((hi_m : ℤ) * (fac (4 * 2 ^ k) : ℤ) ≤
        (hi.P0 + m * hi.P1 + m * m * hi.P2 : ℤ) - (hi.N0 + m * hi.N1 + m * m * hi.N2 : ℤ)) ∧
      ((lo_m : ℤ) - 2 ^ 200 ≤ (lane 240 m p.1 : ℤ) - 2 ^ 239) ∧
      ((lane 240 (m + 1) p.2 : ℤ) - 2 ^ 239 ≤ (hi_m : ℤ) - 2 ^ 200) := by
  unfold checkQuadCoeffs at hchk
  dsimp only at hchk
  set loP0 := (lo.P0 + kc.facQm1) / kc.facQ
  set loP1 := (lo.P1 + kc.facQm1) / kc.facQ
  set loP2 := (lo.P2 + kc.facQm1) / kc.facQ
  set loN0 := lo.N0 / kc.facQ
  set loN1 := lo.N1 / kc.facQ
  set loN2 := lo.N2 / kc.facQ
  set hiP0 := hi.P0 / kc.facQ
  set hiP1 := hi.P1 / kc.facQ
  set hiP2 := hi.P2 / kc.facQ
  set hiN0 := (hi.N0 + kc.facQm1) / kc.facQ
  set hiN1 := (hi.N1 + kc.facQm1) / kc.facQ
  set hiN2 := (hi.N2 + kc.facQm1) / kc.facQ
  cases hb1 : Nat.ble kc.c201v (loP0 + 63 * loP1 + 3969 * loP2) with
  | true => rw [hb1] at hchk; dsimp only at hchk; cases hchk
  | false =>
  rw [hb1] at hchk; dsimp only at hchk
  cases hb2 : Nat.ble kc.c201v (loN0 + 63 * loN1 + 3969 * loN2) with
  | true => rw [hb2] at hchk; dsimp only at hchk; cases hchk
  | false =>
  rw [hb2] at hchk; dsimp only at hchk
  cases hb3 : Nat.ble kc.c201v (hiP0 + 63 * hiP1 + 3969 * hiP2) with
  | true => rw [hb3] at hchk; dsimp only at hchk; cases hchk
  | false =>
  rw [hb3] at hchk; dsimp only at hchk
  cases hb4 : Nat.ble kc.c201v (hiN0 + 63 * hiN1 + 3969 * hiN2) with
  | true => rw [hb4] at hchk; dsimp only at hchk; cases hchk
  | false =>
  rw [hb4] at hchk; dsimp only at hchk
  have hloP_lt : loP0 + 63 * loP1 + 3969 * loP2 < 2 ^ 201 := hkc_c201 ▸ ble_eq_false_lt hb1
  have hloN_lt : loN0 + 63 * loN1 + 3969 * loN2 < 2 ^ 201 := hkc_c201 ▸ ble_eq_false_lt hb2
  have hhiP_lt : hiP0 + 63 * hiP1 + 3969 * hiP2 < 2 ^ 201 := hkc_c201 ▸ ble_eq_false_lt hb3
  have hhiN_lt : hiN0 + 63 * hiN1 + 3969 * hiN2 < 2 ^ 201 := hkc_c201 ▸ ble_eq_false_lt hb4
  set loPosW := loP0 * kc.ones64 + loP1 * kc.ramp64 + loP2 * kc.quad64
  set loNegW := loN0 * kc.ones64 + loN1 * kc.ramp64 + loN2 * kc.quad64
  set hiPosW := hiP0 * kc.ones64 + hiP1 * kc.ramp64 + hiP2 * kc.quad64
  set hiNegW := hiN0 * kc.ones64 + hiN1 * kc.ramp64 + hiN2 * kc.quad64
  cases hmLo : Nat.beq (Nat.land (loPosW + kc.gMask64 - loNegW) kc.gMask64) kc.gMask64 with
  | false => rw [hmLo] at hchk; dsimp only at hchk; cases hchk
  | true =>
  rw [hmLo] at hchk; dsimp only at hchk
  cases hmHi : Nat.beq (Nat.land (hiPosW + kc.gMask64 - hiNegW) kc.gMask64) kc.gMask64 with
  | false => rw [hmHi] at hchk; dsimp only at hchk; cases hchk
  | true =>
  rw [hmHi] at hchk; dsimp only at hchk
  have hloSub := packed_quad_sub_sound hloP_lt hloN_lt (by
    have h1 := Nat.eq_of_beq_eq_true hmLo
    dsimp only [loPosW, loNegW] at h1
    rwa [hkc_ones, hkc_ramp, hkc_quad, hkc_gMask] at h1)
  have hhiSub := packed_quad_sub_sound hhiP_lt hhiN_lt (by
    have h1 := Nat.eq_of_beq_eq_true hmHi
    dsimp only [hiPosW, hiNegW] at h1
    rwa [hkc_ones, hkc_ramp, hkc_quad, hkc_gMask] at h1)
  rw [← hkc_ones, ← hkc_ramp, ← hkc_quad] at hloSub hhiSub
  have hloW_lt : loPosW - loNegW < (2 ^ 240) ^ 64 := hloSub.1
  have hhiW_lt : hiPosW - hiNegW < (2 ^ 240) ^ 64 := hhiSub.1
  have h201_239 : (2 ^ 201 : ℕ) < 2 ^ 239 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239)
  have hloW_239 : ∀ m < 64, lane 240 m (loPosW - loNegW) < 2 ^ 239 := fun m hm =>
    (hloSub.2 m hm).2.2.trans h201_239
  have hhiW_239 : ∀ m < 64, lane 240 m (hiPosW - hiNegW) < 2 ^ 239 := fun m hm =>
    (hhiSub.2 m hm).2.2.trans h201_239
  have hcw := checkWordsAll_sound (by decide : 0 < 64) hkc_bias hkc_gMask hkc_top hkc_m64
    hloW_lt hhiW_lt hloW_239 hhiW_239 wsL hchk
  have hqm1_eq : kc.facQm1 = kc.facQ - 1 := by rw [hkc_qm1, hkc_q]
  intro p hp m hm
  have hlo_lane_eq := hloSub.2 m hm
  have hhi_lane_eq := hhiSub.2 m hm
  have hlo_div_le := poly_div_le_comb lo.P0 lo.P1 lo.P2 lo.N0 lo.N1 lo.N2 kc.facQ m hfac_pos
    (by have h := hlo_lane_eq.1; dsimp only [loP0, loP1, loP2, loN0, loN1, loN2] at h; rwa [hqm1_eq] at h)
  have hhi_div_ge := poly_div_ge_comb hi.P0 hi.P1 hi.P2 hi.N0 hi.N1 hi.N2 kc.facQ m hfac_pos
    (by have h := hhi_lane_eq.1; dsimp only [hiP0, hiP1, hiP2, hiN0, hiN1, hiN2] at h; rwa [hqm1_eq] at h)
  rw [← hqm1_eq] at hlo_div_le hhi_div_ge
  rw [← hlo_lane_eq.2.1, hkc_q] at hlo_div_le
  rw [← hhi_lane_eq.2.1, hkc_q] at hhi_div_ge
  have hsw := hcw p hp m hm
  exact ⟨lane 240 m (loPosW - loNegW), lane 240 m (hiPosW - hiNegW), hlo_div_le, hhi_div_ge, hsw.1, hsw.2⟩

private theorem mkQuadLo_sound {k : ℕ}
    (kc : KConsts) (jl0 l0 budPosSc budNegSc : ℕ) (rf0 : RegFast)
    (S l0Lo e1Lo e2Lo e1Hi e2Hi m l_m u_m : ℕ)
    (hkc_f200 : kc.fac200 = fac (4 * 2 ^ k) <<< 200)
    (hkc_uSc : kc.uSc = uScale)
    (hm_lt : m < 64)
    (hl_lo_b : l0Lo + m * e1Lo + m * m * e2Lo ≤ l_m)
    (hl_hi_b : l_m ≤ l0 + m * e1Hi + m * m * e2Hi)
    (hu_hi_b : u_m ≤ (l0 + e1Hi + e2Hi) + m * (e1Hi + 2 * e2Hi) + m * m * e2Hi) :
    let c := mkQuadLo kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi
    let a0 := jl0 - 4194304
    let cLoP_m := match rf0.ilNn with | true => kc.shift120H + rf0.hIl * (l_m * (a0 + m * S)) | false => kc.shift120H
    let cLoN_m := rf0.hConstHi + rf0.fNz * ((jl0 + m * S) + 1) +
      (match rf0.ilNn with | true => 0 | false => rf0.hIl * (l_m * (a0 + m * S + 1)))
    fac (4 * 2 ^ k) <<< 200 + u_m * uScale + cLoN_m + budNegSc ≤ c.P0 + m * c.P1 + m * m * c.P2 ∧
    c.N0 + m * c.N1 + m * m * c.N2 ≤ cLoP_m + budPosSc := by
  intro c a0 cLoP_m cLoN_m
  set u0Hi := l0 + e1Hi + e2Hi
  set u1Hi := e1Hi + 2 * e2Hi
  set bLoP0 := kc.fac200 + budNegSc + u0Hi * kc.uSc + rf0.hConstHi + rf0.fNz * (jl0 + 1)
  set bLoP1 := u1Hi * kc.uSc + rf0.fNz * S
  set bLoP2 := e2Hi * kc.uSc
  have hu_sc : u_m * kc.uSc ≤ (u0Hi + m * u1Hi + m * m * e2Hi) * kc.uSc :=
    Nat.mul_le_mul_right kc.uSc hu_hi_b
  have hbase : kc.fac200 + budNegSc + u_m * kc.uSc + rf0.hConstHi + rf0.fNz * ((jl0 + m * S) + 1) ≤
      bLoP0 + m * bLoP1 + m * m * bLoP2 := by
    have hring : bLoP0 + m * bLoP1 + m * m * bLoP2 =
        kc.fac200 + budNegSc + (u0Hi + m * u1Hi + m * m * e2Hi) * kc.uSc + rf0.hConstHi + rf0.fNz * ((jl0 + m * S) + 1) := by
      dsimp only [bLoP0, bLoP1, bLoP2]; ring
    rw [hring]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hu_sc _) _) _
  constructor
  · dsimp only [c, mkQuadLo]
    cases hil : rf0.ilNn with
    | true =>
      dsimp only [cLoN_m]; rw [hil]; dsimp only
      rw [← hkc_f200, ← hkc_uSc]
      have hperm : kc.fac200 + u_m * kc.uSc + (rf0.hConstHi + rf0.fNz * (jl0 + m * S + 1) + 0) + budNegSc =
          kc.fac200 + budNegSc + u_m * kc.uSc + rf0.hConstHi + rf0.fNz * (jl0 + m * S + 1) := by ring
      rw [hperm]; exact hbase
    | false =>
      dsimp only [cLoN_m]; rw [hil]; dsimp only
      have hqp := quad_prod_hi l0 e1Hi e2Hi (a0 + 1) S m l_m hm_lt hl_hi_b
      have hmul : rf0.hIl * (l_m * (a0 + m * S + 1)) ≤
          rf0.hIl * (l0 * (a0 + 1)) + m * (rf0.hIl * (l0 * S + e1Hi * (a0 + 1))) +
            m * m * (rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + 63 * (e2Hi * S))) := by
        have h1 : l_m * (a0 + m * S + 1) = l_m * ((a0 + 1) + m * S) := by ring
        have hring : rf0.hIl * (l0 * (a0 + 1)) + m * (rf0.hIl * (l0 * S + e1Hi * (a0 + 1))) +
            m * m * (rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + 63 * (e2Hi * S))) =
            rf0.hIl * (l0 * (a0 + 1) + m * (l0 * S + e1Hi * (a0 + 1)) + m * m * (e1Hi * S + e2Hi * (a0 + 1) + 63 * (e2Hi * S))) := by ring
        rw [h1, hring]; exact Nat.mul_le_mul_left rf0.hIl hqp
      have hcomb : (bLoP0 + rf0.hIl * (l0 * (a0 + 1))) + m * (bLoP1 + rf0.hIl * (l0 * S + e1Hi * (a0 + 1))) +
          m * m * (bLoP2 + rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + 63 * (e2Hi * S))) =
          (bLoP0 + m * bLoP1 + m * m * bLoP2) +
            (rf0.hIl * (l0 * (a0 + 1)) + m * (rf0.hIl * (l0 * S + e1Hi * (a0 + 1))) +
              m * m * (rf0.hIl * (e1Hi * S + e2Hi * (a0 + 1) + 63 * (e2Hi * S)))) := by ring
      have hlhs : kc.fac200 + u_m * kc.uSc + (rf0.hConstHi + rf0.fNz * (jl0 + m * S + 1) + rf0.hIl * (l_m * (a0 + m * S + 1))) + budNegSc =
          (kc.fac200 + budNegSc + u_m * kc.uSc + rf0.hConstHi + rf0.fNz * (jl0 + m * S + 1)) +
            rf0.hIl * (l_m * (a0 + m * S + 1)) := by ring
      rw [← hkc_f200, ← hkc_uSc, hlhs, hcomb]
      exact Nat.add_le_add hbase hmul
  · dsimp only [c, mkQuadLo, cLoP_m]
    cases hil : rf0.ilNn with
    | true =>
      dsimp only
      have hqp := quad_prod_lo l0Lo e1Lo e2Lo a0 S m l_m hl_lo_b
      have hmul : rf0.hIl * (l0Lo * a0) + m * (rf0.hIl * (l0Lo * S + e1Lo * a0)) +
          m * m * (rf0.hIl * (e1Lo * S + e2Lo * a0)) ≤ rf0.hIl * (l_m * (a0 + m * S)) := by
        have hring : rf0.hIl * (l0Lo * a0) + m * (rf0.hIl * (l0Lo * S + e1Lo * a0)) +
            m * m * (rf0.hIl * (e1Lo * S + e2Lo * a0)) =
            rf0.hIl * (l0Lo * a0 + m * (l0Lo * S + e1Lo * a0) + m * m * (e1Lo * S + e2Lo * a0)) := by ring
        rw [hring]; exact Nat.mul_le_mul_left rf0.hIl hqp
      have hring1 : (budPosSc + kc.shift120H + rf0.hIl * (l0Lo * a0)) +
          m * (rf0.hIl * (l0Lo * S + e1Lo * a0)) + m * m * (rf0.hIl * (e1Lo * S + e2Lo * a0)) =
          (kc.shift120H + budPosSc) +
            (rf0.hIl * (l0Lo * a0) + m * (rf0.hIl * (l0Lo * S + e1Lo * a0)) +
              m * m * (rf0.hIl * (e1Lo * S + e2Lo * a0))) := by ring
      have hring2 : kc.shift120H + rf0.hIl * (l_m * (a0 + m * S)) + budPosSc =
          (kc.shift120H + budPosSc) + rf0.hIl * (l_m * (a0 + m * S)) := by ring
      rw [hring1, hring2]; exact Nat.add_le_add_left hmul _
    | false => dsimp only; exact Nat.le_of_eq (by ring)

private theorem mkQuadHi_sound {k : ℕ}
    (kc : KConsts) (jl0 budPosSc budNegSc : ℕ) (rf0 : RegFast)
    (S l0 l0Lo e1Lo e2Lo e1Hi e2Hi m l_m u_m : ℕ)
    (hkc_f200 : kc.fac200 = fac (4 * 2 ^ k) <<< 200)
    (hkc_uSc : kc.uSc = uScale)
    (hm_lt : m < 64)
    (hl_lo_b : l0Lo + m * e1Lo + m * m * e2Lo ≤ l_m)
    (hu_lo_b : (l0Lo + e1Lo + e2Lo) + m * (e1Lo + 2 * e2Lo) + m * m * e2Lo ≤ u_m)
    (hu_hi_b : u_m ≤ (l0 + e1Hi + e2Hi) + m * (e1Hi + 2 * e2Hi) + m * m * e2Hi) :
    let c := mkQuadHi kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi
    let a1 := (jl0 - 4194304) + S
    let cHiP_m := kc.shift120H + rf0.fNz11 * ((jl0 + (m + 1) * S) + 1) +
      (match rf0.iuNn with | true => rf0.hIu * (u_m * (a1 + m * S + 1)) | false => 0)
    let cHiN_m := match rf0.iuNn with | true => rf0.hConstLo | false => rf0.hConstLo + rf0.hIu * (u_m * (a1 + m * S))
    c.P0 + m * c.P1 + m * m * c.P2 ≤ (fac (4 * 2 ^ k) <<< 200) + l_m * uScale + budPosSc + cHiN_m ∧
    cHiP_m + budNegSc ≤ c.N0 + m * c.N1 + m * m * c.N2 := by
  intro c a1 cHiP_m cHiN_m
  set ju0 := jl0 + S
  set u0Lo := l0Lo + e1Lo + e2Lo
  set u1Lo := e1Lo + 2 * e2Lo
  set u0Hi := l0 + e1Hi + e2Hi
  set u1Hi := e1Hi + 2 * e2Hi
  set bHiP0 := kc.fac200 + budPosSc + l0Lo * kc.uSc + rf0.hConstLo
  set bHiP1 := e1Lo * kc.uSc
  set bHiP2 := e2Lo * kc.uSc
  set bHiN0 := budNegSc + kc.shift120H + rf0.fNz11 * (ju0 + 1)
  set bHiN1 := rf0.fNz11 * S
  constructor
  · have hl_sc : (l0Lo + m * e1Lo + m * m * e2Lo) * kc.uSc ≤ l_m * kc.uSc :=
      Nat.mul_le_mul_right kc.uSc hl_lo_b
    have hbase : bHiP0 + m * bHiP1 + m * m * bHiP2 ≤ kc.fac200 + budPosSc + l_m * kc.uSc + rf0.hConstLo := by
      have hring : bHiP0 + m * bHiP1 + m * m * bHiP2 =
          kc.fac200 + budPosSc + (l0Lo + m * e1Lo + m * m * e2Lo) * kc.uSc + rf0.hConstLo := by
        dsimp only [bHiP0, bHiP1, bHiP2]; ring
      rw [hring]
      exact Nat.add_le_add_right (Nat.add_le_add_left hl_sc _) _
    dsimp only [c, mkQuadHi, cHiN_m]
    cases hiu : rf0.iuNn with
    | true =>
      dsimp only; rw [← hkc_f200, ← hkc_uSc]
      have hperm : kc.fac200 + l_m * kc.uSc + budPosSc + rf0.hConstLo =
          kc.fac200 + budPosSc + l_m * kc.uSc + rf0.hConstLo := by ring
      rwa [hperm]
    | false =>
      dsimp only
      have hqp := quad_prod_lo u0Lo u1Lo e2Lo a1 S m u_m hu_lo_b
      have hmul : rf0.hIu * (u0Lo * a1) + m * (rf0.hIu * (u0Lo * S + u1Lo * a1)) +
          m * m * (rf0.hIu * (u1Lo * S + e2Lo * a1)) ≤ rf0.hIu * (u_m * (a1 + m * S)) := by
        have hring : rf0.hIu * (u0Lo * a1) + m * (rf0.hIu * (u0Lo * S + u1Lo * a1)) +
            m * m * (rf0.hIu * (u1Lo * S + e2Lo * a1)) =
            rf0.hIu * (u0Lo * a1 + m * (u0Lo * S + u1Lo * a1) + m * m * (u1Lo * S + e2Lo * a1)) := by ring
        rw [hring]; exact Nat.mul_le_mul_left rf0.hIu hqp
      have hcomb : (bHiP0 + rf0.hIu * (u0Lo * a1)) + m * (bHiP1 + rf0.hIu * (u0Lo * S + u1Lo * a1)) +
          m * m * (bHiP2 + rf0.hIu * (u1Lo * S + e2Lo * a1)) =
          (bHiP0 + m * bHiP1 + m * m * bHiP2) +
            (rf0.hIu * (u0Lo * a1) + m * (rf0.hIu * (u0Lo * S + u1Lo * a1)) +
              m * m * (rf0.hIu * (u1Lo * S + e2Lo * a1))) := by ring
      have hrhs : kc.fac200 + l_m * kc.uSc + budPosSc + (rf0.hConstLo + rf0.hIu * (u_m * (a1 + m * S))) =
          (kc.fac200 + budPosSc + l_m * kc.uSc + rf0.hConstLo) + rf0.hIu * (u_m * (a1 + m * S)) := by ring
      rw [← hkc_f200, ← hkc_uSc, hrhs, hcomb]
      exact Nat.add_le_add hbase hmul
  · have hbase : budNegSc + kc.shift120H + rf0.fNz11 * ((jl0 + (m + 1) * S) + 1) ≤
        bHiN0 + m * bHiN1 := by
      have hring : bHiN0 + m * bHiN1 =
          budNegSc + kc.shift120H + rf0.fNz11 * ((jl0 + (m + 1) * S) + 1) := by
        dsimp only [bHiN0, bHiN1, ju0]; ring
      exact Nat.le_of_eq hring.symm
    dsimp only [c, mkQuadHi, cHiP_m]
    cases hiu : rf0.iuNn with
    | true =>
      dsimp only
      have hqp := quad_prod_hi u0Hi u1Hi e2Hi (a1 + 1) S m u_m hm_lt hu_hi_b
      have hmul : rf0.hIu * (u_m * (a1 + m * S + 1)) ≤
          rf0.hIu * (u0Hi * (a1 + 1)) + m * (rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1))) +
            m * m * (rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + 63 * (e2Hi * S))) := by
        have h1 : u_m * (a1 + m * S + 1) = u_m * ((a1 + 1) + m * S) := by ring
        have hring : rf0.hIu * (u0Hi * (a1 + 1)) + m * (rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1))) +
            m * m * (rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + 63 * (e2Hi * S))) =
            rf0.hIu * (u0Hi * (a1 + 1) + m * (u0Hi * S + u1Hi * (a1 + 1)) +
              m * m * (u1Hi * S + e2Hi * (a1 + 1) + 63 * (e2Hi * S))) := by ring
        rw [h1, hring]; exact Nat.mul_le_mul_left rf0.hIu hqp
      have hlhs : kc.shift120H + rf0.fNz11 * (jl0 + (m + 1) * S + 1) + rf0.hIu * (u_m * (a1 + m * S + 1)) + budNegSc =
          (budNegSc + kc.shift120H + rf0.fNz11 * (jl0 + (m + 1) * S + 1)) + rf0.hIu * (u_m * (a1 + m * S + 1)) := by ring
      have hrhs : (bHiN0 + rf0.hIu * (u0Hi * (a1 + 1))) + m * (bHiN1 + rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1))) +
          m * m * (rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + 63 * (e2Hi * S))) =
          (bHiN0 + m * bHiN1) +
            (rf0.hIu * (u0Hi * (a1 + 1)) + m * (rf0.hIu * (u0Hi * S + u1Hi * (a1 + 1))) +
              m * m * (rf0.hIu * (u1Hi * S + e2Hi * (a1 + 1) + 63 * (e2Hi * S)))) := by ring
      rw [hlhs, hrhs]; exact Nat.add_le_add hbase hmul
    | false =>
      dsimp only
      have hlhs : kc.shift120H + rf0.fNz11 * (jl0 + (m + 1) * S + 1) + 0 + budNegSc =
          budNegSc + kc.shift120H + rf0.fNz11 * (jl0 + (m + 1) * S + 1) := by ring
      have hrhs : bHiN0 + m * bHiN1 + m * m * 0 = bHiN0 + m * bHiN1 := by ring
      rw [hlhs, hrhs]; exact hbase

theorem checkLeafQuadFast_sound {k i0 jl0 juEnd l0 uE budPosSc budNegSc : ℕ} (hk : k ≤ 4)
    (kc : KConsts) (wsL : List (ℕ × ℕ)) (st0 : WalkState) (rf0 : RegFast)
    (bPos bNeg : ℕ)
    (hkc_step : kc.stepBin = 2 ^ k * ws k)
    (hkc_q : kc.facQ = fac (4 * 2 ^ k))
    (hkc_qm1 : kc.facQm1 = fac (4 * 2 ^ k) - 1)
    (hkc_f200 : kc.fac200 = fac (4 * 2 ^ k) <<< 200)
    (hkc_sh120 : kc.shift120H = (840 * phiWheel) <<< 120)
    (hkc_bs : kc.boxScaleQ = boxScale (4 * 2 ^ k))
    (hkc_uSc : kc.uSc = uScale)
    (hkc_capB : kc.capBv = capB)
    (hkc_c201 : kc.c201v = 2 ^ 201)
    (hkc_h840 : kc.h840 = 840 * phiWheel)
    (hkc_f840d : kc.f840d = 840 * fac (4 * 2 ^ k) * dValK k)
    (hkc_f840_11 : kc.f840_11 = 840 * fac (4 * 2 ^ k) * 11)
    (hkc_ones : kc.ones64 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1))
    (hkc_ramp : kc.ramp64 = Ap2PowMomentLaw.packed 240 64 (fun m => m))
    (hkc_quad : kc.quad64 = Ap2PowMomentLaw.packed 240 64 (fun m => m * m))
    (hkc_bias : kc.biasShift64 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1) * (2 ^ 239 - 2 ^ 200))
    (hkc_gMask : kc.gMask64 = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 64 (fun _ => 1)) 239)
    (hkc_top : kc.topMask64 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1) * (((1 <<< 39) - 1) <<< 201))
    (hkc_m64 : kc.m64 = (1 <<< (240 * 64)) - 1)
    (hlen : wsL.length = 2 * 2 ^ k)
    (hjl0_eq : jl0 = 2 ^ k * (JStart k + ws k * (i0 + 0)))
    (hjuEnd_add : juEnd = jl0 + kc.stepBin * 64)
    (hb0_le : 226353 ≤ jl0 / 512) (hbE_lt : juEnd / 512 < 247755)
    (hl0_eq : l0 = edge jl0) (huE_eq : uE = edge juEnd)
    (hl0_4194 : 4194305 ≤ l0) (hl0_10 : 1000000000000 ≤ l0)
    (huE_138 : uE ≤ 13824000000000) (hdE_27200 : uE / capB ≤ 27200)
    (hjl0_4194 : 4194304 ≤ jl0)
    (hinv0 : WalkInv st0) (hsd0 : st0.dCur = l0 / capB)
    (hrf0 : rf0 = mkRegFast kc.h840 kc.f840d kc.f840_11 st0.reg) (hval0 : rf0.valid = true)
    (huE_lt_next : uE < nextThresh kc.capBv st0.rest)
    (hbudPos : budPosSc = Nat.mul bPos kc.boxScaleQ)
    (hbudNeg : budNegSc = Nat.mul bNeg kc.boxScaleQ)
    (hbPos_eq : bPos = (max 1000000000000 l0 <<< 22) / (3360 * (juEnd + 1)))
    (hbNeg_le : (243 * (Nat.sqrt uE + 1) + 99) / 100 +
      (2 * cbrtApprox uE * (juEnd + 1) + 4194303) >>> 22 ≤ bNeg)
    (hwords : ∀ u < 2 * 2 ^ k, ∀ m ≤ 64,
      ((lane 240 m (wsL.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).lo) ∧
      ((lane 240 m (wsL.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).hi))
    (hquad : checkLeafQuadFast kc jl0 l0 budPosSc budNegSc wsL rf0 = true) :
    WalkInv ⟨Nat.div uE kc.capBv, st0.reg, st0.rest⟩ ∧
    rf0 = mkRegFast kc.h840 kc.f840d kc.f840_11 (⟨Nat.div uE kc.capBv, st0.reg, st0.rest⟩ : WalkState).reg ∧
    (∀ u < 2 * 2 ^ k, ∀ n : ℕ,
      max 1000000000000 (edge (2 ^ k * (JStart k + ws k * i0))) ≤ n →
      n < edge (2 ^ k * (JStart k + ws k * (i0 + 64))) →
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ))) := by
  have hinv0_mk : WalkInv ⟨l0 / capB, st0.reg, st0.rest⟩ := by
    rcases st0 with ⟨d0, r0, rs0⟩
    dsimp only at hsd0 ⊢
    rw [← hsd0]
    exact hinv0
  have hlE : l0 ≤ uE := by
    rw [hl0_eq, huE_eq]
    exact edge_le_of_le_walk hb0_le hbE_lt (by rw [hjuEnd_add]; exact Nat.le_add_right _ _)
  have hduE_ge : l0 / capB ≤ uE / capB := Nat.div_le_div_right hlE
  have hinvE_adv := advanceReg_inv hinv0_mk hduE_ge hdE_27200
  have hnoE : stepRegList (uE / capB) st0.reg st0.rest = (st0.reg, st0.rest) :=
    stepReg_no_adv_eq (hkc_capB ▸ huE_lt_next)
  have hinvE : WalkInv ⟨Nat.div uE kc.capBv, st0.reg, st0.rest⟩ := by
    simpa only [advanceReg, hnoE, hkc_capB, nat_div_eq] using hinvE_adv
  refine ⟨hinvE, hrf0, fun u hu n hn_lo hn_hi => ?_⟩
  unfold checkLeafQuadFast at hquad
  set S := kc.stepBin
  set l0Lo := l0 - 1
  set e1Lo := (l0Lo * S) >>> 22
  set e2Lo := (l0Lo * (S * S)) >>> 45
  set e1Hi := (l0 * S + 4194303) >>> 22
  set e2Hi := (513 * l0 * (S * S) + 18014398509481983) >>> 54
  change checkQuadCoeffs kc wsL
    (mkQuadLo kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi)
    (mkQuadHi kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi) = true at hquad
  have hfac_pos : 0 < kc.facQ := by
    rw [hkc_q]
    unfold fac Ap2PowCenter.F Ap2PowLogShort.wheel
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.totient_pos.mpr (Nat.mul_pos (by decide) (Nat.two_pow_pos k)))
  have hcoeffs := checkQuadCoeffs_sound (k := k) kc wsL _ _ hkc_q hkc_qm1 hkc_c201
    hkc_ones hkc_ramp hkc_quad hkc_bias hkc_gMask hkc_top hkc_m64 hfac_pos hquad
  have hle0_n : edge (2 ^ k * (JStart k + ws k * (i0 + 0))) ≤ n :=
    (le_max_right _ _).trans (by simpa only [Nat.add_zero] using hn_lo)
  obtain ⟨m, hm_lt, hm_lo, hm_hi⟩ := exists_step_interval
    (f := fun t => edge (2 ^ k * (JStart k + ws k * t))) 64 i0 n hle0_n hn_hi
  have hjl_m_eq : 2 ^ k * (JStart k + ws k * (i0 + m)) = jl0 + m * S := by
    rw [hjl0_eq, hkc_step]; ring
  have hju_m_eq : 2 ^ k * (JStart k + ws k * (i0 + m + 1)) = jl0 + (m + 1) * S := by
    rw [hjl0_eq, hkc_step]; ring
  have hjuEnd_64 : juEnd = jl0 + 64 * S := by
    rw [hjuEnd_add, mul_comm 64 S]
  have hbE_64 : (jl0 + 64 * S) / tileSize < 247755 := by
    change (jl0 + 64 * S) / 512 < 247755; rwa [← hjuEnd_64]
  have hmS_64 : jl0 + m * S ≤ juEnd := by
    rw [hjuEnd_64]; exact Nat.add_le_add_left (Nat.mul_le_mul_right S (by omega)) jl0
  have hm1S_64 : jl0 + (m + 1) * S ≤ juEnd := by
    rw [hjuEnd_64]; exact Nat.add_le_add_left (Nat.mul_le_mul_right S (by omega)) jl0
  have hbL_lo : 226353 ≤ (2 ^ k * (JStart k + ws k * (i0 + m))) / 512 := by
    rw [hjl_m_eq]; exact hb0_le.trans (Nat.div_le_div_right (Nat.le_add_right _ _))
  have hbL_hi : (2 ^ k * (JStart k + ws k * (i0 + m))) / 512 < 247755 := by
    rw [hjl_m_eq]; exact lt_of_le_of_lt (Nat.div_le_div_right hmS_64) hbE_lt
  have hbU_lo : 226353 ≤ (2 ^ k * (JStart k + ws k * (i0 + m + 1))) / 512 := by
    rw [hju_m_eq]; exact hb0_le.trans (Nat.div_le_div_right (Nat.le_add_right _ _))
  have hbU_hi : (2 ^ k * (JStart k + ws k * (i0 + m + 1))) / 512 < 247755 := by
    rw [hju_m_eq]; exact lt_of_le_of_lt (Nat.div_le_div_right hm1S_64) hbE_lt
  set l_m := edge (2 ^ k * (JStart k + ws k * (i0 + m)))
  set u_m := edge (2 ^ k * (JStart k + ws k * (i0 + m + 1)))
  have hl0_lm : l0 ≤ l_m := by
    dsimp only [l_m]; rw [hl0_eq, hjl_m_eq]
    exact edge_le_of_le_walk hb0_le (by rwa [← hjl_m_eq]) (Nat.le_add_right _ _)
  have hlm_um : l_m ≤ u_m := by
    dsimp only [l_m, u_m]; rw [hjl_m_eq, hju_m_eq]
    have hle_mu : jl0 + m * S ≤ jl0 + (m + 1) * S :=
      Nat.add_le_add_left (Nat.mul_le_mul_right S (Nat.le_succ m)) jl0
    exact edge_le_of_le_walk (by rwa [← hjl_m_eq]) (by rwa [← hju_m_eq]) hle_mu
  have hum_uE : u_m ≤ uE := by
    dsimp only [u_m]; rw [huE_eq, hju_m_eq]
    exact edge_le_of_le_walk (by rwa [← hju_m_eq]) hbE_lt hm1S_64
  have hdu_ge : l_m / capB ≤ u_m / capB := Nat.div_le_div_right hlm_um
  have hdu_27 : u_m / capB ≤ 27200 := (Nat.div_le_div_right hum_uE).trans hdE_27200
  have hdl_27 : l_m / capB ≤ 27200 := hdu_ge.trans hdu_27
  set st_m := advanceReg (l_m / capB) st0
  have hdl_ge : st0.dCur ≤ l_m / capB := hsd0 ▸ Nat.div_le_div_right hl0_lm
  have hinv_m : WalkInv st_m := advanceReg_inv hinv0 hdl_ge hdl_27
  have hlm_lt_next : l_m < nextThresh capB st0.rest := hkc_capB ▸ lt_of_le_of_lt (hlm_um.trans hum_uE) huE_lt_next
  have hum_lt_next : u_m < nextThresh capB st0.rest := hkc_capB ▸ lt_of_le_of_lt hum_uE huE_lt_next
  have hno_l : stepRegList (l_m / capB) st0.reg st0.rest = (st0.reg, st0.rest) :=
    stepReg_no_adv_eq hlm_lt_next
  have hstm_eq : st_m = ⟨l_m / capB, st0.reg, st0.rest⟩ := by
    dsimp only [st_m, advanceReg]; rw [hno_l]
  set st'_m := advanceReg (u_m / capB) st_m
  have hinv'_m : WalkInv st'_m := advanceReg_inv hinv_m (by rw [hstm_eq]; exact hdu_ge) hdu_27
  have hno_u : stepRegList (u_m / capB) st0.reg st0.rest = (st0.reg, st0.rest) :=
    stepReg_no_adv_eq hum_lt_next
  have hst'm_eq : st'_m = ⟨u_m / capB, st0.reg, st0.rest⟩ := by
    dsimp only [st'_m, advanceReg]; rw [hstm_eq]; dsimp only; rw [hno_u]
  have hreg_l_eq : st_m.reg = st0.reg := by rw [hstm_eq]
  have hreg_u_eq : st'_m.reg = st0.reg := by rw [hst'm_eq]
  have hq_pos : 0 < 4 * 2 ^ k := Nat.mul_pos (by decide) (Nat.two_pow_pos k)
  have hS_256 : S ≤ 256 := by
    rw [hkc_step]
    have hws_16 : ws k ≤ 16 := by unfold ws; split_ifs <;> decide
    have h2k_16 : 2 ^ k ≤ 16 := Nat.pow_le_pow_right (by decide) hk
    exact (Nat.mul_le_mul h2k_16 hws_16).trans (by decide)
  have hl_quad := edge_quad_bounds (S := S) hS_256 (by omega : m ≤ 64) hb0_le hbE_64 (hl0_eq ▸ hl0_4194)
  have hu_quad := edge_quad_bounds (S := S) hS_256 (by omega : m + 1 ≤ 64) hb0_le hbE_64 (hl0_eq ▸ hl0_4194)
  rw [← hl0_eq, ← hjl_m_eq] at hl_quad
  rw [← hl0_eq, ← hju_m_eq] at hu_quad
  have hl_lo_b : l0Lo + m * e1Lo + m * m * e2Lo ≤ l_m := hl_quad.1
  have hl_hi_b : l_m ≤ l0 + m * e1Hi + m * m * e2Hi := hl_quad.2
  have hu_lo_b : (l0Lo + e1Lo + e2Lo) + m * (e1Lo + 2 * e2Lo) + m * m * e2Lo ≤ u_m := by
    have hring : (l0Lo + e1Lo + e2Lo) + m * (e1Lo + 2 * e2Lo) + m * m * e2Lo =
        l0Lo + (m + 1) * e1Lo + (m + 1) * (m + 1) * e2Lo := by ring
    rw [hring]; exact hu_quad.1
  have hu_hi_b : u_m ≤ (l0 + e1Hi + e2Hi) + m * (e1Hi + 2 * e2Hi) + m * m * e2Hi := by
    have hring : (l0 + e1Hi + e2Hi) + m * (e1Hi + 2 * e2Hi) + m * m * e2Hi =
        l0 + (m + 1) * e1Hi + (m + 1) * (m + 1) * e2Hi := by ring
    rw [hring]; exact hu_quad.2
  have hjl_m_4194 : 4194304 ≤ jl0 + m * S := hjl0_4194.trans (Nat.le_add_right _ _)
  have hju_m_4194 : 4194304 ≤ jl0 + (m + 1) * S := hjl0_4194.trans (Nat.le_add_right _ _)
  have ha_l_eq : (jl0 + m * S) - 4194304 = (jl0 - 4194304) + m * S := by omega
  have ha_u_eq : (jl0 + (m + 1) * S) - 4194304 = ((jl0 - 4194304) + S) + m * S :=
    sub_add_mul_succ jl0 S m hjl0_4194
  have hcLo_m := cLo_nat_free (k := k) (x := l_m) (j := jl0 + m * S) hjl_m_4194
    hkc_h840 hkc_f840d hkc_sh120 (hrf0 ▸ hval0)
  have hcHi_m := cHi_nat_free (k := k) (x := u_m) (j := jl0 + (m + 1) * S) hju_m_4194
    hkc_h840 hkc_f840d hkc_f840_11 hkc_sh120 (hrf0 ▸ hval0)
  rw [← hrf0] at hcLo_m hcHi_m
  dsimp only at hcLo_m hcHi_m
  set cLoP_m := match rf0.ilNn with | true => kc.shift120H + rf0.hIl * (l_m * ((jl0 - 4194304) + m * S)) | false => kc.shift120H
  set cLoN_m := rf0.hConstHi + rf0.fNz * ((jl0 + m * S) + 1) +
    (match rf0.ilNn with | true => 0 | false => rf0.hIl * (l_m * ((jl0 - 4194304) + m * S + 1)))
  set cHiP_m := kc.shift120H + rf0.fNz11 * ((jl0 + (m + 1) * S) + 1) +
    (match rf0.iuNn with | true => rf0.hIu * (u_m * ((jl0 - 4194304) + S + m * S + 1)) | false => 0)
  set cHiN_m := match rf0.iuNn with | true => rf0.hConstLo | false => rf0.hConstLo + rf0.hIu * (u_m * ((jl0 - 4194304) + S + m * S))
  have hcLo_m' : (cLoP_m : ℤ) - (cLoN_m : ℤ) =
      840 * (phiWheel : ℤ) * (centerUse capB l_m (2 ^ k * (JStart k + ws k * (i0 + m))) jbCapB st_m.reg).lo -
        840 * (fac (4 * 2 ^ k) : ℤ) * (st_m.reg.nz : ℤ) * (dValK k : ℤ) * (((2 ^ k * (JStart k + ws k * (i0 + m)) : ℕ) : ℤ) + 1) := by
    rw [hreg_l_eq, hjl_m_eq, ← hcLo_m]
    dsimp only [cLoP_m, cLoN_m]
    cases rf0.ilNn <;> simp only [ha_l_eq]
  have hcHi_m' : (cHiP_m : ℤ) - (cHiN_m : ℤ) =
      840 * (phiWheel : ℤ) * (centerUse capB u_m (2 ^ k * (JStart k + ws k * (i0 + m + 1))) jbCapB st'_m.reg).hi +
        840 * (fac (4 * 2 ^ k) : ℤ) * ((st'_m.reg.nz : ℤ) * (dValK k : ℤ) + 11) * (((2 ^ k * (JStart k + ws k * (i0 + m + 1)) : ℕ) : ℤ) + 1) := by
    rw [hreg_u_eq, hju_m_eq, ← hcHi_m]
    dsimp only [cHiP_m, cHiN_m]
    cases rf0.iuNn <;> simp only [ha_u_eq]
  have hbPos' : bPos = (max 1000000000000 l0 <<< 22) / (3360 * (juEnd + 1)) := hbPos_eq
  have hbNeg' : (243 * (Nat.sqrt uE + 1) + 99) / 100 +
      (2 * cbrtApprox uE * (juEnd + 1) + 4194303) >>> 22 ≤ bNeg := hbNeg_le
  have hju_le_end : 2 ^ k * (JStart k + ws k * (i0 + m + 1)) ≤ juEnd := by
    rw [hju_m_eq]; exact hm1S_64
  have hbud := bud_leaf_le hl0_lm hum_uE hju_le_end hbPos' hbNeg'
  have hshPos : budPosSc = (bPos : ℤ).toNat * boxScale (4 * 2 ^ k) := by
    rw [hbudPos, nat_mul_eq, hkc_bs]; rfl
  have hshNeg : budNegSc = (bNeg : ℤ).toNat * boxScale (4 * 2 ^ k) := by
    rw [hbudNeg, nat_mul_eq, hkc_bs]; rfl
  have hlEff_m : max 1000000000000 l_m = l_m := max_eq_right (hl0_10.trans hl0_lm)
  have hu_len : u < wsL.length := hlen.symm ▸ hu
  have hp_mem : wsL.getD u (0, 0) ∈ wsL := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len, Option.getD_some] using List.getElem_mem hu_len
  obtain ⟨lo_m, hi_m, hlo_poly, hhi_poly, hsw1, hsw2⟩ := hcoeffs (wsL.getD u (0, 0)) hp_mem m hm_lt
  have hmkLo := mkQuadLo_sound (k := k) kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi m l_m u_m
    hkc_f200 hkc_uSc hm_lt hl_lo_b hl_hi_b hu_hi_b
  have hmkHi := mkQuadHi_sound (k := k) kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi m l_m u_m
    hkc_f200 hkc_uSc hm_lt hl_lo_b hu_lo_b hu_hi_b
  have hlo_num_le : ((fac (4 * 2 ^ k) <<< 200) + u_m * uScale + cLoN_m + budNegSc : ℤ) - (cLoP_m + budPosSc : ℤ) ≤
      (lo_m : ℤ) * (fac (4 * 2 ^ k) : ℤ) := by
    have hpZ : ((fac (4 * 2 ^ k) <<< 200) + u_m * uScale + cLoN_m + budNegSc : ℤ) ≤
        ((mkQuadLo kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi).P0 +
          m * (mkQuadLo kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi).P1 +
          m * m * (mkQuadLo kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi).P2 : ℤ) := by
      exact_mod_cast hmkLo.1
    have hnZ : ((mkQuadLo kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi).N0 +
          m * (mkQuadLo kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi).N1 +
          m * m * (mkQuadLo kc jl0 l0 budPosSc budNegSc rf0 S l0Lo e1Lo e2Lo e1Hi e2Hi).N2 : ℤ) ≤
        (cLoP_m + budPosSc : ℤ) := by
      exact_mod_cast hmkLo.2
    exact (Int.sub_le_sub hpZ hnZ).trans hlo_poly
  have hhi_num_le : (hi_m : ℤ) * (fac (4 * 2 ^ k) : ℤ) ≤
      ((fac (4 * 2 ^ k) <<< 200) + l_m * uScale + budPosSc + cHiN_m : ℤ) - (cHiP_m + budNegSc : ℤ) := by
    have hpZ : ((mkQuadHi kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi).P0 +
          m * (mkQuadHi kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi).P1 +
          m * m * (mkQuadHi kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi).P2 : ℤ) ≤
        ((fac (4 * 2 ^ k) <<< 200) + l_m * uScale + budPosSc + cHiN_m : ℤ) := by
      exact_mod_cast hmkHi.1
    have hnZ : (cHiP_m + budNegSc : ℤ) ≤
        ((mkQuadHi kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi).N0 +
          m * (mkQuadHi kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi).N1 +
          m * m * (mkQuadHi kc jl0 budPosSc budNegSc rf0 S l0 l0Lo e1Lo e2Lo e1Hi e2Hi).N2 : ℤ) := by
      exact_mod_cast hmkHi.2
    exact hhi_poly.trans (Int.sub_le_sub hpZ hnZ)
  have hlo_lim := loN_sound_of_le (q := 4 * 2 ^ k) (u := u_m) hq_pos hcLo_m'.symm hshPos hshNeg
    (Int.natCast_nonneg bPos) (Int.natCast_nonneg bNeg) hbud hlo_num_le
  have hhi_lim := hiN_sound_of_le (q := 4 * 2 ^ k) (lEff := l_m) hq_pos hcHi_m'.symm hshPos hshNeg
    (Int.natCast_nonneg bPos) (Int.natCast_nonneg bNeg) hbud hhi_num_le
  have hw0 := (hwords u hu m (by omega)).1
  have hw1 := (hwords u hu (m + 1) (by omega)).2
  rw [← Nat.add_assoc i0 m 1] at hw1
  have hchk_lo : loLimit (4 * 2 ^ k) u_m
      (840 * (phiWheel : ℤ) * (centerUse capB l_m (2 ^ k * (JStart k + ws k * (i0 + m))) jbCapB st_m.reg).lo -
       840 * (fac (4 * 2 ^ k) : ℤ) * (st_m.reg.nz : ℤ) * (dValK k : ℤ) * (((2 ^ k * (JStart k + ws k * (i0 + m)) : ℕ) : ℤ) + 1))
      (budFloor (max 1000000000000 l_m) (2 ^ k * (JStart k + ws k * (i0 + m + 1)) + 1) u_m) ≤
      (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).lo := by
    rw [← hw0]; exact hlo_lim.trans hsw1
  have hchk_hi : (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m + 1))).hi ≤
      hiLimit (4 * 2 ^ k) (max 1000000000000 l_m)
        (840 * (phiWheel : ℤ) * (centerUse capB u_m (2 ^ k * (JStart k + ws k * (i0 + m + 1))) jbCapB st'_m.reg).hi +
         840 * (fac (4 * 2 ^ k) : ℤ) * ((st'_m.reg.nz : ℤ) * (dValK k : ℤ) + 11) * (((2 ^ k * (JStart k + ws k * (i0 + m + 1)) : ℕ) : ℤ) + 1))
        (budFloor (max 1000000000000 l_m) (2 ^ k * (JStart k + ws k * (i0 + m + 1)) + 1) u_m) := by
    rw [← hw1, hlEff_m]; rw [hlEff_m] at hhi_lim; exact hsw2.trans hhi_lim
  have hn_lo_m : max 1000000000000 l_m ≤ n := max_le ((le_max_left _ _).trans hn_lo) hm_lo
  have hn_hi_m : n ≤ u_m := Nat.le_of_lt hm_hi
  have hm_ws : 2 ^ k * (JStart k + ws k * (i0 + m + 1)) = 2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k) := by ring
  rw [hm_ws] at hchk_lo
  have hju1' : 226353 ≤ (2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k)) / 512 := hm_ws ▸ hbU_lo
  have hju2' : (2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k)) / 512 < 247755 := hm_ws ▸ hbU_hi
  have hchk_hi' : (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) ((JStart k + ws k * (i0 + m)) + ws k)).hi ≤
      hiLimit (4 * 2 ^ k) (max 1000000000000 l_m)
        (840 * (phiWheel : ℤ) * (centerUse capB u_m (2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k)) jbCapB st'_m.reg).hi +
         840 * (fac (4 * 2 ^ k) : ℤ) * ((st'_m.reg.nz : ℤ) * (dValK k : ℤ) + 11) * (((2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k) : ℕ) : ℤ) + 1))
        (budFloor (max 1000000000000 l_m) (2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k) + 1) u_m) := by
    have hidx : JStart k + ws k * (i0 + m + 1) = (JStart k + ws k * (i0 + m)) + ws k := by ring
    rwa [← hidx]
  exact grid_step_sound (j := JStart k + ws k * (i0 + m)) (l := l_m) (uVal := u_m)
    hk hu hinv_m hbL_lo hbL_hi hju1' hju2'
    rfl (by dsimp only [u_m]; rw [hm_ws])
    (hl0_4194.trans hl0_lm) (hl0_4194.trans (hl0_lm.trans hlm_um)) hlm_um (hum_uE.trans huE_138)
    (by rw [hstm_eq]) hdu_27 (by rw [hstm_eq]; exact hdu_ge) rfl rfl rfl ⟨hchk_lo, hchk_hi'⟩ n hn_lo_m hn_hi_m



private theorem checkLeafFastBody_sound {k : ℕ} (hk : k ≤ 4) (i0 len jl0 juEnd b0 l0 uE : ℕ)
    (hlen_pos : 0 < len) (hlen64 : len ≤ 64)
    (wsL : List (ℕ × ℕ)) (st0 : WalkState) (rf0 : RegFast) (stEnd : WalkState) (rfEnd : RegFast)
    (hlen : wsL.length = 2 * 2 ^ k)
    (hjl0_eq : jl0 = 2 ^ k * (JStart k + ws k * (i0 + 0)))
    (hjuEnd_add : juEnd = jl0 + (mkKConsts k).stepBin * len)
    (hb0_eq : b0 = jl0 / 512)
    (hb0_le : 226353 ≤ jl0 / 512) (hbE_lt : juEnd / 512 < 247755)
    (hl0_eq : l0 = edge jl0) (huE_eq : uE = edge juEnd)
    (hl0_4194 : 4194305 ≤ l0) (huE_138 : uE ≤ 13824000000000) (hdE_27200 : uE / capB ≤ 27200)
    (hinv0 : WalkInv st0) (hsd0 : st0.dCur = l0 / capB)
    (hrf0 : rf0 = mkRegFast (mkKConsts k).h840 (mkKConsts k).f840d (mkKConsts k).f840_11 st0.reg)
    (hwords : ∀ u < 2 * 2 ^ k, ∀ m ≤ len,
      ((lane 240 m (wsL.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).lo) ∧
      ((lane 240 m (wsL.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).hi))
    (hchk : checkLeafFastBody lowerTree32.1 (mkKConsts k) len jl0 juEnd b0 l0 uE wsL st0 rf0 = some (stEnd, rfEnd)) :
    WalkInv stEnd ∧ rfEnd = mkRegFast (mkKConsts k).h840 (mkKConsts k).f840d (mkKConsts k).f840_11 stEnd.reg ∧
    (∀ u < 2 * 2 ^ k, ∀ n : ℕ,
      max 1000000000000 (edge (2 ^ k * (JStart k + ws k * i0))) ≤ n →
      n < edge (2 ^ k * (JStart k + ws k * (i0 + len))) →
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ))) := by
  set kc := mkKConsts k
  unfold checkLeafFastBody at hchk
  dsimp only at hchk
  cases hval0 : rf0.valid <;> rw [hval0] at hchk <;> simp only at hchk
  · contradiction
  set suEnd := Nat.add (Nat.sqrt uE) 1
  set cuEnd := match Nat.ble uE 1728000000000 with | true => 12000 | false => match Nat.ble uE 4096000000000 with | true => 16000 | false => match Nat.ble uE 8000000000000 with | true => 20000 | false => 24000
  have hcuEnd_eq : cuEnd = cbrtApprox uE := cbrtApprox_ble uE
  set lEff0 := match Nat.ble 1000000000000 l0 with | true => l0 | false => 1000000000000
  have hlEff0_eq : lEff0 = max 1000000000000 l0 := by
    dsimp only [lEff0]
    cases hb : Nat.ble 1000000000000 l0 with
    | true => dsimp only; have := Nat.ble_eq.mp hb; omega
    | false => dsimp only; have := ble_eq_false_lt hb; omega
  set bPos := Nat.div (Nat.shiftLeft lEff0 22) (Nat.mul 3360 (Nat.add juEnd 1))
  set bNeg := Nat.add (Nat.div (Nat.add (Nat.mul 243 suEnd) 99) 100)
    (Nat.shiftRight (Nat.add (Nat.mul (Nat.mul 2 cuEnd) (Nat.add juEnd 1)) 4194303) 22)
  set budPosSc := Nat.mul bPos kc.boxScaleQ
  set budNegSc := Nat.mul bNeg kc.boxScaleQ
  set nextU0 := nextThresh kc.capBv st0.rest
  have hinv0_mk : WalkInv ⟨l0 / capB, st0.reg, st0.rest⟩ := by
    rcases st0 with ⟨d0, r0, rs0⟩
    dsimp only at hsd0 ⊢
    rw [← hsd0]
    exact hinv0
  cases hfast :
      (match Nat.beq len 64 with
       | false => false
       | true =>
         match Nat.ble 1000000000000 l0 with
         | false => false
         | true =>
           match Nat.ble nextU0 uE with
           | true => false
           | false =>
             match Nat.ble 4194304 jl0 with
             | false => false
             | true => checkLeafQuadFast kc jl0 l0 budPosSc budNegSc wsL rf0) with
  | true =>
    rw [hfast] at hchk
    dsimp only at hchk
    simp only [Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    cases hlen_eq : Nat.beq len 64 with
    | false => rw [hlen_eq] at hfast; dsimp only at hfast; cases hfast
    | true =>
    rw [hlen_eq] at hfast; dsimp only at hfast
    have h64 : len = 64 := Nat.eq_of_beq_eq_true hlen_eq
    subst h64
    cases hl010_eq : Nat.ble 1000000000000 l0 with
    | false => rw [hl010_eq] at hfast; dsimp only at hfast; cases hfast
    | true =>
    rw [hl010_eq] at hfast; dsimp only at hfast
    have hl0_10 : 1000000000000 ≤ l0 := Nat.ble_eq.mp hl010_eq
    cases hnu_eq : Nat.ble nextU0 uE with
    | true => rw [hnu_eq] at hfast; dsimp only at hfast; cases hfast
    | false =>
    rw [hnu_eq] at hfast; dsimp only at hfast
    have huE_lt_next : uE < nextU0 := ble_eq_false_lt hnu_eq
    cases hjl4_eq : Nat.ble 4194304 jl0 with
    | false => rw [hjl4_eq] at hfast; dsimp only at hfast; cases hfast
    | true =>
    rw [hjl4_eq] at hfast; dsimp only at hfast
    have hjl0_4194 : 4194304 ≤ jl0 := Nat.ble_eq.mp hjl4_eq
    have hkc_step : kc.stepBin = 2 ^ k * ws k := by dsimp only [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_q : kc.facQ = fac (4 * 2 ^ k) := by dsimp only [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_qm1 : kc.facQm1 = fac (4 * 2 ^ k) - 1 := by dsimp only [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_f200 : kc.fac200 = fac (4 * 2 ^ k) <<< 200 := by dsimp only [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_sh120 : kc.shift120H = (840 * phiWheel) <<< 120 := by dsimp only [kc, mkKConsts]
    have hkc_bs : kc.boxScaleQ = boxScale (4 * 2 ^ k) := by dsimp only [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_uSc : kc.uSc = uScale := rfl
    have hkc_capB : kc.capBv = capB := rfl
    have hkc_c201 : kc.c201v = 2 ^ 201 := by dsimp only [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_h840 : kc.h840 = 840 * phiWheel := rfl
    have hkc_f840d : kc.f840d = 840 * fac (4 * 2 ^ k) * dValK k := by dsimp only [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_f840_11 : kc.f840_11 = 840 * fac (4 * 2 ^ k) * 11 := by dsimp only [kc, mkKConsts]; rw [Nat.one_shiftLeft]
    have hkc_ones : kc.ones64 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1) := by
      dsimp only [kc, mkKConsts]; rw [c64Ones.2]; exact onesFuel_eq 240 8 64 (by decide)
    have hkc_ramp : kc.ramp64 = Ap2PowMomentLaw.packed 240 64 (fun m => m) := by
      dsimp only [kc, mkKConsts]; rw [c64Ramp.2]; exact rampFuel_eq 240 le_rfl 64
    have hkc_quad : kc.quad64 = Ap2PowMomentLaw.packed 240 64 (fun m => m * m) := by
      dsimp only [kc, mkKConsts]; rw [c64Quad.2]; exact quadFuel_eq 240 le_rfl 64
    have hkc_bias : kc.biasShift64 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1) * (2 ^ 239 - 2 ^ 200) := by
      dsimp only [kc, mkKConsts]; rw [c64Ones.2, onesFuel_eq 240 8 64 (by decide), Nat.one_shiftLeft, Nat.one_shiftLeft]
    have hkc_gMask : kc.gMask64 = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 64 (fun _ => 1)) 239 := by
      dsimp only [kc, mkKConsts]; rw [c64Ones.2, onesFuel_eq 240 8 64 (by decide)]; rfl
    have hkc_top : kc.topMask64 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1) * (((1 <<< 39) - 1) <<< 201) := by
      dsimp only [kc, mkKConsts]; rw [c64Ones.2, onesFuel_eq 240 8 64 (by decide)]; rfl
    have hkc_m64 : kc.m64 = (1 <<< (240 * 64)) - 1 := by dsimp only [kc, mkKConsts]
    have hbPos_eq : bPos = (max 1000000000000 l0 <<< 22) / (3360 * (juEnd + 1)) := by
      dsimp only [bPos]; simp only [nat_div_eq, nat_shl_eq, nat_mul_eq, nat_add_eq]; rw [hlEff0_eq]
    have hbNeg_le : (243 * (Nat.sqrt uE + 1) + 99) / 100 +
        (2 * cbrtApprox uE * (juEnd + 1) + 4194303) >>> 22 ≤ bNeg := by
      dsimp only [bNeg, suEnd]; simp only [nat_add_eq, nat_div_eq, nat_mul_eq, nat_shr_eq]; rw [hcuEnd_eq]
    exact checkLeafQuadFast_sound hk kc wsL st0 rf0 bPos bNeg
      hkc_step hkc_q hkc_qm1 hkc_f200 hkc_sh120 hkc_bs hkc_uSc hkc_capB hkc_c201
      hkc_h840 hkc_f840d hkc_f840_11 hkc_ones hkc_ramp hkc_quad hkc_bias hkc_gMask hkc_top hkc_m64
      hlen hjl0_eq hjuEnd_add hb0_le hbE_lt hl0_eq huE_eq hl0_4194 hl0_10 huE_138 hdE_27200 hjl0_4194
      hinv0 hsd0 hrf0 hval0 huE_lt_next rfl rfl hbPos_eq hbNeg_le hwords hfast
  | false =>
    rw [hfast] at hchk
    dsimp only at hchk
    set a0 := Nat.sub jl0 4194304
    set cLoP0 := match rf0.ilNn with | true => Nat.add kc.shift120H (Nat.mul rf0.hIl (Nat.mul l0 a0)) | false => kc.shift120H
    set cLoN0 := Nat.add (Nat.add rf0.hConstHi (Nat.mul rf0.fNz (Nat.add jl0 1)))
      (match rf0.ilNn with | true => 0 | false => Nat.mul rf0.hIl (Nat.mul l0 (Nat.add a0 1)))
    cases hloop : leafLoop lowerTree32.1 kc.stepBin kc.facQ kc.facQm1 kc.h840 kc.f840d kc.f840_11 kc.shift120H kc.uSc kc.capBv kc.c224m1v kc.c201v
        (Nat.add kc.fac200 budNegSc) (Nat.add kc.fac200 budPosSc) budPosSc budNegSc
        len jl0 l0 b0 (seedAt b0).1 st0.reg st0.rest rf0 nextU0 cLoP0 cLoN0 0 0 0 with
    | none => rw [hloop] at hchk; contradiction
    | some tup =>
      rcases tup with ⟨loW, hiW, dE_loop, stL, rfL⟩
      rw [hloop] at hchk
      dsimp only at hchk
      have hloop_sound := leafLoop_sound hk len 0 jl0 l0 b0 (seedAt b0).1 st0.reg st0.rest rf0
        nextU0 cLoP0 cLoN0 0 0 0 l0 bPos bNeg loW hiW dE_loop stL rfL
        hjl0_eq hb0_le (hjuEnd_add ▸ hbE_lt) hl0_eq hl0_4194 (hjuEnd_add ▸ huE_eq ▸ huE_138)
        (hjuEnd_add ▸ huE_eq ▸ hdE_27200) le_rfl
        (by dsimp only [bPos]; simp only [nat_div_eq, nat_shl_eq, nat_mul_eq, nat_add_eq]; rw [hlEff0_eq, hjuEnd_add])
        (by dsimp only [bNeg, suEnd]; simp only [nat_add_eq, nat_div_eq, nat_mul_eq, nat_shr_eq]; rw [hcuEnd_eq, huE_eq, hjuEnd_add])
        hinv0_mk hb0_eq rfl hrf0 hval0 rfl rfl rfl rfl (by decide) (by decide) hloop
      rcases hloop_sound with ⟨hstL_inv, hrfL_eq, _, hloW_lt, hhiW_lt, _, hsteps⟩
      set tupMask := match Nat.beq len 64 with
        | true => (kc.biasShift64, kc.gMask64, kc.topMask64, kc.m64)
        | false =>
          let oN := onesFuel 240 8 len
          (Nat.mul oN kc.c239m200v, Nat.shiftLeft oN 239, Nat.mul oN kc.top39Unit, Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 len)) 1)
      cases hwords_chk : checkWordsAll tupMask.1 tupMask.2.1 tupMask.2.2.1 tupMask.2.2.2 loW hiW wsL with
      | false => rw [hwords_chk] at hchk; contradiction
      | true =>
        rw [hwords_chk] at hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at hchk
        rcases hchk with ⟨rfl, rfl⟩
        have hmask_eq :
            tupMask.1 = Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (2 ^ 239 - 2 ^ 200) ∧
            tupMask.2.1 = Nat.shiftLeft (Ap2PowMomentLaw.packed 240 len (fun _ => 1)) 239 ∧
            tupMask.2.2.1 = Ap2PowMomentLaw.packed 240 len (fun _ => 1) * (((1 <<< 39) - 1) <<< 201) ∧
            tupMask.2.2.2 = (1 <<< (240 * len)) - 1 := by
          dsimp only [tupMask]
          cases hlen_eq : Nat.beq len 64 with
          | true =>
            have h64 : len = 64 := Nat.eq_of_beq_eq_true hlen_eq
            subst h64
            have ho : c64Ones.1 = Ap2PowMomentLaw.packed 240 64 (fun _ => 1) :=
              c64Ones.2.trans (onesFuel_eq 240 8 64 (by decide))
            dsimp [kc, mkKConsts]
            rw [ho]
            exact ⟨rfl, rfl, rfl, rfl⟩
          | false =>
            have ho : onesFuel 240 8 len = Ap2PowMomentLaw.packed 240 len (fun _ => 1) := onesFuel_eq 240 8 len (by omega)
            dsimp [kc, mkKConsts]
            rw [ho]
            exact ⟨rfl, rfl, rfl, rfl⟩
        have hloW_239 : ∀ m < len, lane 240 m loW < 2 ^ 239 := fun m hm =>
          lt_trans (by simpa only [Nat.zero_add] using (hsteps m hm).1)
            (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239))
        have hhiW_239 : ∀ m < len, lane 240 m hiW < 2 ^ 239 := fun m hm =>
          lt_trans (by simpa only [Nat.zero_add] using (hsteps m hm).2.1)
            (Nat.pow_lt_pow_right (by omega : 1 < 2) (by decide : 201 < 239))
        have hcw := checkWordsAll_sound hlen_pos hmask_eq.1 hmask_eq.2.1 hmask_eq.2.2.1 hmask_eq.2.2.2
          (by simpa only [Nat.zero_add, pow_mul] using hloW_lt)
          (by simpa only [Nat.zero_add, pow_mul] using hhiW_lt)
          hloW_239 hhiW_239 wsL hwords_chk
        refine ⟨hstL_inv, hrfL_eq, fun u hu n hn_lo hn_hi => ?_⟩
        have hle0_n : edge (2 ^ k * (JStart k + ws k * (i0 + 0))) ≤ n :=
          (le_max_right _ _).trans (by simpa only [Nat.add_zero] using hn_lo)
        obtain ⟨m, hm_lt, hm_lo, hm_hi⟩ := exists_step_interval
          (f := fun t => edge (2 ^ k * (JStart k + ws k * t))) len i0 n hle0_n hn_hi
        obtain ⟨_, _, hj1, hj2, hju1, hju2, hl_big, hu_big, hlu, hu_cap, hdu27, hlo_lim, hhi_lim⟩ := hsteps m hm_lt
        simp only [Nat.zero_add, Nat.add_zero] at hj1 hj2 hju1 hju2 hl_big hu_big hlu hu_cap hdu27 hlo_lim hhi_lim
        have hu_len : u < wsL.length := hlen.symm ▸ hu
        have hp_mem : wsL.getD u (0, 0) ∈ wsL := by
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len, Option.getD_some] using List.getElem_mem hu_len
        have hsw := hcw (wsL.getD u (0, 0)) hp_mem m hm_lt
        have hw0 := (hwords u hu m (by omega)).1
        have hw1 := (hwords u hu (m + 1) (by omega)).2
        rw [← Nat.add_assoc i0 m 1] at hw1
        set l_m := edge (2 ^ k * (JStart k + ws k * (i0 + m)))
        set u_m := edge (2 ^ k * (JStart k + ws k * (i0 + m + 1)))
        have hdu_ge : l_m / capB ≤ u_m / capB := Nat.div_le_div_right hlu
        have hdl_27 : l_m / capB ≤ 27200 := hdu_ge.trans hdu27
        set st_m := advanceReg (l_m / capB) initWalkState
        have hinv_m : WalkInv st_m := advanceReg_inv initWalkState_inv (Nat.zero_le _) hdl_27
        set st'_m := advanceReg (u_m / capB) st_m
        have hinv'_m : WalkInv st'_m := advanceReg_inv hinv_m hdu_ge hdu27
        have hreg_l_eq : st_m.reg = record (l_m / capB) := hinv_m.2.1
        have hreg_u_eq : st'_m.reg = record (u_m / capB) := hinv'_m.2.1
        have hchk_lo : loLimit (4 * 2 ^ k) u_m
            (840 * (phiWheel : ℤ) * (centerUse capB l_m (2 ^ k * (JStart k + ws k * (i0 + m))) jbCapB st_m.reg).lo -
             840 * (fac (4 * 2 ^ k) : ℤ) * (st_m.reg.nz : ℤ) * (dValK k : ℤ) * (((2 ^ k * (JStart k + ws k * (i0 + m)) : ℕ) : ℤ) + 1))
            (budFloor (max 1000000000000 l_m) (2 ^ k * (JStart k + ws k * (i0 + m + 1)) + 1) u_m) ≤
            (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).lo := by
          rw [hreg_l_eq, ← hw0]; exact hlo_lim.trans hsw.1
        have hchk_hi : (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m + 1))).hi ≤
            hiLimit (4 * 2 ^ k) (max 1000000000000 l_m)
              (840 * (phiWheel : ℤ) * (centerUse capB u_m (2 ^ k * (JStart k + ws k * (i0 + m + 1))) jbCapB st'_m.reg).hi +
               840 * (fac (4 * 2 ^ k) : ℤ) * ((st'_m.reg.nz : ℤ) * (dValK k : ℤ) + 11) * (((2 ^ k * (JStart k + ws k * (i0 + m + 1)) : ℕ) : ℤ) + 1))
              (budFloor (max 1000000000000 l_m) (2 ^ k * (JStart k + ws k * (i0 + m + 1)) + 1) u_m) := by
          rw [hreg_u_eq, ← hw1]; exact hsw.2.trans hhi_lim
        have hn_lo_m : max 1000000000000 l_m ≤ n := max_le ((le_max_left _ _).trans hn_lo) hm_lo
        have hn_hi_m : n ≤ u_m := Nat.le_of_lt hm_hi
        have hm_ws : 2 ^ k * (JStart k + ws k * (i0 + m + 1)) = 2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k) := by ring
        rw [hm_ws] at hchk_lo
        have hju1' : 226353 ≤ (2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k)) / 512 := hm_ws ▸ hju1
        have hju2' : (2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k)) / 512 < 247755 := hm_ws ▸ hju2
        have hchk_hi' : (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) ((JStart k + ws k * (i0 + m)) + ws k)).hi ≤
            hiLimit (4 * 2 ^ k) (max 1000000000000 l_m)
              (840 * (phiWheel : ℤ) * (centerUse capB u_m (2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k)) jbCapB st'_m.reg).hi +
               840 * (fac (4 * 2 ^ k) : ℤ) * ((st'_m.reg.nz : ℤ) * (dValK k : ℤ) + 11) * (((2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k) : ℕ) : ℤ) + 1))
              (budFloor (max 1000000000000 l_m) (2 ^ k * ((JStart k + ws k * (i0 + m)) + ws k) + 1) u_m) := by
          simpa only [show i0 + m + 1 = i0 + m + 1 from rfl, show JStart k + ws k * (i0 + m + 1) = (JStart k + ws k * (i0 + m)) + ws k by ring] using hchk_hi
        exact grid_step_sound (j := JStart k + ws k * (i0 + m)) (l := l_m) (uVal := u_m)
          hk hu hinv_m hj1 hj2 hju1' hju2'
          rfl (by dsimp only [u_m]; rw [hm_ws]) hl_big hu_big hlu hu_cap rfl hdu27 hdu_ge rfl rfl rfl ⟨hchk_lo, hchk_hi'⟩ n hn_lo_m hn_hi_m

private theorem checkLeafFast_sound {k : ℕ} (hk : k ≤ 4) (i0 len : ℕ) (hlen_pos : 0 < len) (hlen64 : len ≤ 64)
    (wsL : List (ℕ × ℕ)) (st : WalkState) (rf : RegFast) (stEnd : WalkState) (rfEnd : RegFast)
    (hlen : wsL.length = 2 * 2 ^ k) (hinv : WalkInv st)
    (hrf : rf = mkRegFast (mkKConsts k).h840 (mkKConsts k).f840d (mkKConsts k).f840_11 st.reg)
    (hwords : ∀ u < 2 * 2 ^ k, ∀ m ≤ len,
      ((lane 240 m (wsL.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).lo) ∧
      ((lane 240 m (wsL.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).hi))
    (hchk : checkLeafFast lowerTree32.1 (mkKConsts k) (2 ^ k * JStart k) i0 len wsL st rf = some (stEnd, rfEnd)) :
    WalkInv stEnd ∧ rfEnd = mkRegFast (mkKConsts k).h840 (mkKConsts k).f840d (mkKConsts k).f840_11 stEnd.reg ∧
    (∀ u < 2 * 2 ^ k, ∀ n : ℕ,
      max 1000000000000 (edge (2 ^ k * (JStart k + ws k * i0))) ≤ n →
      n < edge (2 ^ k * (JStart k + ws k * (i0 + len))) →
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ))) := by
  unfold checkLeafFast at hchk
  dsimp only at hchk
  set kc := mkKConsts k
  have hm16 := stepBin_mod16 k hk
  have hstepBin_eq : kc.stepBin = 2 ^ k * ws k := by dsimp [kc, mkKConsts]; rw [Nat.one_shiftLeft]
  set jl0 := Nat.add (2 ^ k * JStart k) (Nat.mul kc.stepBin i0)
  set juEnd := Nat.add jl0 (Nat.mul kc.stepBin len)
  have hjl0_eq : jl0 = 2 ^ k * (JStart k + ws k * (i0 + 0)) := by
    dsimp only [jl0]; rw [nat_add_eq, nat_mul_eq, hstepBin_eq]; ring
  have hjuEnd_eq : juEnd = 2 ^ k * (JStart k + ws k * (i0 + len)) := by
    dsimp only [juEnd, jl0]; rw [nat_add_eq, nat_mul_eq, nat_add_eq, nat_mul_eq, hstepBin_eq]; ring
  have hjuEnd_add : juEnd = jl0 + kc.stepBin * len := by
    dsimp only [juEnd]; simp only [nat_add_eq, nat_mul_eq]
  have hjl0_mod16 : jl0 % 16 = 0 := by
    rw [hjl0_eq, mul_add, ← Nat.mul_assoc, Nat.add_mod, hm16.1, Nat.mul_mod, hm16.2]; simp
  have hjuEnd_mod16 : juEnd % 16 = 0 := by
    rw [hjuEnd_eq, mul_add, ← Nat.mul_assoc, Nat.add_mod, hm16.1, Nat.mul_mod, hm16.2]; simp
  set b0 := Nat.shiftRight jl0 9
  set bE := Nat.shiftRight juEnd 9
  have hb0_eq : b0 = jl0 / 512 := Nat.shiftRight_eq_div_pow jl0 9
  have hbE_eq : bE = juEnd / 512 := Nat.shiftRight_eq_div_pow juEnd 9
  set l0 := Nat.shiftRight (Nat.add (Nat.mul (seedAt b0).1 (lowerAt16 lowerTree32.1 jl0)) kc.c224m1v) 224
  set uE := Nat.shiftRight (Nat.add (Nat.mul (seedAt bE).1 (lowerAt16 lowerTree32.1 juEnd)) kc.c224m1v) 224
  have hl0_eq : l0 = edge jl0 := by
    dsimp only [l0, b0, kc, mkKConsts]; exact fastEdge_eq hjl0_mod16
  have huE_eq : uE = edge juEnd := by
    dsimp only [uE, bE, kc, mkKConsts]; exact fastEdge_eq hjuEnd_mod16
  split_ifs at hchk with hcond
  simp only [Bool.and_eq_true] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨hb0, hbE⟩, hl0_big⟩, huE_cap⟩, hdE⟩, hst_d⟩
  have hb0_le : 226353 ≤ jl0 / 512 := hb0_eq ▸ Nat.ble_eq.mp hb0
  have hbE_lt : juEnd / 512 < 247755 := by have := Nat.ble_eq.mp hbE; rw [hbE_eq] at this; omega
  have hl0_4194 : 4194305 ≤ l0 := Nat.ble_eq.mp hl0_big
  have huE_138 : uE ≤ 13824000000000 := Nat.ble_eq.mp huE_cap
  have hdE_27200 : uE / capB ≤ 27200 := Nat.ble_eq.mp hdE
  have hst_d0 : st.dCur ≤ l0 / capB := Nat.ble_eq.mp hst_d
  have hlu_0E : l0 ≤ uE := by
    rw [hl0_eq, huE_eq]
    exact edge_le_of_le_walk hb0_le hbE_lt (by dsimp only [juEnd]; rw [nat_add_eq]; exact Nat.le_add_right jl0 _)
  have hd0_dE : l0 / capB ≤ uE / capB := Nat.div_le_div_right hlu_0E
  have hd0_27200 : l0 / capB ≤ 27200 := hd0_dE.trans hdE_27200
  cases hna : (match st.rest with | [] => false | (d', _, _) :: _ => Nat.ble d' (Nat.div l0 kc.capBv)) with
  | false =>
    rw [hna] at hchk
    dsimp only at hchk
    have hlt : l0 < nextThresh capB st.rest := by
      cases hrest : st.rest with
      | nil => dsimp [nextThresh]; omega
      | cons hd tl =>
        rcases hd with ⟨d', m', j'⟩
        rw [hrest] at hna
        have hlt' : l0 / capB < d' := ble_eq_false_lt hna
        dsimp [nextThresh]
        have := Nat.lt_mul_div_succ l0 (by decide : 0 < capB)
        nlinarith [show l0 / capB + 1 ≤ d' by omega]
    have hno := stepReg_no_adv_eq (reg := st.reg) hlt
    have ha := advanceReg_inv hinv hst_d0 hd0_27200
    have hst_eq : advanceReg (l0 / capB) st = ⟨l0 / capB, st.reg, st.rest⟩ := by
      unfold advanceReg; rw [hno]
    have hinv0_st : WalkInv ⟨l0 / capB, st.reg, st.rest⟩ := hst_eq ▸ ha
    exact checkLeafFastBody_sound hk i0 len jl0 juEnd b0 l0 uE hlen_pos hlen64 wsL
      ⟨Nat.div l0 kc.capBv, st.reg, st.rest⟩ rf stEnd rfEnd hlen hjl0_eq hjuEnd_add hb0_eq
      hb0_le (hjuEnd_add ▸ hbE_lt) hl0_eq huE_eq hl0_4194 huE_138 hdE_27200 hinv0_st rfl hrf hwords hchk
  | true =>
    rw [hna] at hchk
    dsimp only at hchk
    have hinv0_st : WalkInv (advanceReg (Nat.div l0 kc.capBv) st) := advanceReg_inv hinv hst_d0 hd0_27200
    exact checkLeafFastBody_sound hk i0 len jl0 juEnd b0 l0 uE hlen_pos hlen64 wsL
      (advanceReg (Nat.div l0 kc.capBv) st)
      (mkRegFast kc.h840 kc.f840d kc.f840_11 (advanceReg (Nat.div l0 kc.capBv) st).reg)
      stEnd rfEnd hlen hjl0_eq hjuEnd_add hb0_eq hb0_le (hjuEnd_add ▸ hbE_lt) hl0_eq huE_eq
      hl0_4194 huE_138 hdE_27200 hinv0_st rfl rfl hwords hchk

private theorem checkRangeFast_succ (lt : Tree32) (kc : KConsts) (j0Start fuel i0 len' : ℕ)
    (wsL : List (ℕ × ℕ)) (st : WalkState) (rf : RegFast) :
    checkRangeFast lt kc j0Start (fuel + 1) i0 (len' + 1) wsL st rf =
      match Nat.ble (len' + 1) 64 with
      | true => checkLeafFast lt kc j0Start i0 (len' + 1) wsL st rf
      | false =>
        let m1 := Nat.shiftRight (len' + 1) 1
        let m2 := Nat.sub (len' + 1) m1
        let mask1 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 (Nat.add m1 1))) 1
        let sh := Nat.mul 240 m1
        match checkRangeFast lt kc j0Start fuel i0 m1 (splitLeft mask1 wsL) st rf with
        | none => none
        | some (st1, rf1) => checkRangeFast lt kc j0Start fuel (Nat.add i0 m1) m2 (splitRight sh wsL) st1 rf1 := rfl

theorem checkRangeFast_sound {k : ℕ} (hk : k ≤ 4) :
    ∀ (fuel len i0 : ℕ) (wsL : List (ℕ × ℕ)) (st : WalkState) (rf : RegFast) (stEnd : WalkState) (rfEnd : RegFast),
      wsL.length = 2 * 2 ^ k →
      WalkInv st →
      rf = mkRegFast (mkKConsts k).h840 (mkKConsts k).f840d (mkKConsts k).f840_11 st.reg →
      (∀ u < 2 * 2 ^ k, ∀ m ≤ len,
        ((lane 240 m (wsL.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
          (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).lo) ∧
        ((lane 240 m (wsL.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
          (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).hi)) →
      checkRangeFast lowerTree32.1 (mkKConsts k) (2 ^ k * JStart k) fuel i0 len wsL st rf = some (stEnd, rfEnd) →
      WalkInv stEnd ∧ rfEnd = mkRegFast (mkKConsts k).h840 (mkKConsts k).f840d (mkKConsts k).f840_11 stEnd.reg ∧
      (∀ u < 2 * 2 ^ k, ∀ n : ℕ,
        max 1000000000000 (edge (2 ^ k * (JStart k + ws k * i0))) ≤ n →
        n < edge (2 ^ k * (JStart k + ws k * (i0 + len))) →
        |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
          (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
            ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
             1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
             1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
             2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
             2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro len i0 wsL st rf stEnd rfEnd hlen hinv hrf hwords hchk
    cases len with
    | zero =>
      simp only [checkRangeFast, Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      exact ⟨hinv, hrf, fun _ _ n hn_lo hn_hi => by rw [Nat.add_zero] at hn_hi; omega⟩
    | succ len' =>
      simp only [checkRangeFast] at hchk
      cases hle : Nat.ble (len' + 1) 64 <;> rw [hle] at hchk <;> simp only at hchk
      · contradiction
      · exact checkLeafFast_sound hk i0 (len' + 1) (Nat.succ_pos _) (Nat.ble_eq.mp hle)
          wsL st rf stEnd rfEnd hlen hinv hrf hwords hchk
  | succ fuel ih =>
    intro len i0 wsL st rf stEnd rfEnd hlen hinv hrf hwords hchk
    cases len with
    | zero =>
      simp only [checkRangeFast, Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      exact ⟨hinv, hrf, fun _ _ n hn_lo hn_hi => by rw [Nat.add_zero] at hn_hi; omega⟩
    | succ len' =>
      rw [checkRangeFast_succ] at hchk
      set len := len' + 1
      cases hle : Nat.ble len 64 with
      | true =>
        rw [hle] at hchk; dsimp only at hchk
        exact checkLeafFast_sound hk i0 len (Nat.succ_pos _) (Nat.ble_eq.mp hle)
          wsL st rf stEnd rfEnd hlen hinv hrf hwords hchk
      | false =>
        rw [hle] at hchk; dsimp only at hchk
        set m1 := Nat.shiftRight len 1
        set m2 := Nat.sub len m1
        set mask1 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 (Nat.add m1 1))) 1
        set sh := Nat.mul 240 m1
        have hlen_gt : 64 < len := ble_eq_false_lt hle
        have hm1_eq : m1 = len / 2 := Nat.shiftRight_eq_div_pow len 1
        have hm2_eq : m2 = len - len / 2 := by dsimp only [m2]; rw [nat_sub_eq, hm1_eq]
        have hsplitLeft_eq : ∀ xs, splitLeft mask1 xs = xs.map (fun p => (p.1 &&& mask1, p.2 &&& mask1)) := by
          intro xs; induction xs with | nil => rfl | cons hd tl ihs => rcases hd with ⟨a, b⟩; simp [splitLeft, ihs]
        have hsplitRight_eq : ∀ xs, splitRight sh xs = xs.map (fun p => (p.1 >>> sh, p.2 >>> sh)) := by
          intro xs; induction xs with | nil => rfl | cons hd tl ihs => rcases hd with ⟨a, b⟩; simp [splitRight, ihs]
        set wsLeft := splitLeft mask1 wsL
        set wsRight := splitRight sh wsL
        cases hL : checkRangeFast lowerTree32.1 (mkKConsts k) (2 ^ k * JStart k) fuel i0 m1 wsLeft st rf with
        | none => rw [hL] at hchk; contradiction
        | some tup1 =>
          rcases tup1 with ⟨st1, rf1⟩
          rw [hL] at hchk
          have hlenL : wsLeft.length = 2 * 2 ^ k := by dsimp [wsLeft]; rw [hsplitLeft_eq]; simp [hlen]
          have hlenR : wsRight.length = 2 * 2 ^ k := by dsimp [wsRight]; rw [hsplitRight_eq]; simp [hlen]
          have hwordsL : ∀ u < 2 * 2 ^ k, ∀ m ≤ m1,
              ((lane 240 m (wsLeft.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
                (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).lo) ∧
              ((lane 240 m (wsLeft.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
                (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).hi) := by
            intro u hu m hm
            have hu_len : u < wsL.length := hlen.symm ▸ hu
            have hgetL : wsLeft.getD u (0, 0) = ((wsL.getD u (0, 0)).1 &&& mask1, (wsL.getD u (0, 0)).2 &&& mask1) := by
              dsimp [wsLeft]; rw [hsplitLeft_eq]
              simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len]
            rw [hgetL]; dsimp only [mask1]
            simp only [nat_sub_eq, nat_shl_eq, nat_mul_eq, nat_add_eq]
            rw [lane_and_mask (by omega : m < m1 + 1), lane_and_mask (by omega : m < m1 + 1)]
            exact hwords u hu m (hm.trans (by rw [hm1_eq]; omega))
          have hwordsR : ∀ u < 2 * 2 ^ k, ∀ m ≤ m2,
              ((lane 240 m (wsRight.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
                (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m1 + m))).lo) ∧
              ((lane 240 m (wsRight.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
                (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m1 + m))).hi) := by
            intro u hu m hm
            have hu_len : u < wsL.length := hlen.symm ▸ hu
            have hgetR : wsRight.getD u (0, 0) = ((wsL.getD u (0, 0)).1 >>> sh, (wsL.getD u (0, 0)).2 >>> sh) := by
              dsimp [wsRight]; rw [hsplitRight_eq]
              simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len]
            rw [hgetR]; dsimp only [sh]
            simp only [nat_mul_eq]
            rw [lane_shiftRight, lane_shiftRight]
            have hw := hwords u hu (m1 + m) (by rw [hm2_eq, hm1_eq] at *; omega)
            simpa only [Nat.add_assoc] using hw
          have resL := ih m1 i0 wsLeft st rf st1 rf1 hlenL hinv hrf hwordsL hL
          have hchkR : checkRangeFast lowerTree32.1 (mkKConsts k) (2 ^ k * JStart k) fuel (i0 + m1) m2 wsRight st1 rf1 = some (stEnd, rfEnd) := by
            simpa only [nat_add_eq] using hchk
          have resR := ih m2 (i0 + m1) wsRight st1 rf1 stEnd rfEnd hlenR resL.1 resL.2.1 hwordsR hchkR
          refine ⟨resR.1, resR.2.1, fun u hu n hn_lo hn_hi => ?_⟩
          by_cases hmid : n < edge (2 ^ k * (JStart k + ws k * (i0 + m1)))
          · exact resL.2.2 u hu n hn_lo hmid
          · have hn_loR : max 1000000000000 (edge (2 ^ k * (JStart k + ws k * (i0 + m1)))) ≤ n :=
              max_le ((le_max_left _ _).trans hn_lo) (Nat.le_of_not_lt hmid)
            have hn_hiR : n < edge (2 ^ k * (JStart k + ws k * (i0 + m1 + m2))) := by
              have heq : i0 + m1 + m2 = i0 + len := by rw [hm2_eq, hm1_eq]; omega
              simpa only [heq] using hn_hi
            exact resR.2.2 u hu n hn_loR hn_hiR

theorem walk_chunk_sound {k i0 len : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {s8_0 : ℕ}
    (hs8_eq : s8_0 = Ap2PowMomentLaw.packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i))
    {p0 p1 : List (List (ℕ × ℕ))}
    (hp0 : ∀ t ≤ k, PairSoundAt k 0 t (p0.getD t []))
    (hp1 : ∀ t ≤ k, PairSoundAt k 1 t (p1.getD t []))
    (hchk : checkChunkFast k i0 len (reconstructFromPairs k p0 p1 s8_0) = true) :
    ∀ u < 2 * 2 ^ k, ∀ n : ℕ,
      max 1000000000000 (edge (2 ^ k * (JStart k + ws k * i0))) ≤ n →
      n < edge (2 ^ k * (JStart k + ws k * (i0 + len))) →
      |psi (4 * 2 ^ k) ((oddResidues k).getD u 0) n - (n : ℝ) / ((4 * 2 ^ k).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  set words := reconstructFromPairs k p0 p1 s8_0
  unfold checkChunkFast at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hchk
  rcases hchk with ⟨⟨_, hi0_len, hlen⟩, ⟨⟨stEnd, rfEnd⟩, hrange⟩⟩
  have hkc_eq := kConstsOf_eq hk
  have hrf_eq := rf0Of_eq hk
  rw [hkc_eq] at hrf_eq
  rw [hkc_eq, nat_mul_eq, nat_shl_eq, Nat.one_shiftLeft] at hrange
  set maskC := (1 <<< (240 * (len + 1))) - 1
  set shC := 240 * i0
  set wsSlice := splitLeft maskC (splitRight shC words)
  have hslice_eq : splitLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 240 (Nat.add len 1))) 1)
      (splitRight (Nat.mul 240 i0) words) = wsSlice := by
    simp only [nat_sub_eq, nat_shl_eq, nat_mul_eq, nat_add_eq]; rfl
  rw [hslice_eq] at hrange
  have hsplitLeft_eq : ∀ xs, splitLeft maskC xs = xs.map (fun p => (p.1 &&& maskC, p.2 &&& maskC)) := by
    intro xs; induction xs with | nil => rfl | cons hd tl ihs => rcases hd with ⟨a, b⟩; simp [splitLeft, ihs]
  have hsplitRight_eq : ∀ xs, splitRight shC xs = xs.map (fun p => (p.1 >>> shC, p.2 >>> shC)) := by
    intro xs; induction xs with | nil => rfl | cons hd tl ihs => rcases hd with ⟨a, b⟩; simp [splitRight, ihs]
  have hlenS : wsSlice.length = 2 * 2 ^ k := by
    dsimp [wsSlice]; rw [hsplitLeft_eq, hsplitRight_eq]; simp [hlen]
  have hN_pos : 0 < NGrid k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hwordsS : ∀ u < 2 * 2 ^ k, ∀ m ≤ len,
      ((lane 240 m (wsSlice.getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).lo) ∧
      ((lane 240 m (wsSlice.getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
        (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * (i0 + m))).hi) := by
    intro u hu m hm
    have hu_len : u < words.length := hlen.symm ▸ hu
    have hgetS : wsSlice.getD u (0, 0) = (((words.getD u (0, 0)).1 >>> shC) &&& maskC, ((words.getD u (0, 0)).2 >>> shC) &&& maskC) := by
      dsimp [wsSlice]; rw [hsplitLeft_eq, hsplitRight_eq]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len]
    rw [hgetS]; dsimp only [maskC, shC]
    rw [lane_and_mask (by omega : m < len + 1), lane_and_mask (by omega : m < len + 1),
      lane_shiftRight, lane_shiftRight]
    exact reconstructFromPairs_lane_eq hk hSupp hb hs8_eq hp0 hp1 hu (by omega : i0 + m < NGrid k)
  exact (checkRangeFast_sound hk 20 len i0 wsSlice initWalkState (rf0Of k) stEnd rfEnd
    hlenS initWalkState_inv hrf_eq hwordsS hrange).2.2


end Ap2PowWalk
end
