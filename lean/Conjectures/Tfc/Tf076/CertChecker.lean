namespace Tf076CertChecker

inductive LeafCert where
  | refBall : LeafCert
  | moment (kind : Nat) (p0 p1 p2 : Int) : LeafCert
  | schur (sp : Nat) (y : List Int) : LeafCert

inductive KDTree where
  | leaf (c : LeafCert) : KDTree
  | split (axis : Nat) (left right : KDTree) : KDTree

structure Box where
  l0 : Int
  u0 : Int
  s0 : Nat
  l1 : Int
  u1 : Int
  s1 : Nat
  l2 : Int
  u2 : Int
  s2 : Nat

def denK : Int := 3935460031375287

def k00 : Int := 1116175057450000
def k01 : Int := -182333785800000
def k02 : Int := 317378554825000
def k11 : Int := 755122094400000
def k12 : Int := 23580974250000
def k22 : Int := 895179145987500

def refN0 : Int := 295209728
def refN1 : Int := 222943367
def refN2 : Int := 139862963
def refDen : Int := 1000000000

def X144 : Nat := Nat.pow 2 144
def H144 : Nat := Nat.pow 2 143
def X144m1 : Nat := X144 - 1

def XP0 : Nat := X144
def XP1 : Nat := XP0 * XP0
def XP2 : Nat := XP1 * XP1
def XP3 : Nat := XP2 * XP2
def XP4 : Nat := XP3 * XP3
def XP5 : Nat := XP4 * XP4
def XP6 : Nat := XP5 * XP5
def XP7 : Nat := XP6 * XP6

def xpAt : Nat → Nat
  | 0 => XP0
  | 1 => XP1
  | 2 => XP2
  | 3 => XP3
  | 4 => XP4
  | 5 => XP5
  | 6 => XP6
  | _ => XP7

def pV : Nat × Nat := (1 + 2 * X144 + XP1, 0)
def pMV : Nat × Nat := (2 * X144, 1 + XP1)

def mulPair (a b : Nat × Nat) : Nat × Nat :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def addPair (a b : Nat × Nat) : Nat × Nat :=
  (a.1 + b.1, a.2 + b.2)

def scalePair (k : Nat) (a : Nat × Nat) : Nat × Nat :=
  (k * a.1, k * a.2)

def pV2 : Nat × Nat := mulPair pV pV
def pV4 : Nat × Nat := mulPair pV2 pV2

def packPair (cs : List Int) : Nat × Nat :=
  cs.foldr (fun c pn =>
    match c with
    | Int.ofNat a => (a + X144 * pn.1, X144 * pn.2)
    | Int.negSucc a => (X144 * pn.1, (a + 1) + X144 * pn.2)) (0, 0)

def unpackPow2 : Nat → Nat → List Int → List Int
  | 0, v, acc => (Int.ofNat (Nat.mod v X144) - Int.ofNat H144) :: acc
  | d + 1, v, acc =>
    let p := xpAt d
    let acc1 := unpackPow2 d (Nat.div v p) acc
    unpackPow2 d (Nat.mod v p) acc1

def depthFor (len : Nat) : Nat :=
  if len ≤ 16 then 4
  else if len ≤ 32 then 5
  else if len ≤ 64 then 6
  else if len ≤ 128 then 7
  else 8

def unpackHalf (p : Nat × Nat) (halfIdx : Nat) : List Int :=
  let totalLen := 2 * halfIdx + 1
  let off := H144 * Nat.div (Nat.pow X144 totalLen - 1) X144m1
  let val := p.1 + off - p.2
  let valPos := Nat.div val (Nat.pow X144 halfIdx)
  let raw := unpackPow2 (depthFor (halfIdx + 1)) valPos []
  raw.take (halfIdx + 1)

def l1Sym : List Int → Nat
  | [] => 0
  | c0 :: cs => c0.natAbs + 2 * cs.foldl (fun s c => s + c.natAbs) 0

def uCoeffs : List Int → List Int
  | [] => []
  | [a] => [a]
  | [a, b] => [a, b]
  | a :: b :: c :: rest => (a - c) :: uCoeffs (b :: c :: rest)

def resSqSumAux : Nat → Nat → List Int → List Int → Nat
  | 0, _, _, _ => 0
  | fuel + 1, k, ws, ns =>
    match ws, ns with
    | [], [] => 0
    | _, _ =>
      let wk := ws.headD 0
      let nk := ns.headD 0
      let rk : Nat := (((k : Int) + 1) * wk - nk).natAbs
      let term : Nat :=
        if rk == 0 then 0
        else
          let num := 246 * rk * rk
          let den := 123 + 20 * (k + 1)
          Nat.div (num + den - 1) den
      term + resSqSumAux fuel (k + 1) ws.tail ns.tail

def absInt (x : Int) : Int := Int.ofNat x.natAbs

def checkVertex (dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es : Int) (b0 b1 b2 : Bool) : Bool :=
  let d0 := if b0 then du0 else dl0
  let d1 := if b1 then du1 else dl1
  let d2 := if b2 then du2 else dl2
  let y0 := d0 - g0
  let y1 := 2 * d1 - g1
  let y2 := 3 * d2 - g2
  let ky0 := k00 * y0 + k01 * y1 + k02 * y2
  let ky1 := k01 * y0 + k11 * y1 + k12 * y2
  let ky2 := k02 * y0 + k12 * y1 + k22 * y2
  let dY := d0 * y0 + d1 * y1 + d2 * y2
  let yKY := y0 * ky0 + y1 * ky1 + y2 * ky2
  let a0 := absInt (2 * ky0 - denK * d0)
  let a1 := absInt (2 * ky1 - denK * d1)
  let a2 := absInt (2 * ky2 - denK * d2)
  decide (denK * dY - yKY + es * (a0 + a1 + a2) < 0)

def checkAllVertices (dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es : Int) : Bool :=
  checkVertex dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es false false false &&
  checkVertex dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es false false true &&
  checkVertex dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es false true false &&
  checkVertex dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es false true true &&
  checkVertex dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es true false false &&
  checkVertex dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es true false true &&
  checkVertex dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es true true false &&
  checkVertex dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es true true true

def checkSchur (b : Box) (sp : Nat) (y : List Int) : Bool :=
  if y.isEmpty then false
  else
    let d := y.length - 1
    if 42 < d then false
    else
      let D : Nat := Nat.pow 2 sp
      let D2 : Nat := D * D
      let D4 : Nat := D2 * D2
      let denW : Nat := 256 * D4 * D
      let l1y : Nat := l1Sym y
      if H144 ≤ 1024 * (D4 * l1y + l1y * l1y * l1y * l1y * l1y) then false
      else
        let sym := y.tail.reverse ++ y
        let py := packPair sym
        let py2 := mulPair py py
        let py3 := mulPair py py2
        let py5 := mulPair py2 py3
        let halfW := 5 * d + 4
        let halfN := 3 * d + 1
        let shiftY := Nat.pow X144 (4 * d + 4)
        let pW := addPair (scalePair (256 * D4 * shiftY) py) (mulPair pV4 py5)
        let pN := scalePair (320 * D2) (mulPair pV py3)
        let vW := unpackHalf (mulPair pV pW) (halfW + 1)
        if 12 * denW < l1Sym vW then false
        else
          let mvW := unpackHalf (mulPair pMV pW) (halfW + 1)
          if 48 * denW < 25 * l1Sym mvW then false
          else
            let Wc := unpackHalf pW halfW
            let Nc := unpackHalf pN halfN
            let cfW := uCoeffs Wc
            let cfN := uCoeffs Nc
            let x0 := cfW.headD 0
            let cfW1 := cfW.tail
            let x1 := cfW1.headD 0
            let cfW2 := cfW1.tail
            let x2 := cfW2.headD 0
            let n0 := cfN.headD 0
            let cfN1 := cfN.tail
            let n1 := cfN1.headD 0
            let cfN2 := cfN1.tail
            let n2 := cfN2.headD 0
            let g0 := n0 - x0
            let g1 := n1 - 2 * x1
            let g2 := n2 - 3 * x2
            let rSqCeil := resSqSumAux (halfW + 1) 3 cfW2.tail cfN2.tail
            let eNum : Int := Int.ofNat (Nat.sqrt (121 * rSqCeil) + 1)
            let sm := max b.s0 (max b.s1 b.s2)
            let S : Int := Int.ofNat (Nat.pow 2 sm)
            let denWI : Int := Int.ofNat denW
            let f0 : Int := Int.ofNat (Nat.pow 2 (sm - b.s0))
            let f1 : Int := Int.ofNat (Nat.pow 2 (sm - b.s1))
            let f2 : Int := Int.ofNat (Nat.pow 2 (sm - b.s2))
            let dl0 := b.l0 * f0 * denWI - x0 * S
            let du0 := b.u0 * f0 * denWI - x0 * S
            let dl1 := b.l1 * f1 * denWI - x1 * S
            let du1 := b.u1 * f1 * denWI - x1 * S
            let dl2 := b.l2 * f2 * denWI - x2 * S
            let du2 := b.u2 * f2 * denWI - x2 * S
            checkAllVertices dl0 du0 dl1 du1 dl2 du2 (g0 * S) (g1 * S) (g2 * S) (eNum * S)

def polyV4Two (p0 p1 p2 : Int) : Int :=
  p0 * p0 * p0 * p0 + 2 * p0 * p0 * p0 * p1 + 6 * p0 * p0 * p1 * p1 +
  6 * p0 * p0 * p1 * p2 + 6 * p0 * p0 * p2 * p2 + 4 * p0 * p1 * p1 * p1 +
  12 * p0 * p1 * p1 * p2 + 12 * p0 * p1 * p2 * p2 + 4 * p0 * p2 * p2 * p2 +
  2 * p1 * p1 * p1 * p1 + 6 * p1 * p1 * p1 * p2 + 12 * p1 * p1 * p2 * p2 +
  8 * p1 * p2 * p2 * p2 + 3 * p2 * p2 * p2 * p2

def minSqInt (lo hi : Int) : Int :=
  if lo ≤ 0 && 0 ≤ hi then 0
  else min (lo * lo) (hi * hi)

def maxSqInt (lo hi : Int) : Int :=
  max (lo * lo) (hi * hi)

def checkMoment (b : Box) (kind : Nat) (p0 p1 p2 : Int) : Bool :=
  let sm := max b.s0 (max b.s1 b.s2)
  let S : Int := Int.ofNat (Nat.pow 2 sm)
  let L0 := b.l0 * Int.ofNat (Nat.pow 2 (sm - b.s0))
  let U0 := b.u0 * Int.ofNat (Nat.pow 2 (sm - b.s0))
  let L1 := b.l1 * Int.ofNat (Nat.pow 2 (sm - b.s1))
  let U1 := b.u1 * Int.ofNat (Nat.pow 2 (sm - b.s1))
  let L2 := b.l2 * Int.ofNat (Nat.pow 2 (sm - b.s2))
  let U2 := b.u2 * Int.ofNat (Nat.pow 2 (sm - b.s2))
  match kind with
  | 0 => decide (L1 > U0) || decide (U1 < -U0)
  | 1 => decide (U0 + 3 * U2 < 0)
  | 2 => decide (L2 > U0)
  | 3 =>
    let x1ms := minSqInt L1 U1
    decide (0 ≤ U0) && decide (0 ≤ U0 + 3 * U2) && decide (4 * x1ms > U0 * (U0 + 3 * U2))
  | 4 =>
    let x0ms := let z := max 0 L0; z * z
    let x1ms := minSqInt L1 U1
    let x2ms := minSqInt L2 U2
    decide (7000000 * (x0ms + 2 * x1ms + 3 * x2ms) > 45 * 41827 * S * S)
  | 5 =>
    decide (0 < L0) &&
    decide (4000000000000 * (L0 * L0 * L0) > 125 * (2 * U0 + U1) * (41827 * 41827) * (S * S))
  | 6 => decide (-527 * U0 - 1576 * U1 + 375 * L2 > 0)
  | 7 =>
    let qmax := 3 * maxSqInt L0 U0 + 4 * maxSqInt L1 U1 + 3 * maxSqInt L2 U2
    decide (0 < L0) &&
    decide (2 * (153 * 153 * 153) * (L0 * L0 * L0 * L0) * (S * S) >
      625 * (28 * 28 * 28) * (qmax * qmax * qmax))
  | 8 =>
    let w0 := p0
    let w1 := 2 * p1
    let w2 := 3 * p2
    let lmin := (if 0 < w0 then w0 * L0 else w0 * U0) +
                (if 0 < w1 then w1 * L1 else w1 * U1) +
                (if 0 < w2 then w2 * L2 else w2 * U2)
    let lmax := (if 0 < w0 then w0 * U0 else w0 * L0) +
                (if 0 < w1 then w1 * U1 else w1 * L1) +
                (if 0 < w2 then w2 * U2 else w2 * L2)
    let mAbs := if 0 < lmin then lmin else if lmax < 0 then -lmax else 0
    let pv := polyV4Two p0 p1 p2
    let S2 := S * S
    let S4 := S2 * S2
    let m2 := mAbs * mAbs
    let m4 := m2 * m2
    decide (0 < mAbs) &&
    decide (2000000000000000000 * m4 > 625 * (41827 * 41827 * 41827) * pv * S4)
  | _ => false

def checkRefCorner (L0 U0 L1 U1 L2 U2 S rhs : Int) (b0 b1 b2 : Bool) : Bool :=
  let c0 := if b0 then U0 else L0
  let c1 := if b1 then U1 else L1
  let c2 := if b2 then U2 else L2
  let d0 := c0 * refDen - refN0 * S
  let d1 := c1 * refDen - refN1 * S
  let d2 := c2 * refDen - refN2 * S
  decide (100000000 * (d0 * d0 + 2 * d1 * d1 + 3 * d2 * d2) < rhs)

def checkRefBall (b : Box) : Bool :=
  let sm := max b.s0 (max b.s1 b.s2)
  let S : Int := Int.ofNat (Nat.pow 2 sm)
  let L0 := b.l0 * Int.ofNat (Nat.pow 2 (sm - b.s0))
  let U0 := b.u0 * Int.ofNat (Nat.pow 2 (sm - b.s0))
  let L1 := b.l1 * Int.ofNat (Nat.pow 2 (sm - b.s1))
  let U1 := b.u1 * Int.ofNat (Nat.pow 2 (sm - b.s1))
  let L2 := b.l2 * Int.ofNat (Nat.pow 2 (sm - b.s2))
  let U2 := b.u2 * Int.ofNat (Nat.pow 2 (sm - b.s2))
  let sd := S * refDen
  let rhs := 9 * sd * sd
  checkRefCorner L0 U0 L1 U1 L2 U2 S rhs false false false &&
  checkRefCorner L0 U0 L1 U1 L2 U2 S rhs false false true &&
  checkRefCorner L0 U0 L1 U1 L2 U2 S rhs false true false &&
  checkRefCorner L0 U0 L1 U1 L2 U2 S rhs false true true &&
  checkRefCorner L0 U0 L1 U1 L2 U2 S rhs true false false &&
  checkRefCorner L0 U0 L1 U1 L2 U2 S rhs true false true &&
  checkRefCorner L0 U0 L1 U1 L2 U2 S rhs true true false &&
  checkRefCorner L0 U0 L1 U1 L2 U2 S rhs true true true

def splitBox (b : Box) (axis : Nat) : Box × Box :=
  match axis with
  | 0 =>
    let m := b.l0 + b.u0
    ({ b with l0 := 2 * b.l0, u0 := m, s0 := b.s0 + 1 },
     { b with l0 := m, u0 := 2 * b.u0, s0 := b.s0 + 1 })
  | 1 =>
    let m := b.l1 + b.u1
    ({ b with l1 := 2 * b.l1, u1 := m, s1 := b.s1 + 1 },
     { b with l1 := m, u1 := 2 * b.u1, s1 := b.s1 + 1 })
  | _ =>
    let m := b.l2 + b.u2
    ({ b with l2 := 2 * b.l2, u2 := m, s2 := b.s2 + 1 },
     { b with l2 := m, u2 := 2 * b.u2, s2 := b.s2 + 1 })

def checkLeaf (b : Box) : LeafCert → Bool
  | LeafCert.refBall => checkRefBall b
  | LeafCert.moment kind p0 p1 p2 => checkMoment b kind p0 p1 p2
  | LeafCert.schur sp y => checkSchur b sp y

def checkTree (b : Box) : KDTree → Bool
  | KDTree.leaf c => checkLeaf b c
  | KDTree.split axis l r =>
    let p := splitBox b axis
    checkTree p.1 l && checkTree p.2 r

def rootBox : Box := ⟨1, 27, 6, -25, 25, 6, -20, 20, 6⟩

end Tf076CertChecker
