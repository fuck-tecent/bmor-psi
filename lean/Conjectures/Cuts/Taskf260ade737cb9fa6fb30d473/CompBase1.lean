noncomputable section

namespace F260
abbrev W9 : Nat := 223092870

abbrev BCUT : Nat := 64000000

abbrev XLO : Nat := 10000000000

abbrev XHI : Nat := 100000000000

abbrev XMAX : Nat := 100200000000

abbrev M0 : Nat := 524288

noncomputable def IsOddPrime (q : Nat) : Prop :=
  q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47

noncomputable def IsOddPrime14 (q : Nat) : Prop :=
  q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47

noncomputable section LogSplit
noncomputable def w9Primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23]

end LogSplit
namespace MicroGrid
noncomputable def Q : Nat := 2 ^ 80

noncomputable def nextAnchor (t : Nat) : Nat := t + t * 25171969 / 51539607552

noncomputable def anchor : Nat → Nat
  | 0 => Q
  | j + 1 => nextAnchor (anchor j)

noncomputable def edge (b s : Nat) : Nat :=
  (anchor b / 2 ^ 49) * (2 * 524288 ^ 2 + 2 * 524288 * s + s ^ 2) / 2 ^ 70

noncomputable def rawEdge (j : Nat) : Nat := edge (j / 256) (Nat.mod j 256 + 1)

noncomputable def endpoint0 (j : Nat) : Nat := min BCUT (rawEdge j)

noncomputable def left0 (j : Nat) : Nat := if j = 0 then 0 else endpoint0 (j - 1)

noncomputable def node0 (j : Nat) : Nat := edge (j / 256) (Nat.mod j 256) * 1048577 / 1048576

abbrev first0 : Nat := 1765432

abbrev last0 : Nat := 9423758

noncomputable def Mq (sh : Nat) : Nat := M0 >>> sh

noncomputable def nodeQ (sh j : Nat) : Nat := node0 (j <<< sh)

end MicroGrid
noncomputable section ShortTransfer
open MicroGrid
end ShortTransfer
noncomputable section LongAbel
noncomputable def muW9 (d : Nat) : Int :=
  if Nat.gcd d W9 ≠ 1 then 0
  else if d = 1 then 1
  else
    let c29 := Nat.mod d 29 == 0
    let c31 := Nat.mod d 31 == 0
    let c37 := Nat.mod d 37 == 0
    if (c29 && (Nat.mod d 841 == 0)) || (c31 && (Nat.mod d 961 == 0)) || (c37 && (Nat.mod d 1369 == 0)) then 0
    else if (c29 && d ≠ 29) || (c31 && d ≠ 31) || (c37 && d ≠ 37) then 1
    else -1

end LongAbel
namespace PackedWord
noncomputable def lane (w i x : Nat) : Nat := (x >>> (w * i)) % (2 ^ w)

noncomputable def repK : Nat → Nat → Nat → Nat
  | 0, _, seed => seed
  | k + 1, per, seed =>
    let r := repK k per seed
    r ||| (r <<< (per * 2 ^ k))

noncomputable def mark64 (p r k : Nat) : Nat := repK k (64 * p) ((1 : Nat) <<< (64 * r))

noncomputable def trim (v bits : Nat) : Nat := v &&& ((1 <<< bits) - 1)

end PackedWord
namespace WheelCert
open PackedWord
noncomputable def fits (P slope E i v : Nat) : Prop := P * v ≤ slope * i + E ∧ slope * (i + 1) ≤ P * v + E

noncomputable def mask64 (q P badM a : Nat) : Nat :=
  let k := (P / q).log2 + 1
  let m := mark64 q a k
  trim (m ^^^ (m &&& badM)) (64 * P)

noncomputable def badPrime (P p : Nat) : Nat := mark64 p 0 ((P / p).log2 + 1)

noncomputable def badW5 (P : Nat) : Nat :=
  badPrime P 2 ||| badPrime P 3 ||| badPrime P 5 ||| badPrime P 7 ||| badPrime P 11

noncomputable def badW6 (P : Nat) : Nat := badW5 P ||| badPrime P 13

noncomputable def badW7 (P : Nat) : Nat := badW6 P ||| badPrime P 17

noncomputable def badW6_19 (P : Nat) : Nat := badW6 P ||| badPrime P 19

noncomputable def badW6_23 (P : Nat) : Nat := badW6 P ||| badPrime P 23

noncomputable def certLoop (q P slope E badM : Nat) : Nat → Bool :=
  let b : Nat := 2 ^ 64
  let topP : Nat := (1 : Nat) <<< (64 * P)
  let unitW : Nat := (topP - 1) / (b - 1)
  let idxW : Nat := (P * topP - unitW) / (b - 1) - unitW
  let grd : Nat := unitW * 2 ^ 63
  let rhs1 : Nat := slope * idxW + E * unitW
  let lhs2 : Nat := slope * (idxW + unitW)
  let eUnit : Nat := E * unitW
  let rec go : Nat → Bool
    | 0 => true
    | a' + 1 =>
      let ok := if Nat.gcd a' q == 1 then
        let m := mask64 q P badM a'
        let cnt := (slope * topP - m) / (b - 1)
        let pCnt := P * cnt
        (m % (b - 1) == slope) &&
        (((grd + rhs1 - pCnt) &&& grd) == grd) &&
        (((grd + (pCnt + eUnit) - lhs2) &&& grd) == grd)
      else true
      ok && go a'
  go

noncomputable def certAll (q P slope E badM : Nat) : Bool := certLoop q P slope E badM q

set_option maxHeartbeats 800000 in
noncomputable def certRange (q P slope E badM lo cnt : Nat) : Bool :=
  let b : Nat := 2 ^ 64
  let topP : Nat := (1 : Nat) <<< (64 * P)
  let unitW : Nat := (topP - 1) / (b - 1)
  let idxW : Nat := (P * topP - unitW) / (b - 1) - unitW
  let grd : Nat := unitW * 2 ^ 63
  let rhs1 : Nat := slope * idxW + E * unitW
  let lhs2 : Nat := slope * (idxW + unitW)
  let eUnit : Nat := E * unitW
  let rec go : Nat → Nat → Bool
    | _, 0 => true
    | a, k + 1 =>
      let ok := if Nat.gcd a q == 1 then
        let m := mask64 q P badM a
        let cntv := (slope * topP - m) / (b - 1)
        let pCnt := P * cntv
        (m % (b - 1) == slope) &&
        (((grd + rhs1 - pCnt) &&& grd) == grd) &&
        (((grd + (pCnt + eUnit) - lhs2) &&& grd) == grd)
      else true
      ok && go (a + 1) k
  go lo cnt

noncomputable def rhoDenN (q : Nat) : Nat :=
  if W9 % q == 0 then ((List.range q).filter (fun n => Nat.gcd q n == 1)).length else q

end WheelCert
namespace HistSieve
noncomputable section
open PackedWord
noncomputable def repWAux (L v : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, G =>
    if G = 0 then 0
    else
      let h := G / 2
      let y := repWAux L v f h
      let dbl := y + (y <<< (L * h))
      if G % 2 = 0 then dbl else dbl + (v <<< (L * (G - 1)))

noncomputable def repW (L G v : Nat) : Nat := repWAux L v (G.log2 + 1) G

noncomputable def cstep (S w h G x : Nat) : Nat :=
  let m := repW (2 * S * h) G (((1 : Nat) <<< (w * h)) - 1)
  (x &&& m) ||| ((x >>> ((S - w) * h)) &&& (m <<< (w * h)))

noncomputable def Layout (S w G h x : Nat) (f : Nat → Nat) : Prop :=
  ∀ bl < G, ∀ i < h, ∀ j < w, x.testBit (S * h * bl + w * i + j) = (f (bl * h + i)).testBit j

noncomputable def compactN (S w n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | d + 1, x => cstep S w (2 ^ d) (n / 2 ^ (d + 1)) (compactN S w n d x)

noncomputable def estep (S w h G x : Nat) : Nat :=
  let m := repW (2 * S * h) G (((1 : Nat) <<< (w * h)) - 1)
  (x &&& m) ||| (((x >>> (w * h)) &&& m) <<< (S * h))

noncomputable def CleanLayout (S w G h x : Nat) (f : Nat → Nat) : Prop :=
  (∀ bl < G, ∀ i < h, ∀ j < w, x.testBit (S * h * bl + w * i + j) = (f (bl * h + i)).testBit j) ∧
  (∀ bl < G, ∀ r, w * h ≤ r → r < S * h → x.testBit (S * h * bl + r) = false) ∧
  (∀ t, S * h * G ≤ t → x.testBit t = false)

noncomputable def expandRec (S w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | d + 1, G, x => expandRec S w d (2 * G) (estep S w (2 ^ d) G x)

noncomputable def expandN (S w d x : Nat) : Nat := expandRec S w d 1 x

noncomputable def NROW : Nat := 32768

noncomputable def baseOrigin : Nat := 1765376  -- 6896 * 256

noncomputable def baseBlock : Nat := 6896

noncomputable def rad128 : Nat := (1 : Nat) <<< 128

noncomputable def cap128 : Nat := (1 : Nat) <<< (128 * NROW)

noncomputable def ones128 : Nat := (cap128 - 1) / (rad128 - 1)

noncomputable def grd128 : Nat := ones128 * ((1 : Nat) <<< 127)

noncomputable def ones32 : Nat := (cap128 - 1) / (((1 : Nat) <<< 32) - 1)

abbrev Valid128 (f : Nat → Nat) : Prop := ∀ i < NROW, f i < 2 ^ 128

noncomputable def gLane (s : Nat) : Nat := 2 * 524288 ^ 2 + 2 * 524288 * (s + 1) + (s + 1) ^ 2

noncomputable def mkG : Nat → Nat
  | 0 => 0
  | s + 1 => mkG s + (gLane s <<< (128 * s))

noncomputable def g128 : Nat := mkG 256

noncomputable def microMask128 : Nat := (((1 <<< (256 * 128)) - 1) / (rad128 - 1)) * (2 ^ 28 - 1)

noncomputable def micro128 (v : Nat) : Nat := ((g128 * (v >>> 49)) >>> 70) &&& microMask128

noncomputable def block128 : Nat → Nat → Nat × Nat
  | 0, v => (MicroGrid.nextAnchor v, micro128 v)
  | d + 1, v =>
    let l := block128 d v
    let r := block128 d l.1
    (r.1, l.2 + (r.2 <<< (128 * 256 * 2 ^ d)))

noncomputable def clampRow (v keep : Nat) : Nat :=
  if keep = NROW then v
  else
    let stop := (1 : Nat) <<< (128 * keep)
    (v % stop) + BCUT * (ones128 - (stop - 1) / (rad128 - 1))

noncomputable def remP128 (v p m : Nat) : Nat :=
  v - p * (((v * m) >>> 32) &&& (ones128 * (2 ^ 26 - 1)))

noncomputable def condMove128 (x r b : Nat) : Nat :=
  let sel := (((r >>> b) &&& ones128) * (2 ^ 128 - 1))
  x ^^^ ((x ^^^ (x <<< (1 <<< b))) &&& sel)

noncomputable def move128 : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | d + 1, x, r => condMove128 (move128 d x r) r d

noncomputable def badP128 (v p m pat bits : Nat) : Nat := move128 bits (ones128 * pat) (remP128 v p m)

noncomputable def widthMask128 (d : Nat) : Nat := move128 6 ones128 d - ones128

noncomputable def badW9All (v : Nat) : Nat :=
  (((badP128 v 2 2147483648 1431655765 1 ||| badP128 v 3 1431655766 1227133513 2) |||
    (badP128 v 5 858993460 1108378657 3 ||| badP128 v 7 613566757 270549121 3)) |||
   ((badP128 v 11 390451573 4196353 4 ||| badP128 v 13 330382100 67117057 4) |||
    (badP128 v 17 252645136 131073 5 ||| badP128 v 19 226050911 524289 5))) |||
  badP128 v 23 186737709 8388609 5

noncomputable def liveW9 (v d : Nat) : Nat :=
  let w := widthMask128 d
  w ^^^ (w &&& badW9All v)

noncomputable def badScalarW9 (e : Nat) : Nat :=
  (((1431655765 <<< (e % 2) ||| 1227133513 <<< (e % 3)) |||
    (1108378657 <<< (e % 5) ||| 270549121 <<< (e % 7))) |||
   ((4196353 <<< (e % 11) ||| 67117057 <<< (e % 13)) |||
    (131073 <<< (e % 17) ||| 524289 <<< (e % 19)))) |||
  8388609 <<< (e % 23)

noncomputable def liveScalarW9 (d e : Nat) : Nat :=
  let w := 2 ^ d - 1
  w ^^^ (w &&& badScalarW9 e)

noncomputable def pop32Scalar (v : Nat) : Nat :=
  let h := v - ((v >>> 1) &&& 0x55555555)
  let t := (h &&& 0x33333333) + ((h >>> 2) &&& 0x33333333)
  let b := (t &&& 0x0f0f0f0f) + ((t >>> 4) &&& 0x0f0f0f0f)
  let b1 := (b &&& 0x00ff00ff) + ((b >>> 8) &&& 0x00ff00ff)
  (b1 &&& 0x0000ffff) + ((b1 >>> 16) &&& 0x0000ffff)

noncomputable def pop32_4x (x : Nat) : Nat :=
  let h := x - ((x >>> 1) &&& (ones32 * 0x55555555))
  let t := (h &&& (ones32 * 0x33333333)) + ((h >>> 2) &&& (ones32 * 0x33333333))
  let b := (t &&& (ones32 * 0x0f0f0f0f)) + ((t >>> 4) &&& (ones32 * 0x0f0f0f0f))
  let b1 := (b &&& (ones32 * 0x00ff00ff)) + ((b >>> 8) &&& (ones32 * 0x00ff00ff))
  (b1 &&& (ones32 * 0x0000ffff)) + ((b1 >>> 16) &&& (ones32 * 0x0000ffff))

noncomputable def pFour (a b c d : Nat) : Nat := a + 256 * (b + 256 * (c + 256 * d))

noncomputable def pHalf (x : Nat) : Nat := x - ((x / 2) &&& 85)

noncomputable def pQuart (x : Nat) : Nat := (pHalf x &&& 51) + ((pHalf x / 4) &&& 51)

noncomputable def pWhole (x : Nat) : Nat := (pQuart x &&& 15) + ((pQuart x / 16) &&& 15)

noncomputable def pCount (x s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pCount x s n + if x.testBit (s + n) then 1 else 0

noncomputable def extract4 (l maskQ a0 a1 a2 a3 : Nat) : Nat :=
  let x := (l &&& (maskQ >>> a0)) + ((l &&& (maskQ >>> a1)) <<< 32) +
           ((l &&& (maskQ >>> a2)) <<< 64) + ((l &&& (maskQ >>> a3)) <<< 96)
  let p := pop32_4x x
  let m := ones128 * 15
  (p &&& m) + (((p >>> 32) &&& m) <<< 4) + (((p >>> 64) &&& m) <<< 8) + (((p >>> 96) &&& m) <<< 12)

noncomputable def modPatOk (q pat : Nat) : Prop :=
  ∀ (r : Fin q) (a : Fin q) (j : Fin 32), 1 ≤ a.val →
    (((pat <<< r.val) >>> a.val).testBit j.val) = decide ((j.val + a.val) % q = r.val)

noncomputable def mkCompactMasks (S w n : Nat) : Nat → Nat → List (Nat × Nat)
  | _, 0 => []
  | d, rem + 1 =>
    let h := 1 <<< d
    let m := repW (2 * S * h) (n / (2 * h)) (((1 : Nat) <<< (w * h)) - 1)
    (m, m <<< (w * h)) :: mkCompactMasks S w n (d + 1) rem

noncomputable def compactWithMasks (S w : Nat) : Nat → List (Nat × Nat) → Nat → Nat
  | _, [], x => x
  | d, (m, mSh) :: rest, x =>
    let x' := (x &&& m) ||| ((x >>> ((S - w) * (1 <<< d))) &&& mSh)
    compactWithMasks S w (d + 1) rest x'

noncomputable def catLinear (w : Nat) : List Nat → Nat × Nat
  | [] => (0, 0)
  | x :: xs =>
    let p := catLinear w xs
    (p.1 + 1, x + (p.2 <<< w))

noncomputable def catTreeAux (w : Nat) : Nat → List Nat → Nat × Nat
  | _, [] => (0, 0)
  | _, [x] => (1, x)
  | 0, xs => catLinear w xs
  | f + 1, x :: y :: rest =>
    let xs := x :: y :: rest
    let half := xs.length / 2
    let pL := catTreeAux w f (xs.take half)
    let pR := catTreeAux w f (xs.drop half)
    (pL.1 + pR.1, pL.2 + (pR.2 <<< (w * pL.1)))

noncomputable def catTree (w : Nat) (xs : List Nat) : Nat × Nat := catTreeAux w 16 xs

noncomputable def rowPasses (r v prev : Nat) : List (Nat × Nat) :=
  let pv := ((v <<< 128) % cap128) + prev
  let d := v - pv
  if r ≤ 211 then [(v, d)]
  else if r ≤ 222 then
    let d1 := (d >>> 1) &&& (ones128 * 127)
    [(pv + d1, d1), (v, d - d1)]
  else
    let dh := (d >>> 1) &&& (ones128 * 127)
    let mid := pv + dh
    let d1 := (dh >>> 1) &&& (ones128 * 63)
    let dr := d - dh
    let d3 := (dr >>> 1) &&& (ones128 * 63)
    [(pv + d1, d1), (mid, dh - d1), (mid + d3, d3), (v, dr - d3)]

end
end HistSieve
namespace CarryFreeMul
noncomputable section
open PackedWord HistSieve
end
end CarryFreeMul
end F260
namespace F260
namespace ZModEngine
open PackedWord
noncomputable section
noncomputable def addN (cap a b : Nat) : Nat := (a + b) &&& (cap - 1)

noncomputable def subN (cap a b : Nat) : Nat := (cap + a - b) &&& (cap - 1)

noncomputable def mulN (mask a b : Nat) : Nat := (a * b) &&& mask

noncomputable def findRemAux (ym cm m : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => if (ym + r * cm) % m = 0 then r else findRemAux ym cm m r

noncomputable def unscaleN (cap a m y : Nat) : Nat :=
  if m = 1 then y >>> a
  else
    let ym := y % m
    if ym = 0 then (y / m) >>> a
    else
      let r := findRemAux ym (cap % m) m m
      ((y + r * cap) / m) >>> a

structure ROps (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  sq  : α → α

structure GroupRing (α ι : Type) where
  ops   : ROps α
  fwd   : (ι → Nat) → α
  inv   : α → ι → Nat
  scale2 : Nat  -- 2-adic exponent a
  scaleO : Nat  -- odd factor m (total scale = 2^a * m)

noncomputable def grUnit (cap mask : Nat) : GroupRing Nat Unit where
  ops := { add := addN cap, sub := subN cap, mul := mulN mask, sq := fun a => mulN mask a a }
  fwd f := f ()
  inv x _ := x
  scale2 := 0
  scaleO := 1

noncomputable def liftC2 {α ι : Type} (G : GroupRing α ι) : GroupRing (α × α) (Nat × ι) where
  ops := {
    add := fun x y => (G.ops.add x.1 y.1, G.ops.add x.2 y.2)
    sub := fun x y => (G.ops.sub x.1 y.1, G.ops.sub x.2 y.2)
    mul := fun x y => (G.ops.mul x.1 y.1, G.ops.mul x.2 y.2)
    sq  := fun x => (G.ops.sq x.1, G.ops.sq x.2)
  }
  fwd f :=
    let a := G.fwd (fun j => f (0, j))
    let b := G.fwd (fun j => f (1, j))
    (G.ops.add a b, G.ops.sub a b)
  inv x p := G.inv (if p.1 = 0 then G.ops.add x.1 x.2 else G.ops.sub x.1 x.2) p.2
  scale2 := G.scale2 + 1
  scaleO := G.scaleO

noncomputable def liftC3 {α ι : Type} (G : GroupRing α ι) : GroupRing (α × α × α) (Nat × ι) where
  ops := {
    add := fun x y => (G.ops.add x.1 y.1, G.ops.add x.2.1 y.2.1, G.ops.add x.2.2 y.2.2)
    sub := fun x y => (G.ops.sub x.1 y.1, G.ops.sub x.2.1 y.2.1, G.ops.sub x.2.2 y.2.2)
    mul := fun x y =>
      let xx := G.ops.mul x.2.1 y.2.1
      let yy := G.ops.mul x.2.2 y.2.2
      let s := G.ops.mul (G.ops.add x.2.1 x.2.2) (G.ops.add y.2.1 y.2.2)
      let yy2 := G.ops.add yy yy
      (G.ops.mul x.1 y.1, G.ops.sub xx yy, G.ops.sub (G.ops.sub s xx) yy2)
    sq := fun x =>
      let a := x.2.1
      let b := x.2.2
      let re := G.ops.mul (G.ops.add a b) (G.ops.sub a b)
      let im := G.ops.mul b (G.ops.sub (G.ops.add a a) b)
      (G.ops.sq x.1, re, im)
  }
  fwd f :=
    let a := G.fwd (fun j => f (0, j))
    let b := G.fwd (fun j => f (1, j))
    let c := G.fwd (fun j => f (2, j))
    (G.ops.add (G.ops.add a b) c, G.ops.sub a c, G.ops.sub b c)
  inv x p :=
    let elem :=
      if p.1 = 0 then G.ops.sub (G.ops.add x.1 (G.ops.add x.2.1 x.2.1)) x.2.2
      else if p.1 = 1 then G.ops.sub (G.ops.add x.1 (G.ops.add x.2.2 x.2.2)) x.2.1
      else G.ops.sub (G.ops.sub x.1 x.2.1) x.2.2
    G.inv elem p.2
  scale2 := G.scale2
  scaleO := 3 * G.scaleO

noncomputable def liftC4 {α ι : Type} (G : GroupRing α ι) : GroupRing (α × α × α × α) (Nat × ι) where
  ops := {
    add := fun x y => (G.ops.add x.1 y.1, G.ops.add x.2.1 y.2.1, G.ops.add x.2.2.1 y.2.2.1, G.ops.add x.2.2.2 y.2.2.2)
    sub := fun x y => (G.ops.sub x.1 y.1, G.ops.sub x.2.1 y.2.1, G.ops.sub x.2.2.1 y.2.2.1, G.ops.sub x.2.2.2 y.2.2.2)
    mul := fun x y =>
      let xx := G.ops.mul x.2.2.1 y.2.2.1
      let yy := G.ops.mul x.2.2.2 y.2.2.2
      let s := G.ops.mul (G.ops.add x.2.2.1 x.2.2.2) (G.ops.add y.2.2.1 y.2.2.2)
      (G.ops.mul x.1 y.1, G.ops.mul x.2.1 y.2.1, G.ops.sub xx yy, G.ops.sub (G.ops.sub s xx) yy)
    sq := fun x =>
      let r := G.ops.mul (G.ops.add x.2.2.1 x.2.2.2) (G.ops.sub x.2.2.1 x.2.2.2)
      let xy := G.ops.mul x.2.2.1 x.2.2.2
      (G.ops.sq x.1, G.ops.sq x.2.1, r, G.ops.add xy xy)
  }
  fwd f :=
    let a := G.fwd (fun j => f (0, j))
    let b := G.fwd (fun j => f (1, j))
    let c := G.fwd (fun j => f (2, j))
    let d := G.fwd (fun j => f (3, j))
    let s0 := G.ops.add a c
    let s1 := G.ops.add b d
    (G.ops.add s0 s1, G.ops.sub s0 s1, G.ops.sub a c, G.ops.sub b d)
  inv x p :=
    let elem :=
      if p.1 = 0 then G.ops.add (G.ops.add x.1 x.2.1) (G.ops.add x.2.2.1 x.2.2.1)
      else if p.1 = 1 then G.ops.add (G.ops.sub x.1 x.2.1) (G.ops.add x.2.2.2 x.2.2.2)
      else if p.1 = 2 then G.ops.sub (G.ops.add x.1 x.2.1) (G.ops.add x.2.2.1 x.2.2.1)
      else G.ops.sub (G.ops.sub x.1 x.2.1) (G.ops.add x.2.2.2 x.2.2.2)
    G.inv elem p.2
  scale2 := G.scale2 + 2
  scaleO := G.scaleO

noncomputable def liftI {α ι : Type} (G : GroupRing α ι) : GroupRing (α × α) (Nat × ι) where
  ops := {
    add := fun x y => (G.ops.add x.1 y.1, G.ops.add x.2 y.2)
    sub := fun x y => (G.ops.sub x.1 y.1, G.ops.sub x.2 y.2)
    mul := fun x y =>
      let xx := G.ops.mul x.1 y.1
      let yy := G.ops.mul x.2 y.2
      let s := G.ops.mul (G.ops.add x.1 x.2) (G.ops.add y.1 y.2)
      (G.ops.sub xx yy, G.ops.sub (G.ops.sub s xx) yy)
    sq := fun x =>
      let r := G.ops.mul (G.ops.add x.1 x.2) (G.ops.sub x.1 x.2)
      let xy := G.ops.mul x.1 x.2
      (r, G.ops.add xy xy)
  }
  fwd f := (G.fwd (fun j => f (0, j)), G.fwd (fun j => f (1, j)))
  inv x p := G.inv (if p.1 = 0 then x.1 else x.2) p.2
  scale2 := G.scale2
  scaleO := G.scaleO

noncomputable def packKron (S : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, a :: rest => a <<< (S * i) + packKron S (i + 1) rest

noncomputable def unpackKron (S mask : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | rem + 1, i, p => ((p >>> (S * i)) &&& mask) :: unpackKron S mask rem (i + 1) p

abbrev T3 := Nat × Nat × Nat

abbrev T5 := Nat × Nat × Nat × Nat × Nat

abbrev T7 := Nat × Nat × Nat × Nat × Nat × Nat × Nat

noncomputable def mul2K (cap mask a0 a1 b0 b1 : Nat) : T3 :=
  let p0 := mulN mask a0 b0
  let p2 := mulN mask a1 b1
  let s := mulN mask (addN cap a0 a1) (addN cap b0 b1)
  (p0, subN cap (subN cap s p0) p2, p2)

noncomputable def mul3K (cap mask a0 a1 a2 b0 b1 b2 : Nat) : T5 :=
  let p0 := mulN mask a0 b0
  let p1 := mulN mask a1 b1
  let p2 := mulN mask a2 b2
  let s01 := mulN mask (addN cap a0 a1) (addN cap b0 b1)
  let s02 := mulN mask (addN cap a0 a2) (addN cap b0 b2)
  let s12 := mulN mask (addN cap a1 a2) (addN cap b1 b2)
  (p0,
   subN cap (subN cap s01 p0) p1,
   addN cap (subN cap (subN cap s02 p0) p2) p1,
   subN cap (subN cap s12 p1) p2,
   p2)

noncomputable def mul4K (cap mask a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : T7 :=
  let (l0, l1, l2) := mul2K cap mask a0 a1 b0 b1
  let (h0, h1, h2) := mul2K cap mask a2 a3 b2 b3
  let (m0, m1, m2) := mul2K cap mask (addN cap a0 a2) (addN cap a1 a3) (addN cap b0 b2) (addN cap b1 b3)
  (l0, l1,
   addN cap l2 (subN cap (subN cap m0 l0) h0),
   subN cap (subN cap m1 l1) h1,
   addN cap (subN cap (subN cap m2 l2) h2) h0,
   h1, h2)

noncomputable def mul3List (cap mask : Nat) (a b : List Nat) : List Nat :=
  match a, b with
  | [a0, a1, a2], [b0, b1, b2] =>
    let (r0, r1, r2, r3, r4) := mul3K cap mask a0 a1 a2 b0 b1 b2
    [r0, r1, r2, r3, r4]
  | _, _ => []

noncomputable def mul4List (cap mask : Nat) (a b : List Nat) : List Nat :=
  match a, b with
  | [a0, a1, a2, a3], [b0, b1, b2, b3] =>
    let (r0, r1, r2, r3, r4, r5, r6) := mul4K cap mask a0 a1 a2 a3 b0 b1 b2 b3
    [r0, r1, r2, r3, r4, r5, r6]
  | _, _ => []

noncomputable def mul6KList (cap mask : Nat) (a b : List Nat) : List Nat :=
  match a, b with
  | [a0, a1, a2, a3, a4, a5], [b0, b1, b2, b3, b4, b5] =>
    let (l0, l1, l2, l3, l4) := mul3K cap mask a0 a1 a2 b0 b1 b2
    let (h0, h1, h2, h3, h4) := mul3K cap mask a3 a4 a5 b3 b4 b5
    let (m0, m1, m2, m3, m4) := mul3K cap mask
      (addN cap a0 a3) (addN cap a1 a4) (addN cap a2 a5)
      (addN cap b0 b3) (addN cap b1 b4) (addN cap b2 b5)
    [l0, l1, l2,
     addN cap l3 (subN cap (subN cap m0 l0) h0),
     addN cap l4 (subN cap (subN cap m1 l1) h1),
     subN cap (subN cap m2 l2) h2,
     addN cap (subN cap (subN cap m3 l3) h3) h0,
     addN cap (subN cap (subN cap m4 l4) h4) h1,
     h2, h3, h4]
  | _, _ => []

noncomputable def polyMulPad (m : Nat) (fn : List Nat → List Nat → List Nat) (a b : List Nat) : List Nat :=
  (fn (a ++ [0]) (b ++ [0])).take (2 * m - 1)

noncomputable def polyMulDouble (cap h : Nat) (fn : List Nat → List Nat → List Nat) (a b : List Nat) : List Nat :=
  let aL := a.take h; let aH := a.drop h
  let bL := b.take h; let bH := b.drop h
  let p0 := fn aL bL
  let p2 := fn aH bH
  let p1 := fn (List.zipWith (addN cap) aL aH) (List.zipWith (addN cap) bL bH)
  (List.range (4 * h - 1)).map fun k =>
    let v0 := if k < 2 * h - 1 then p0.getD k 0 else 0
    let vm := if h ≤ k ∧ k < 3 * h - 1 then
                subN cap (subN cap (p1.getD (k - h) 0) (p0.getD (k - h) 0)) (p2.getD (k - h) 0)
              else 0
    let v2 := if 2 * h ≤ k then p2.getD (k - 2 * h) 0 else 0
    addN cap (addN cap v0 vm) v2


noncomputable def mul5KList (cap mask : Nat) (a b : List Nat) : List Nat :=
  match a, b with
  | [a0, a1, a2, a3, a4], [b0, b1, b2, b3, b4] =>
    let (l0, l1, l2, l3, l4) := mul3K cap mask a0 a1 a2 b0 b1 b2
    let (h0, h1, h2) := mul2K cap mask a3 a4 b3 b4
    let (m0, m1, m2, m3, m4) := mul3K cap mask
      (addN cap a0 a3) (addN cap a1 a4) a2
      (addN cap b0 b3) (addN cap b1 b4) b2
    [l0, l1, l2,
     addN cap l3 (subN cap (subN cap m0 l0) h0),
     addN cap l4 (subN cap (subN cap m1 l1) h1),
     subN cap (subN cap m2 l2) h2,
     addN cap (subN cap m3 l3) h0,
     addN cap (subN cap m4 l4) h1,
     h2]
  | _, _ => []

noncomputable def polyMulOdd (cap h : Nat) (fnH fnL : List Nat → List Nat → List Nat) (a b : List Nat) : List Nat :=
  let aL := a.take h; let aH := a.drop h
  let bL := b.take h; let bH := b.drop h
  let p0 := fnH aL bL
  let p2 := fnL aH bH
  let p1 := fnH (List.zipWith (addN cap) aL (aH ++ [0])) (List.zipWith (addN cap) bL (bH ++ [0]))
  (List.range (4 * h - 3)).map fun k =>
    let v0 := if k < 2 * h - 1 then p0.getD k 0 else 0
    let vm := if h ≤ k ∧ k < 3 * h - 2 then
                subN cap (subN cap (p1.getD (k - h) 0) (p0.getD (k - h) 0))
                  (if k - h < 2 * h - 3 then p2.getD (k - h) 0 else 0)
              else 0
    let v2 := if 2 * h ≤ k then p2.getD (k - 2 * h) 0 else 0
    addN cap (addN cap v0 vm) v2

noncomputable def polyMulKron (m S mask : Nat) (a b : List Nat) : List Nat :=
  let cap := mask + 1
  match m with
  | 3 => mul3List cap mask a b
  | 4 => mul4List cap mask a b
  | 5 => mul5KList cap mask a b
  | 6 => mul6KList cap mask a b
  | 10 => polyMulDouble cap 5 (mul5KList cap mask) a b
  | 11 => polyMulOdd cap 6 (mul6KList cap mask) (mul5KList cap mask) a b
  | 12 => polyMulDouble cap 6 (mul6KList cap mask) a b
  | 22 => polyMulDouble cap 11 (polyMulOdd cap 6 (mul6KList cap mask) (mul5KList cap mask)) a b
  | _ => unpackKron S mask (2 * m - 1) 0 (packKron S 0 a * packKron S 0 b)

noncomputable def sq2K (cap mask a0 a1 : Nat) : T3 :=
  let ab := mulN mask a0 a1
  (mulN mask a0 a0, addN cap ab ab, mulN mask a1 a1)

noncomputable def sq3K (cap mask a0 a1 a2 : Nat) : T5 :=
  let p0 := mulN mask a0 a0
  let p1 := mulN mask a1 a1
  let p2 := mulN mask a2 a2
  let d01 := mulN mask a0 a1
  let d02 := mulN mask a0 a2
  let d12 := mulN mask a1 a2
  (p0, addN cap d01 d01, addN cap (addN cap d02 d02) p1, addN cap d12 d12, p2)

noncomputable def sq4K (cap mask a0 a1 a2 a3 : Nat) : T7 :=
  let (l0, l1, l2) := sq2K cap mask a0 a1
  let (h0, h1, h2) := sq2K cap mask a2 a3
  let (m0, m1, m2) := sq2K cap mask (addN cap a0 a2) (addN cap a1 a3)
  (l0, l1,
   addN cap l2 (subN cap (subN cap m0 l0) h0),
   subN cap (subN cap m1 l1) h1,
   addN cap (subN cap (subN cap m2 l2) h2) h0,
   h1, h2)

noncomputable def sq3List (cap mask : Nat) (a : List Nat) : List Nat :=
  match a with
  | [a0, a1, a2] =>
    let (r0, r1, r2, r3, r4) := sq3K cap mask a0 a1 a2
    [r0, r1, r2, r3, r4]
  | _ => []

noncomputable def sq4List (cap mask : Nat) (a : List Nat) : List Nat :=
  match a with
  | [a0, a1, a2, a3] =>
    let (r0, r1, r2, r3, r4, r5, r6) := sq4K cap mask a0 a1 a2 a3
    [r0, r1, r2, r3, r4, r5, r6]
  | _ => []

noncomputable def sq6KList (cap mask : Nat) (a : List Nat) : List Nat :=
  match a with
  | [a0, a1, a2, a3, a4, a5] =>
    let (l0, l1, l2, l3, l4) := sq3K cap mask a0 a1 a2
    let (h0, h1, h2, h3, h4) := sq3K cap mask a3 a4 a5
    let (m0, m1, m2, m3, m4) := sq3K cap mask (addN cap a0 a3) (addN cap a1 a4) (addN cap a2 a5)
    [l0, l1, l2,
     addN cap l3 (subN cap (subN cap m0 l0) h0),
     addN cap l4 (subN cap (subN cap m1 l1) h1),
     subN cap (subN cap m2 l2) h2,
     addN cap (subN cap (subN cap m3 l3) h3) h0,
     addN cap (subN cap (subN cap m4 l4) h4) h1,
     h2, h3, h4]
  | _ => []


noncomputable def sq5KList (cap mask : Nat) (a : List Nat) : List Nat :=
  match a with
  | [a0, a1, a2, a3, a4] =>
    let (l0, l1, l2, l3, l4) := sq3K cap mask a0 a1 a2
    let (h0, h1, h2) := sq2K cap mask a3 a4
    let (m0, m1, m2, m3, m4) := sq3K cap mask (addN cap a0 a3) (addN cap a1 a4) a2
    [l0, l1, l2,
     addN cap l3 (subN cap (subN cap m0 l0) h0),
     addN cap l4 (subN cap (subN cap m1 l1) h1),
     subN cap (subN cap m2 l2) h2,
     addN cap (subN cap m3 l3) h0,
     addN cap (subN cap m4 l4) h1,
     h2]
  | _ => []

noncomputable def polySqDouble (cap h : Nat) (fn : List Nat → List Nat) (a : List Nat) : List Nat :=
  let aL := a.take h; let aH := a.drop h
  let p0 := fn aL
  let p2 := fn aH
  let p1 := fn (List.zipWith (addN cap) aL aH)
  (List.range (4 * h - 1)).map fun k =>
    let v0 := if k < 2 * h - 1 then p0.getD k 0 else 0
    let vm := if h ≤ k ∧ k < 3 * h - 1 then
                subN cap (subN cap (p1.getD (k - h) 0) (p0.getD (k - h) 0)) (p2.getD (k - h) 0)
              else 0
    let v2 := if 2 * h ≤ k then p2.getD (k - 2 * h) 0 else 0
    addN cap (addN cap v0 vm) v2

noncomputable def polySqOdd (cap h : Nat) (fnH fnL : List Nat → List Nat) (a : List Nat) : List Nat :=
  let aL := a.take h; let aH := a.drop h
  let p0 := fnH aL
  let p2 := fnL aH
  let p1 := fnH (List.zipWith (addN cap) aL (aH ++ [0]))
  (List.range (4 * h - 3)).map fun k =>
    let v0 := if k < 2 * h - 1 then p0.getD k 0 else 0
    let vm := if h ≤ k ∧ k < 3 * h - 2 then
                subN cap (subN cap (p1.getD (k - h) 0) (p0.getD (k - h) 0))
                  (if k - h < 2 * h - 3 then p2.getD (k - h) 0 else 0)
              else 0
    let v2 := if 2 * h ≤ k then p2.getD (k - 2 * h) 0 else 0
    addN cap (addN cap v0 vm) v2

noncomputable def polySqKron (m S mask : Nat) (a : List Nat) : List Nat :=
  let cap := mask + 1
  match m with
  | 3 => sq3List cap mask a
  | 4 => sq4List cap mask a
  | 5 => sq5KList cap mask a
  | 6 => sq6KList cap mask a
  | 10 => polySqDouble cap 5 (sq5KList cap mask) a
  | 11 => polySqOdd cap 6 (sq6KList cap mask) (sq5KList cap mask) a
  | 12 => polySqDouble cap 6 (sq6KList cap mask) a
  | 22 => polySqDouble cap 11 (polySqOdd cap 6 (sq6KList cap mask) (sq5KList cap mask)) a
  | _ => polyMulKron m S mask a a

noncomputable def listAddN (cap : Nat) (a b : List Nat) : List Nat := List.zipWith (addN cap) a b

noncomputable def listSubN (cap : Nat) (a b : List Nat) : List Nat := List.zipWith (subN cap) a b

noncomputable def mulDeg1 {α : Type} (ops : ROps α) (p0 p1 q0 q1 : α) : α × α × α :=
  let t0 := ops.mul p0 q0
  let t2 := ops.mul p1 q1
  let ts := ops.mul (ops.add p0 p1) (ops.add q0 q1)
  (t0, ops.sub (ops.sub ts t0) t2, t2)

noncomputable def neg4Mul {α : Type} (ops : ROps α) (a b : α × α × α × α) : α × α × α × α :=
  let u := mulDeg1 ops a.1 a.2.1 b.1 b.2.1
  let v := mulDeg1 ops a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2
  let w := mulDeg1 ops (ops.add a.1 a.2.2.1) (ops.add a.2.1 a.2.2.2) (ops.add b.1 b.2.2.1) (ops.add b.2.1 b.2.2.2)
  let m0 := ops.sub (ops.sub w.1 u.1) v.1
  let m1 := ops.sub (ops.sub w.2.1 u.2.1) v.2.1
  let m2 := ops.sub (ops.sub w.2.2 u.2.2) v.2.2
  (ops.sub (ops.sub u.1 m2) v.1, ops.sub u.2.1 v.2.1, ops.sub (ops.add u.2.2 m0) v.2.2, m1)

noncomputable def neg4Sq {α : Type} (ops : ROps α) (a : α × α × α × α) : α × α × α × α :=
  let a0 := a.1; let a1 := a.2.1; let a2 := a.2.2.1; let a3 := a.2.2.2
  let s02 := ops.add a0 a2
  let s13 := ops.add a1 a3
  let rA := ops.mul s02 (ops.sub a0 a2)
  let p02 := ops.mul a0 a2
  let iA := ops.add p02 p02
  let rB := ops.mul s13 (ops.sub a1 a3)
  let p13 := ops.mul a1 a3
  let iB := ops.add p13 p13
  let ab0 := ops.mul a0 a1
  let ab2 := ops.mul a2 a3
  let abs := ops.mul s02 s13
  let rAB := ops.sub ab0 ab2
  let iAB := ops.sub (ops.sub abs ab0) ab2
  (ops.sub rA iB, ops.add rAB rAB, ops.add iA rB, ops.add iAB iAB)


noncomputable def c4InvElem {α : Type} (ops : ROps α) (x : α × α × α × α) (r : Nat) : α :=
  if r = 0 then ops.add (ops.add x.1 x.2.1) (ops.add x.2.2.1 x.2.2.1)
  else if r = 1 then ops.add (ops.sub x.1 x.2.1) (ops.add x.2.2.2 x.2.2.2)
  else if r = 2 then ops.sub (ops.add x.1 x.2.1) (ops.add x.2.2.1 x.2.2.1)
  else ops.sub (ops.sub x.1 x.2.1) (ops.add x.2.2.2 x.2.2.2)

noncomputable def liftC8 {α ι : Type} (G : GroupRing α ι) : GroupRing ((α × α × α × α) × (α × α × α × α)) (Nat × ι) :=
  let E := liftC4 G
  { ops := {
      add := fun x y => (E.ops.add x.1 y.1,
        (G.ops.add x.2.1 y.2.1, G.ops.add x.2.2.1 y.2.2.1, G.ops.add x.2.2.2.1 y.2.2.2.1, G.ops.add x.2.2.2.2 y.2.2.2.2))
      sub := fun x y => (E.ops.sub x.1 y.1,
        (G.ops.sub x.2.1 y.2.1, G.ops.sub x.2.2.1 y.2.2.1, G.ops.sub x.2.2.2.1 y.2.2.2.1, G.ops.sub x.2.2.2.2 y.2.2.2.2))
      mul := fun x y => (E.ops.mul x.1 y.1, neg4Mul G.ops x.2 y.2)
      sq := fun x => (E.ops.sq x.1, neg4Sq G.ops x.2)
    }
    fwd := fun f =>
      let a0 := G.fwd (fun j => f (0, j)); let a1 := G.fwd (fun j => f (1, j))
      let a2 := G.fwd (fun j => f (2, j)); let a3 := G.fwd (fun j => f (3, j))
      let a4 := G.fwd (fun j => f (4, j)); let a5 := G.fwd (fun j => f (5, j))
      let a6 := G.fwd (fun j => f (6, j)); let a7 := G.fwd (fun j => f (7, j))
      let e0 := G.ops.add a0 a4; let e1 := G.ops.add a1 a5; let e2 := G.ops.add a2 a6; let e3 := G.ops.add a3 a7
      let s0 := G.ops.add e0 e2; let s1 := G.ops.add e1 e3
      ((G.ops.add s0 s1, G.ops.sub s0 s1, G.ops.sub e0 e2, G.ops.sub e1 e3),
       (G.ops.sub a0 a4, G.ops.sub a1 a5, G.ops.sub a2 a6, G.ops.sub a3 a7))
    inv := fun x p =>
      let r := p.1 % 4
      let e := c4InvElem G.ops x.1 r
      let o := if r = 0 then x.2.1 else if r = 1 then x.2.2.1 else if r = 2 then x.2.2.2.1 else x.2.2.2.2
      let o2 := G.ops.add o o
      let o4 := G.ops.add o2 o2
      G.inv (if p.1 < 4 then G.ops.add e o4 else G.ops.sub e o4) p.2
    scale2 := G.scale2 + 3
    scaleO := G.scaleO }

noncomputable def liftNeg4 {α ι : Type} (G : GroupRing α ι) : GroupRing (α × α × α × α) (Nat × ι) where
  ops := {
    add := fun x y => (G.ops.add x.1 y.1, G.ops.add x.2.1 y.2.1, G.ops.add x.2.2.1 y.2.2.1, G.ops.add x.2.2.2 y.2.2.2)
    sub := fun x y => (G.ops.sub x.1 y.1, G.ops.sub x.2.1 y.2.1, G.ops.sub x.2.2.1 y.2.2.1, G.ops.sub x.2.2.2 y.2.2.2)
    mul := fun x y => neg4Mul G.ops x y
    sq  := fun x => neg4Sq G.ops x
  }
  fwd f := (G.fwd (fun j => f (0, j)), G.fwd (fun j => f (1, j)), G.fwd (fun j => f (2, j)), G.fwd (fun j => f (3, j)))
  inv x p := G.inv (if p.1 = 0 then x.1 else if p.1 = 1 then x.2.1 else if p.1 = 2 then x.2.2.1 else x.2.2.2) p.2
  scale2 := G.scale2
  scaleO := G.scaleO

abbrev C9St := (Nat × Nat × Nat) × (List Nat × List Nat)

noncomputable def reduceX3Omega (cap : Nat) (rr ri : List Nat) : List Nat × List Nat :=
  let r0 := rr.getD 0 0; let r1 := rr.getD 1 0; let r2 := rr.getD 2 0
  let r3 := rr.getD 3 0; let r4 := rr.getD 4 0
  let i0 := ri.getD 0 0; let i1 := ri.getD 1 0; let i2 := ri.getD 2 0
  let i3 := ri.getD 3 0; let i4 := ri.getD 4 0
  ([subN cap r0 i3, subN cap r1 i4, r2],
   [subN cap (addN cap i0 r3) i3, subN cap (addN cap i1 r4) i4, i2])

noncomputable def grC9 (N cap mask : Nat) : GroupRing C9St Nat :=
  let S := 2 * N + 2
  { ops := {
      add := fun x y =>
        ((addN cap x.1.1 y.1.1, addN cap x.1.2.1 y.1.2.1, addN cap x.1.2.2 y.1.2.2),
         (listAddN cap x.2.1 y.2.1, listAddN cap x.2.2 y.2.2))
      sub := fun x y =>
        ((subN cap x.1.1 y.1.1, subN cap x.1.2.1 y.1.2.1, subN cap x.1.2.2 y.1.2.2),
         (listSubN cap x.2.1 y.2.1, listSubN cap x.2.2 y.2.2))
      mul := fun x y =>
        let xx := mulN mask x.1.2.1 y.1.2.1
        let yy := mulN mask x.1.2.2 y.1.2.2
        let s := mulN mask (addN cap x.1.2.1 x.1.2.2) (addN cap y.1.2.1 y.1.2.2)
        let c3 := (mulN mask x.1.1 y.1.1, subN cap xx yy, subN cap (subN cap s xx) (addN cap yy yy))
        let u := polyMulKron 3 S mask x.2.1 y.2.1
        let v := polyMulKron 3 S mask x.2.2 y.2.2
        let w := polyMulKron 3 S mask (listAddN cap x.2.1 x.2.2) (listAddN cap y.2.1 y.2.2)
        let rr := listSubN cap u v
        let ri := listSubN cap (listSubN cap w u) (listAddN cap v v)
        (c3, reduceX3Omega cap rr ri)
      sq := fun x =>
        let a := x.1.2.1; let b := x.1.2.2
        let c3 := (mulN mask x.1.1 x.1.1,
                   mulN mask (addN cap a b) (subN cap a b),
                   mulN mask b (subN cap (addN cap a a) b))
        let p := x.2.1; let q := x.2.2
        let rr := polyMulKron 3 S mask (listAddN cap p q) (listSubN cap p q)
        let ri := polyMulKron 3 S mask q (listSubN cap (listAddN cap p p) q)
        (c3, reduceX3Omega cap rr ri)
    }
    fwd f :=
      let s0 := addN cap (addN cap (f 0) (f 3)) (f 6)
      let s1 := addN cap (addN cap (f 1) (f 4)) (f 7)
      let s2 := addN cap (addN cap (f 2) (f 5)) (f 8)
      let c3 := (addN cap (addN cap s0 s1) s2, subN cap s0 s2, subN cap s1 s2)
      let re := [subN cap (f 0) (f 6), subN cap (f 1) (f 7), subN cap (f 2) (f 8)]
      let im := [subN cap (f 3) (f 6), subN cap (f 4) (f 7), subN cap (f 5) (f 8)]
      (c3, (re, im))
    inv x c :=
      let j := c % 3
      let q := c / 3
      let c3j :=
        if j = 0 then subN cap (addN cap x.1.1 (addN cap x.1.2.1 x.1.2.1)) x.1.2.2
        else if j = 1 then subN cap (addN cap x.1.1 (addN cap x.1.2.2 x.1.2.2)) x.1.2.1
        else subN cap (subN cap x.1.1 x.1.2.1) x.1.2.2
      let aj := x.2.1.getD j 0
      let bj := x.2.2.getD j 0
      let tri := fun t => addN cap (addN cap t t) t
      if q = 0 then addN cap c3j (tri (subN cap (addN cap aj aj) bj))
      else if q = 1 then addN cap c3j (tri (subN cap (addN cap bj bj) aj))
      else subN cap c3j (tri (addN cap aj bj))
    scale2 := 0
    scaleO := 9 }

abbrev C16St := (Nat × Nat × Nat × Nat) × List Nat × (List Nat × List Nat)

noncomputable def reduceNeg4 (cap : Nat) (p : List Nat) : List Nat :=
  [subN cap (p.getD 0 0) (p.getD 4 0),
   subN cap (p.getD 1 0) (p.getD 5 0),
   subN cap (p.getD 2 0) (p.getD 6 0),
   p.getD 3 0]

noncomputable def reduceNeg8Pair (cap : Nat) (uv m : List Nat) : List Nat × List Nat :=
  ([subN cap (uv.getD 0 0) (m.getD 4 0),
    subN cap (uv.getD 1 0) (m.getD 5 0),
    subN cap (uv.getD 2 0) (m.getD 6 0),
    uv.getD 3 0],
   [addN cap (uv.getD 4 0) (m.getD 0 0),
    addN cap (uv.getD 5 0) (m.getD 1 0),
    addN cap (uv.getD 6 0) (m.getD 2 0),
    m.getD 3 0])

noncomputable def reduceNeg8 (cap : Nat) (u v w : List Nat) : List Nat × List Nat :=
  let uv := listSubN cap u v
  let m := listSubN cap (listSubN cap w u) v
  ([subN cap (uv.getD 0 0) (m.getD 4 0),
    subN cap (uv.getD 1 0) (m.getD 5 0),
    subN cap (uv.getD 2 0) (m.getD 6 0),
    uv.getD 3 0],
   [addN cap (uv.getD 4 0) (m.getD 0 0),
    addN cap (uv.getD 5 0) (m.getD 1 0),
    addN cap (uv.getD 6 0) (m.getD 2 0),
    m.getD 3 0])

noncomputable def grC16 (N cap mask : Nat) : GroupRing C16St Nat :=
  let S := 2 * N + 2
  { ops := {
      add := fun x y =>
        ((addN cap x.1.1 y.1.1, addN cap x.1.2.1 y.1.2.1,
          addN cap x.1.2.2.1 y.1.2.2.1, addN cap x.1.2.2.2 y.1.2.2.2),
         listAddN cap x.2.1 y.2.1,
         (listAddN cap x.2.2.1 y.2.2.1, listAddN cap x.2.2.2 y.2.2.2))
      sub := fun x y =>
        ((subN cap x.1.1 y.1.1, subN cap x.1.2.1 y.1.2.1,
          subN cap x.1.2.2.1 y.1.2.2.1, subN cap x.1.2.2.2 y.1.2.2.2),
         listSubN cap x.2.1 y.2.1,
         (listSubN cap x.2.2.1 y.2.2.1, listSubN cap x.2.2.2 y.2.2.2))
      mul := fun x y =>
        let xx := mulN mask x.1.2.2.1 y.1.2.2.1
        let yy := mulN mask x.1.2.2.2 y.1.2.2.2
        let s := mulN mask (addN cap x.1.2.2.1 x.1.2.2.2) (addN cap y.1.2.2.1 y.1.2.2.2)
        let c4 := (mulN mask x.1.1 y.1.1, mulN mask x.1.2.1 y.1.2.1,
                   subN cap xx yy, subN cap (subN cap s xx) yy)
        let n4 := reduceNeg4 cap (polyMulKron 4 S mask x.2.1 y.2.1)
        let u := polyMulKron 4 S mask x.2.2.1 y.2.2.1
        let v := polyMulKron 4 S mask x.2.2.2 y.2.2.2
        let w := polyMulKron 4 S mask (listAddN cap x.2.2.1 x.2.2.2) (listAddN cap y.2.2.1 y.2.2.2)
        (c4, n4, reduceNeg8 cap u v w)
      sq := fun x =>
        let r := mulN mask (addN cap x.1.2.2.1 x.1.2.2.2) (subN cap x.1.2.2.1 x.1.2.2.2)
        let xy := mulN mask x.1.2.2.1 x.1.2.2.2
        let c4 := (mulN mask x.1.1 x.1.1, mulN mask x.1.2.1 x.1.2.1, r, addN cap xy xy)
        let n4 := reduceNeg4 cap (polySqKron 4 S mask x.2.1)
        let p := x.2.2.1; let q := x.2.2.2
        let uv := polyMulKron 4 S mask (listAddN cap p q) (listSubN cap p q)
        let pq := polyMulKron 4 S mask p q
        (c4, n4, reduceNeg8Pair cap uv (listAddN cap pq pq))
    }
    fwd f :=
      let e := fun i => addN cap (f i) (f (i + 8))
      let ee := fun i => addN cap (e i) (e (i + 4))
      let s0 := addN cap (ee 0) (ee 2)
      let s1 := addN cap (ee 1) (ee 3)
      let c4 := (addN cap s0 s1, subN cap s0 s1, subN cap (ee 0) (ee 2), subN cap (ee 1) (ee 3))
      let n4 := (List.range 4).map fun i => subN cap (e i) (e (i + 4))
      let o0 := (List.range 4).map fun i => subN cap (f i) (f (i + 8))
      let o1 := (List.range 4).map fun i => subN cap (f (i + 4)) (f (i + 12))
      (c4, n4, (o0, o1))
    inv x c :=
      let j := c % 4
      let q4 := (c / 4) % 2
      let q8 := c / 8
      let c4j :=
        if j = 0 then addN cap (addN cap x.1.1 x.1.2.1) (addN cap x.1.2.2.1 x.1.2.2.1)
        else if j = 1 then addN cap (subN cap x.1.1 x.1.2.1) (addN cap x.1.2.2.2 x.1.2.2.2)
        else if j = 2 then subN cap (addN cap x.1.1 x.1.2.1) (addN cap x.1.2.2.1 x.1.2.2.1)
        else subN cap (subN cap x.1.1 x.1.2.1) (addN cap x.1.2.2.2 x.1.2.2.2)
      let t4 := x.2.1.getD j 0
      let mul4 := fun t => let d := addN cap t t; addN cap d d
      let e8 := if q4 = 0 then addN cap c4j (mul4 t4) else subN cap c4j (mul4 t4)
      let to_ := if q4 = 0 then x.2.2.1.getD j 0 else x.2.2.2.getD j 0
      let mul8 := fun t => let d := mul4 t; addN cap d d
      if q8 = 0 then addN cap e8 (mul8 to_) else subN cap e8 (mul8 to_)
    scale2 := 4
    scaleO := 1 }

noncomputable def sumListN (cap : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => addN cap x (sumListN cap xs)

noncomputable def reducePhi (p cap : Nat) (zs : List Nat) : List Nat :=
  let zp := zs.getD (p - 1) 0
  (List.range (p - 1)).map fun j =>
    let tj := if j + p < 2 * p - 3 then addN cap (zs.getD j 0) (zs.getD (j + p) 0) else zs.getD j 0
    subN cap tj zp

noncomputable def grPrimeCyc (p N cap mask : Nat) : GroupRing (Nat × List Nat) Nat :=
  let S := 2 * N + 5
  { ops := {
      add := fun x y => (addN cap x.1 y.1, listAddN cap x.2 y.2)
      sub := fun x y => (subN cap x.1 y.1, listSubN cap x.2 y.2)
      mul := fun x y => (mulN mask x.1 y.1, reducePhi p cap (polyMulKron (p - 1) S mask x.2 y.2))
      sq  := fun x   => (mulN mask x.1 x.1, reducePhi p cap (polySqKron (p - 1) S mask x.2))
    }
    fwd f :=
      let fp := f (p - 1)
      let r := (List.range (p - 1)).map fun j => subN cap (f j) fp
      let s := (List.range p).foldl (fun acc j => addN cap acc (f j)) 0
      (s, r)
    inv x c :=
      let base := subN cap x.1 (sumListN cap x.2)
      if c + 1 < p then addN cap base ((p * x.2.getD c 0) &&& mask) else base
    scale2 := 0
    scaleO := p }

end
end ZModEngine
end F260
namespace F260
namespace RowSieve
open PackedWord HistSieve CarryFreeMul
noncomputable section
structure ModSpec where
  q : Nat
  phi : Nat
  shMin : Nat
  sh2 : Nat
  sh3 : Nat
  sh4 : Nat
  sh5 : Nat
  sh6 : Nat
  sh7 : Nat
  st0 : Nat
  m1 : Nat
  g1 : Nat
  m2 : Nat
  g2 : Nat
  m3 : Nat
  g3 : Nat
  invQ : Nat
  patQ : Nat
  bitsQ : Nat
  eNum : Nat

noncomputable def elem (sp : ModSpec) (u v w : Nat) : Nat :=
  (sp.g1 ^ u * sp.g2 ^ v * sp.g3 ^ w) % sp.q

noncomputable def elemIdx (sp : ModSpec) (idx : Nat) : Nat :=
  elem sp (idx / (sp.m2 * sp.m3)) ((idx / sp.m3) % sp.m2) (idx % sp.m3)

noncomputable def shOf (sp : ModSpec) : Nat → Nat
  | 1 => sp.shMin
  | 2 => sp.sh2
  | 3 => sp.sh3
  | 4 => sp.sh4
  | 5 => sp.sh5
  | 6 => sp.sh6
  | _ => sp.sh7

noncomputable def origQ (sh : Nat) : Nat := baseOrigin >>> sh

noncomputable def rowLenQ (sh : Nat) : Nat := NROW >>> sh

noncomputable def totalLenQ (sh : Nat) : Nat := 234 * rowLenQ sh

noncomputable def jlo0Const : Nat := 12071936

noncomputable def jhi0Const : Nat := 13279488

noncomputable def jloQ (sh : Nat) : Nat := jlo0Const >>> sh

noncomputable def jhiQ (sh : Nat) : Nat := jhi0Const >>> sh

noncomputable def lenK (sh k : Nat) : Nat := if k = 1 then totalLenQ sh else jhiQ sh - k * origQ sh + 1

noncomputable def spec47 : ModSpec := ⟨47, 46, 2, 3, 3, 3, 4, 4, 4, 32, 1,  1, 2, 46, 23,  2, 91382283, 140737488355329, 6, 455⟩

noncomputable def spec43 : ModSpec := ⟨43, 42, 2, 3, 3, 3, 3, 4, 4, 32, 2, 42, 3,  6,  7,  4, 99882961, 8796093022209, 6, 446⟩

noncomputable def spec41 : ModSpec := ⟨41, 40, 2, 2, 3, 3, 4, 4, 4, 32, 1,  1, 8, 27,  5, 10, 104755300, 2199023255553, 6, 481⟩

noncomputable def spec37 : ModSpec := ⟨37, 36, 2, 2, 2, 3, 4, 4, 4, 32, 1,  1, 4,  6,  9,  7, 116080198, 137438953473, 6, 457⟩

noncomputable def spec31 : ModSpec := ⟨31, 30, 2, 2, 2, 3, 3, 4, 4, 32, 2, 30, 3,  5,  5,  2, 138547333, 2147483649, 5, 429⟩

noncomputable def spec29 : ModSpec := ⟨29, 28, 2, 2, 2, 3, 3, 4, 4, 32, 1,  1, 4, 12,  7,  7, 148102321, 288230376688582657, 5, 428⟩

noncomputable def spec23 : ModSpec := ⟨23, 22, 1, 2, 2, 2, 4, 4, 4, 16, 1,  1, 2, 22, 11,  2, 186737709, 70368752566273, 5, 214⟩

noncomputable def spec19 : ModSpec := ⟨19, 18, 1, 1, 1, 2, 4, 4, 4, 16, 1,  1, 2, 18,  9,  4, 226050911, 274878431233, 5, 239⟩

noncomputable def spec17 : ModSpec := ⟨17, 16, 1, 1, 1, 2, 3, 4, 4, 16, 1,  1, 1,  1, 16,  3, 252645136, 17180000257, 5, 213⟩

noncomputable def spec13 : ModSpec := ⟨13, 12, 1, 1, 1, 1, 3, 4, 4, 16, 1,  1, 4,  5,  3,  3, 330382100, 549822930945, 4, 188⟩

noncomputable def spec11 : ModSpec := ⟨11, 10, 0, 1, 1, 1, 2, 3, 3,  8, 1,  1, 2, 10,  5,  3, 390451573, 8594130945, 4, 198⟩

noncomputable def spec7 : ModSpec := ⟨7, 6, 0, 0, 0, 0, 2, 2, 2,  4, 1,  1, 2,  6,  3,  2, 613566757, 34630287489, 3, 235⟩

noncomputable def allSpecs12 : List ModSpec :=
  [spec47, spec43, spec41, spec37, spec31, spec29, spec23, spec19, spec17, spec13, spec11, spec7]

noncomputable def rowAncList : List (Nat × Nat × Nat) := [
  (35055051049346126337826906, 28, 28),
  (37315907599100336714627380, 30, 30),
  (39722576868721114093278663, 32, 32),
  (42284462970679547086847706, 34, 34),
  (45011576530592146828794383, 37, 37),
  (47914573803957987371759029, 39, 39),
  (51004798315708642575886995, 42, 42),
  (54294325185278365746520931, 44, 44),
  (57796008310395686989473360, 47, 47),
  (61523530593968119315548791, 50, 50),
  (65491457410322616978783265, 54, 54),
  (69715293519722282530125437, 57, 57),
  (74211543653554033445655325, 61, 61),
  (78997777006925165731416265, 65, 65),
  (84092695890675037084936106, 69, 69),
  (89516208811061097162668272, 74, 74),
  (95289508262679726233007034, 78, 78),
  (101435153538599410933005054, 83, 83),
  (107977158881288652084687011, 89, 89),
  (114941087318790271004773945, 95, 95),
  (122354150552809004591525990, 101, 101),
  (130245315289027262164234503, 107, 107),
  (138645416425137063570918850, 114, 114),
  (147587277538872853085157496, 122, 122),
  (157105839146854795673618819, 129, 129),
  (167238295235416773045513291, 138, 138),
  (178024238596916256870545447, 147, 147),
  (189505815539430848341524623, 156, 156),
  (201727890574372985352387671, 166, 166),
  (214738221725543250635450206, 177, 177),
  (228587647144646216352591412, 189, 189),
  (243330283762473008700369838, 201, 201),
  (259023738751984405348174160, 214, 214),
  (275729334629591058279777297, 228, 228),
  (293512348874218986251892725, 242, 242),
  (312442269000477042514668187, 258, 258),
  (332593064082630302745072787, 275, 275),
  (354043473790365199774719635, 292, 292),
  (376877316065759938498218462, 311, 311),
  (401183814643714639078032230, 331, 331),
  (427057947695634406674253247, 353, 353),
  (454600818958698095773800058, 376, 376),
  (483920052800908451936131484, 400, 400),
  (515130214765648899660410608, 426, 426),
  (548353259239033971001505519, 453, 453),
  (583719005989323275126931964, 482, 482),
  (621365647440487124720466720, 513, 513),
  (661440288662106300630276059, 547, 547),
  (704099522185628222772978097, 582, 582),
  (749510039893086539784408282, 619, 619),
  (797849284369252606349334516, 659, 659),
  (849306142262391534835045258, 702, 702),
  (904081682362945043129301694, 747, 747),
  (962389941284199591317876198, 796, 796),
  (1024458759815004091805934626, 847, 847),
  (1090530673212603612365126586, 902, 902),
  (1160863858914427667019302416, 960, 960),
  (1235733145372037502522128698, 1022, 1022),
  (1315431085949272952718958560, 1088, 1088),
  (1400269102080879206826286011, 1158, 1158),
  (1490578700158530668045827288, 1232, 1232),
  (1586712766899260485252740878, 1312, 1312),
  (1689046948257976046189526241, 1397, 1397),
  (1797981117272191052013095464, 1487, 1487),
  (1913940936574609361946588355, 1583, 1583),
  (2037379521679112484834418453, 1685, 1685),
  (2168779211539476859086107386, 1793, 1793),
  (2308653453299317585318178435, 1909, 1909),
  (2457548808597959974890790192, 2032, 2032),
  (2616047089271922707044407061, 2163, 2163),
  (2784767630797312551636914401, 2303, 2303),
  (2964369712356656219712870972, 2452, 2452),
  (3155555132986633078552831580, 2610, 2610),
  (3359070953873061979819089653, 2778, 2778),
  (3575712417508719455456490503, 2957, 2957),
  (3806326055120661893035240102, 3148, 3148),
  (4051812994509391480362869579, 3351, 3351),
  (4313132481225319343930296081, 3567, 3567),
  (4591305626841599430638060208, 3797, 3797),
  (4887419398969790686026938113, 4042, 4042),
  (5202630868609420437190991487, 4303, 4303),
  (5538171731428059699707930543, 4581, 4581),
  (5895353120638910556130159435, 4876, 4876),
  (6275570730282329368791726898, 5191, 5191),
  (6680310268930619714439210093, 5525, 5525),
  (7111153265126565035158899134, 5882, 5882),
  (7569783247240578231644549428, 6261, 6261),
  (8057992321894394307154447987, 6665, 6665),
  (8577688176656639598845153281, 7095, 7095),
  (9130901534373462710912733008, 7552, 7552),
  (9719794088262186082187938572, 8040, 8040),
  (10346666948774529071565020909, 8558, 8558),
  (11013969635235704166766540268, 9110, 9110),
  (11724309647394411484862424184, 9698, 9698),
  (12480462654284771170252701863, 10323, 10323),
  (13285383340213393108146938056, 10989, 10989),
  (14142216950252514125815421885, 11698, 11698),
  (15054311580353468013769957042, 12452, 12452),
  (16025231260104373831091810498, 13255, 13255),
  (17058769879253202467256850655, 14110, 14110),
  (18158966012414412984461463389, 15020, 15020),
  (19330118699887022082064335552, 15989, 15989),
  (20576804246247996227225677898, 17020, 17020),
  (21903894102361835186721757773, 18118, 18118),
  (23316573900680688006852070604, 19287, 19287),
  (24820363718215850306396846704, 20530, 20530),
  (26421139646358644348955120665, 21855, 21855),
  (28125156751835225723736497145, 23264, 23264),
  (29939073518515746513247236924, 24765, 24765),
  (31869977865584775405170120698, 26362, 26362),
  (33925414843739541073622128154, 28062, 28062),
  (36113416117639495340120586008, 29872, 29872),
  (38442531349810508474186150326, 31798, 31798),
  (40921861608636984289672552310, 33849, 33849),
  (43561094930984350225571206170, 36032, 36032),
  (46370544178413642613203885520, 38356, 38356),
  (49361187334912168286389214997, 40830, 40830),
  (52544710403604500816790636696, 43463, 43463),
  (55933553070063641793415762569, 46267, 46267),
  (59540957310652727831957770701, 49251, 49251),
  (63381019135835434856443237901, 52427, 52427),
  (67468743670643189507179157197, 55808, 55808),
  (71820103787527310273584649131, 59408, 59408),
  (76452102520705222261325930996, 63239, 63239),
  (81382839505886159772671139043, 67318, 67318),
  (86631581704991028704330191135, 71659, 71659),
  (92218838692224808565013759955, 76281, 76281),
  (98166442795683458087617654017, 81201, 81201),
  (104497634407650395000798800381, 86438, 86438),
  (111237152796934387358066685812, 92013, 92013),
  (118411332778100040204672832193, 97947, 97947),
  (126048207615327996456737631354, 104264, 104264),
  (134177618563003921961930120167, 110989, 110989),
  (142831331471068506659932071514, 118147, 118147),
  (152043160910766420957749750001, 125767, 125767),
  (161849102305818288780464285837, 133878, 133878),
  (172287472585321103163898565964, 142512, 142512),
  (183399059907981349333125462098, 151704, 151704),
  (195227283042731529897071206399, 161488, 161488),
  (207818361028513314778975019962, 171903, 171903),
  (221221493776176605468247481110, 182990, 182990),
  (235489054318200358900855122571, 194791, 194791),
  (250676793457455132923384887807, 207354, 207354),
  (266844057614676840270292319145, 220728, 220728),
  (284054020725895448856219999457, 234963, 234963),
  (302373931095962870461747039448, 250117, 250117),
  (321875374172765562485015798480, 266249, 266249),
  (342634552268917788925119823582, 283420, 283420),
  (364732582323954135729825963109, 301699, 301699),
  (388255812870533518520085168295, 321157, 321157),
  (413296161443207012938332087216, 341870, 341870),
  (439951473748181600247908222595, 363919, 363919),
  (468325905997543485244459190713, 387390, 387390),
  (498530331901920272712723653515, 412374, 412374),
  (530682775911914674361763654568, 438970, 438970),
  (564908874401210063346888755673, 467281, 467281),
  (601342366593430883439749641160, 497418, 497418),
  (640125617151065288372994447024, 529499, 529499),
  (681410172468477583107975954242, 563649, 563649),
  (725357352842737502108608162138, 600001, 600001),
  (772138882836186708666576812351, 638698, 638698),
  (821937562293897942470362943477, 679890, 679890),
  (874947980638042119117110509100, 723740, 723740),
  (931377277230284143551939125324, 770417, 770417),
  (991445950773340022737002982907, 820104, 820104),
  (1055388720914449451313931228906, 872997, 872997),
  (1123455445417498163149352066638, 929300, 929300),
  (1195912096487660048192240161279, 989235, 989235),
  (1273041800063568790515776555792, 1053035, 1053035),
  (1355145942138075773386543698235, 1120950, 1120950),
  (1442545346430566654660423945014, 1193245, 1193245),
  (1535581528012616781870806509760, 1270203, 1270203),
  (1634618027785554938455393550587, 1352124, 1352124),
  (1740041833024435501388678206255, 1439328, 1439328),
  (1852264889539225451689444664195, 1532157, 1532157),
  (1971725711362008937271184192885, 1630973, 1630973),
  (2098891094250097120555983925171, 1736162, 1736162),
  (2234257939700593949226961719991, 1848134, 1848134),
  (2378355196603794404071289148079, 1967329, 1967329),
  (2531745928122468072214519905137, 2094211, 2094211),
  (2695029511873403762276852421542, 2229276, 2229276),
  (2868843982008472359834332219781, 2373052, 2373052),
  (3053868522346940572752610177778, 2526100, 2526100),
  (3250826120301004261352692034360, 2689020, 2689020),
  (3460486391964813048141105741801, 2862447, 2862447),
  (3683668589406082963616528881648, 3047059, 3047059),
  (3921244801911354456914498428520, 3243577, 3243577),
  (4174143363693831184179261774226, 3452770, 3452770),
  (4443352481379492008640523041836, 3675455, 3675455),
  (4729924095445957025014573084469, 3912501, 3912501),
  (5034977990702763891296193336253, 4164836, 4164836),
  (5359706171874845473776783074141, 4433445, 4433445),
  (5705377521386896331292076741765, 4719377, 4719377),
  (6073342757549021670433524178625, 5023751, 5023751),
  (6465039712517886942822278853792, 5347755, 5347755),
  (6881998950657115973440075815942, 5692656, 5692656),
  (7325849749250802969963659866379, 6059800, 6059800),
  (7798326464939906429942694860478, 6450624, 6450624),
  (8301275310758513505935534315981, 6866653, 6866653),
  (8836661570251391305399564302768, 7309515, 7309515),
  (9406577276862146229173778185402, 7780938, 7780938),
  (10013249388599367464235954921709, 8282765, 8282765),
  (10659048489923440232532765488777, 8816958, 8816958),
  (11346498054856840621942109528585, 9385603, 9385603),
  (12078284307513716775823501723793, 9990922, 9990922),
  (12857266718578990061754640926774, 10635281, 10635281),
  (13686489178752196409379058023228, 11321198, 11321198),
  (14569191892816542440822577191390, 12051353, 12051353),
  (15508824040809509704059079743090, 12828598, 12828598),
  (16509057255768806288930143075358, 13655972, 13655972),
  (17573799970718251020662497433565, 14536706, 14536706),
  (18707212690954749351985224653345, 15474243, 15474243),
  (19913724251313154198754026698326, 16472246, 16472246),
  (21198049121934627454253907369287, 17534615, 17534615),
  (22565205830161168131594850497199, 18665500, 18665500),
  (24020536570540260334583914009562, 19869322, 19869322),
  (25569728079566160369861182108737, 21150783, 21150783),
  (27218833856726328214899430613335, 22514891, 22514891),
  (28974297818682225164995260226470, 23966977, 23966977),
  (30842979479013703162092858562139, 25512714, 25512714),
  (32832180751917384195254289217439, 27158143, 27158143),
  (34949674484595063669422141321602, 28909693, 28909693),
  (37203734829823065474453343429283, 30774208, 30774208),
  (39603169577384023544691121172652, 32758974, 32758974),
  (42157354570696862199475635736027, 34871746, 34871746),
  (44876270343128704830792366522405, 37120780, 37120780),
  (47770541117145895875841661114120, 39514865, 39514865),
  (50851476318694166195032972063984, 42063355, 42063355),
  (54131114769026284512956315649221, 44776208, 44776208),
  (57622271726657721816081923307281, 47664026, 47664026),
  (61338588963267792748546693588242, 50738091, 50738091),
  (65294588069218945930327260224809, 54010417, 54010417),
  (69505727196986678222805910285291, 57493789, 57493789),
  (73988461464226258440067918845363, 61201820, 61201820),
  (78760307252502556365833615555039, 65148999, 64000000)
]

noncomputable def rowAnc (r : Nat) : Nat × Nat × Nat := rowAncList.getD r (0, 0, 0)

noncomputable def nextAnchorPow : Nat → Nat → Nat
  | 0, a => MicroGrid.nextAnchor a
  | d + 1, a => nextAnchorPow d (nextAnchorPow d a)

noncomputable def step127 (a : Nat) : Nat :=
  nextAnchorPow 0 (nextAnchorPow 1 (nextAnchorPow 2 (nextAnchorPow 3
    (nextAnchorPow 4 (nextAnchorPow 5 (nextAnchorPow 6 a))))))

noncomputable def anchor6896 : Nat :=
  nextAnchorPow 4 (nextAnchorPow 5 (nextAnchorPow 6 (nextAnchorPow 7
    (nextAnchorPow 9 (nextAnchorPow 11 (nextAnchorPow 12 (MicroGrid.anchor 0)))))))

noncomputable def checkRowAncPair (cur nxt : Nat × Nat × Nat) : Bool :=
  let a127 := step127 cur.1
  let eLast := ((a127 >>> 49) * (2 * 524288 ^ 2 + 2 * 524288 * 256 + 256 ^ 2)) >>> 70
  decide (MicroGrid.nextAnchor a127 = nxt.1) &&
  decide (eLast = nxt.2.1) &&
  decide (min BCUT nxt.2.1 = nxt.2.2)

noncomputable def checkRowAncChain : List (Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => checkRowAncPair x y && checkRowAncChain (y :: rest)

noncomputable def checkRowAnc : Bool :=
  let a0 := rowAnc 0
  let a234 := rowAnc 234
  let a6895 := nextAnchorPow 0 (nextAnchorPow 1 (nextAnchorPow 2 (nextAnchorPow 3
    (nextAnchorPow 5 (nextAnchorPow 6 (nextAnchorPow 7 (nextAnchorPow 9
      (nextAnchorPow 11 (nextAnchorPow 12 (MicroGrid.anchor 0))))))))))
  let e6895 := ((a6895 >>> 49) * (2 * 524288 ^ 2 + 2 * 524288 * 256 + 256 ^ 2)) >>> 70
  decide (rowAncList.length = 235) &&
  decide (anchor6896 = a0.1) &&
  decide (e6895 = 28) &&
  decide (a0.2.1 = 28) && decide (a0.2.2 = 28) &&
  decide (a234.1 < (1 : Nat) <<< 107) &&
  checkRowAncChain rowAncList

noncomputable def rowBits (r : Nat) : Nat := if r < 196 then 1 else if r < 219 then 2 else 4

noncomputable def rowWmax (r : Nat) : Nat := if r ≤ 211 then 32 else if r ≤ 222 then 64 else 128

noncomputable def allLe128 (a b : Nat) : Bool := ((grd128 + b - a) &&& grd128) == grd128

noncomputable def classGroups (sp : ModSpec) : List (Nat × Nat × Nat × Nat) :=
  let ng := (sp.phi + 3) / 4
  let getA (c : Nat) : Nat := if c < sp.phi then elemIdx sp c else 1
  (List.range ng).map fun g => (getA (4 * g), getA (4 * g + 1), getA (4 * g + 2), getA (4 * g + 3))

noncomputable def sumGroup (liveMasks : List (Nat × Nat)) (a0 a1 a2 a3 : Nat) : Nat :=
  liveMasks.foldl (fun acc p => acc + extract4 p.1 p.2 a0 a1 a2 a3) 0

noncomputable def nibHi3 (S M : Nat) : Nat := repW S M 0x8888

noncomputable def nibBad (S M b : Nat) : Nat :=
  let m := if b = 1 then 0xeeee else if b = 2 then 0xcccc else 0
  repW S M m

noncomputable def foldSafeStep (S M x : Nat) : Option Nat :=
  if (x &&& nibHi3 S (2 * M)) == 0 then
    let fm := repW (2 * S) M 0xffff
    some ((x &&& fm) + ((x >>> S) &&& fm))
  else none

noncomputable def pack4Nib (S M b y : Nat) : Option Nat :=
  if (y &&& nibBad S M b) == 0 then
    if b = 4 then some y
    else if b = 2 then
      let m := repW S M 3
      some ((y &&& m) ||| (((y >>> 4) &&& m) <<< 2) ||| (((y >>> 8) &&& m) <<< 4) ||| (((y >>> 12) &&& m) <<< 6))
    else
      let m := repW S M 1
      some ((y &&& m) ||| (((y >>> 4) &&& m) <<< 1) ||| (((y >>> 8) &&& m) <<< 2) ||| (((y >>> 12) &&& m) <<< 3))
  else none

noncomputable def foldAndPack4 (sh b : Nat) (cm : List (Nat × Nat)) (g : Nat) : Option Nat :=
  match sh with
  | 0 => (pack4Nib 128 NROW b g).map (compactWithMasks 128 (4 * b) 0 cm)
  | 1 => (foldSafeStep 128 (NROW / 2) g).bind fun y1 =>
         (pack4Nib 256 (NROW / 2) b y1).map (compactWithMasks 256 (4 * b) 0 cm)
  | 2 => (foldSafeStep 128 (NROW / 2) g).bind fun y1 =>
         (foldSafeStep 256 (NROW / 4) y1).bind fun y2 =>
         (pack4Nib 512 (NROW / 4) b y2).map (compactWithMasks 512 (4 * b) 0 cm)
  | _ => (foldSafeStep 128 (NROW / 2) g).bind fun y1 =>
         (foldSafeStep 256 (NROW / 4) y1).bind fun y2 =>
         (foldSafeStep 512 (NROW / 8) y2).bind fun y3 =>
         (pack4Nib 1024 (NROW / 8) b y3).map (compactWithMasks 1024 (4 * b) 0 cm)

noncomputable def mapOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: rest =>
    match f a, mapOption f rest with
    | some b, some bs => some (b :: bs)
    | _, _ => none

structure GroupMasks where
  b : Nat
  cm0 : List (Nat × Nat)
  cm1 : List (Nat × Nat)
  cm2 : List (Nat × Nat)
  cm3 : List (Nat × Nat)

noncomputable def mkGroupMasks (b : Nat) : GroupMasks :=
  ⟨b,
   mkCompactMasks 128 (4 * b) NROW 0 15,
   mkCompactMasks 256 (4 * b) (NROW / 2) 0 14,
   mkCompactMasks 512 (4 * b) (NROW / 4) 0 13,
   mkCompactMasks 1024 (4 * b) (NROW / 8) 0 12⟩

noncomputable def getCM (gm : GroupMasks) : Nat → List (Nat × Nat)
  | 0 => gm.cm0
  | 1 => gm.cm1
  | 2 => gm.cm2
  | _ => gm.cm3

noncomputable def extractRowForSpec (gm : GroupMasks) (lives : List (Nat × Nat)) (sp : ModSpec) : Option (List Nat) :=
  let lm := lives.map fun p => (p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)
  let cm := getCM gm sp.shMin
  mapOption (fun (a0, a1, a2, a3) => foldAndPack4 sp.shMin gm.b cm (sumGroup lm a0 a1 a2 a3))
    (classGroups sp)

noncomputable def rowEnds (r : Nat) : Option (Nat × Nat × Nat) :=
  let (a, prevRaw, prev) := rowAnc r
  let blk := block128 7 a
  let vRaw := blk.2
  let pvRaw := ((vRaw <<< 128) % cap128) + prevRaw
  if allLe128 pvRaw vRaw then
    let v := if r = 233 then clampRow vRaw 23438 else vRaw
    let pv := ((v <<< 128) % cap128) + prev
    if allLe128 v (ones128 * BCUT) then
      if allLe128 pv v then
        if allLe128 (v - pv) (ones128 * rowWmax r) then some (v, pv, prev) else none
      else none
    else none
  else none

noncomputable def rowBitsOf (sp : ModSpec) (r : Nat) : Nat := if sp.q ≤ 5 then (if r < 196 then 2 else 4) else rowBits r

noncomputable def selMasks (bb : Nat) (me1 me2 me4 : Nat × List Nat) : Nat × List Nat :=
  if bb = 1 then me1 else if bb = 2 then me2 else me4

noncomputable def specGM (gm gmW : GroupMasks) (sp : ModSpec) : GroupMasks := if sp.q ≤ 5 then gmW else gm

noncomputable def extractOneRowAllN (gm gmW : GroupMasks) (r : Nat) : Option (List (List Nat)) :=
  (rowEnds r).bind fun p =>
    let passes := rowPasses r p.1 p.2.2
    let lives := passes.map fun x => (x.1, liveW9 x.1 x.2)
    mapOption (fun sp => extractRowForSpec (specGM gm gmW sp) lives sp) allSpecs12

noncomputable def mkExpandMasks (S w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | d + 1, G =>
    let h := 1 <<< d
    repW (2 * S * h) G (((1 : Nat) <<< (w * h)) - 1) :: mkExpandMasks S w d (2 * G)

noncomputable def expandWithMasks (S w : Nat) : Nat → List Nat → Nat → Nat
  | 0, _, x => x
  | d + 1, m :: rest, x =>
    let h := 1 <<< d
    let x' := (x &&& m) ||| (((x >>> (w * h)) &&& m) <<< (S * h))
    expandWithMasks S w d rest x'
  | _, [], x => x

noncomputable def unpackClassRow (b w d t slotMask : Nat) (em : List Nat) (rw : Nat) : Nat :=
  expandWithMasks w (4 * b) d em ((rw >>> (t * b)) &&& slotMask)

noncomputable def foldRowWithMasks (w : Nat) : List (Nat × List (Nat × Nat)) → Nat → Nat
  | [], x => x
  | (m, cm) :: rest, x =>
    let y := (x &&& m) + ((x >>> w) &&& m)
    foldRowWithMasks w rest (compactWithMasks (2 * w) w 0 cm y)

noncomputable def mkFoldMasks (w d : Nat) : Nat → List (Nat × List (Nat × Nat))
  | 0 => []
  | dsh + 1 =>
    let half := 1 <<< (d - 1)
    let m := repW (2 * w) half (((1 : Nat) <<< w) - 1)
    let cm := mkCompactMasks (2 * w) w half 0 (d - 1)
    (m, cm) :: mkFoldMasks w (d - 1) dsh

noncomputable def mapClassRows (w d0 sm1 sm2 sm4 : Nat) (em1 em2 em4 : List Nat) (fms : List (Nat × List (Nat × Nat)))
    (sp : ModSpec) (g t : Nat) : Nat → List (List Nat) → List Nat
  | _, [] => []
  | r, rgs :: rest =>
    let rw_ := rgs.getD g 0
    let bb := rowBitsOf sp r
    let me := selMasks bb (sm1, em1) (sm2, em2) (sm4, em4)
    let uw := unpackClassRow bb w d0 t me.1 me.2 rw_
    foldRowWithMasks w fms uw :: mapClassRows w d0 sm1 sm2 sm4 em1 em2 em4 fms sp g t (r + 1) rest

noncomputable def buildAllH1 (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) : List Nat :=
  let d0 := 15 - sp.shMin
  let rlen0 := 1 <<< d0
  let dsh := sh - sp.shMin
  let sm1 := repW 4 rlen0 1; let em1 := mkExpandMasks w 4 d0 1
  let sm2 := repW 8 rlen0 3; let em2 := mkExpandMasks w 8 d0 1
  let sm4 := repW 16 rlen0 15; let em4 := mkExpandMasks w 16 d0 1
  let fms := mkFoldMasks w d0 dsh
  (List.range sp.phi).map fun c =>
    (catTree (w * rowLenQ sh) (mapClassRows w d0 sm1 sm2 sm4 em1 em2 em4 fms sp (c / 4) (c % 4) 0 rows)).2

noncomputable def pack4Fn (b : Nat) (f0 f1 f2 f3 : Nat → Nat) (i : Nat) : Nat :=
  f0 i + 2 ^ b * f1 i + 2 ^ (2 * b) * f2 i + 2 ^ (3 * b) * f3 i

noncomputable def mulPowStep (s : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => mulPowStep (2 * s) k (acc + (acc <<< s))

noncomputable def dblOrShift (s : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => dblOrShift (2 * s) k (x ||| (x >>> s))

noncomputable def compactBlocks : List (Nat × Nat × Nat × Nat × Nat) → Nat → Nat
  | [], x => x
  | (s, k, mulM, shOff, outMask) :: rest, x =>
    let z := if mulM = 0 then dblOrShift s k x else (x * mulM) >>> shOff
    compactBlocks rest (z &&& outMask)

noncomputable def mkCBStep (S w n k : Nat) (useMul : Bool) : Nat × Nat × Nat × Nat × Nat :=
  let δ := S - w
  let K := 1 <<< k
  let m := if useMul then mulPowStep δ k 1 else 0
  let shOff := if useMul then (K - 1) * δ else 0
  let outM := if n = K then ((1 : Nat) <<< (K * w)) - 1 else repW (K * S) (n / K) (((1 : Nat) <<< (K * w)) - 1)
  (δ, k, m, shOff, outM)

noncomputable def mkCB (S w d : Nat) : List (Nat × Bool) → List (Nat × Nat × Nat × Nat × Nat)
  | [] => []
  | (k, useMul) :: rest =>
    mkCBStep S w (1 <<< d) k useMul :: mkCB ((1 <<< k) * S) ((1 <<< k) * w) (d - k) rest

noncomputable def cbSpec (b sh : Nat) : List (Nat × Bool) :=
  if b = 1 then
    match sh with
    | 0 => [(5, true), (5, true), (5, false)]
    | 1 => [(6, true), (6, false), (2, false)]
    | _ => [(7, true), (6, false)]
  else if b = 2 then
    match sh with
    | 0 => [(4, true), (4, true), (4, false), (3, false)]
    | 1 => [(5, true), (5, true), (4, false)]
    | _ => [(6, true), (6, false), (1, false)]
  else
    match sh with
    | 0 => [(3, true), (3, true), (3, true), (3, false), (3, false)]
    | 1 => [(4, true), (4, true), (4, false), (2, false)]
    | _ => [(5, true), (5, true), (3, false)]

noncomputable def pNibV2 (b bad m15 m0f mff y : Nat) : Option Nat :=
  if (y &&& bad) == 0 then
    if b = 4 then some y
    else if b = 2 then
      let y1 := (y ||| (y >>> 2)) &&& m0f
      some ((y1 ||| (y1 >>> 4)) &&& mff)
    else
      let y1 := y ||| (y >>> 3)
      some ((y1 ||| (y1 >>> 6)) &&& m15)
  else none

noncomputable def pop32V2Core (m55 m33 m0f m15 x : Nat) : Nat :=
  let h := x - ((x >>> 1) &&& m55)
  let t := (h &&& m33) + ((h >>> 2) &&& m33)
  let b := (t + (t >>> 4)) &&& m0f
  let b1 := b + (b >>> 8)
  (b1 + (b1 >>> 16)) &&& m15

noncomputable def pack4Core (m p : Nat) : Nat :=
  let q1 := p ||| (p >>> 28)
  (q1 ||| (q1 >>> 56)) &&& m

structure RowMasks where
  m55 : Nat
  m33 : Nat
  m0f : Nat
  m00ff : Nat
  mffff : Nat
  m15 : Nat
  hi0 : Nat
  fm0 : Nat
  hi1 : Nat
  fm1 : Nat
  hi2 : Nat
  fm2 : Nat
  bad0 : Nat
  pk0 : Nat
  bad1 : Nat
  pk1 : Nat
  bad2 : Nat
  pk2 : Nat
  bad3 : Nat
  pk3 : Nat
  gm : GroupMasks
  gmW : GroupMasks
  b : Nat
  m15_32 : Nat
  mffff_128 : Nat
  m7f32 : Nat
  bad32_sh1 : Nat
  bad32_sh2 : Nat
  m15_0 : Nat
  m0f0 : Nat
  mff0 : Nat
  m15_1 : Nat
  m0f1 : Nat
  mff1 : Nat
  m15_2 : Nat
  m0f2 : Nat
  mff2 : Nat
  cb0 : List (Nat × Nat × Nat × Nat × Nat)
  cb1 : List (Nat × Nat × Nat × Nat × Nat)
  cb2 : List (Nat × Nat × Nat × Nat × Nat)

noncomputable def mkRowMasks (b : Nat) : RowMasks :=
  let m := if b = 1 then 1 else if b = 2 then 3 else 0
  ⟨ones32 * 0x55555555, ones32 * 0x33333333, ones32 * 0x0f0f0f0f,
    ones32 * 0x00ff00ff, ones32 * 0x0000ffff, ones128 * 15,
    nibHi3 128 NROW, repW 256 (NROW / 2) 0xffff,
    nibHi3 256 (NROW / 2), repW 512 (NROW / 4) 0xffff,
    nibHi3 512 (NROW / 4), repW 1024 (NROW / 8) 0xffff,
    nibBad 128 NROW b, repW 128 NROW m,
    nibBad 256 (NROW / 2) b, repW 256 (NROW / 2) m,
    nibBad 512 (NROW / 4) b, repW 512 (NROW / 4) m,
    nibBad 1024 (NROW / 8) b, repW 1024 (NROW / 8) m,
    mkGroupMasks b, mkGroupMasks (if b = 1 then 2 else 4),
    b, ones32 * 15, ones128 * 0xffff, ones32 * 0x7fffffff,
    repW 256 (NROW / 2) (2 + (2 <<< 32) + (2 <<< 64) + (2 <<< 96)),
    repW 512 (NROW / 4) (6 + (6 <<< 32) + (6 <<< 64) + (6 <<< 96)),
    ones128 * 15, ones128 * 0x0f0f, ones128 * 0xff,
    repW 256 (NROW / 2) 15, repW 256 (NROW / 2) 0x0f0f, repW 256 (NROW / 2) 0xff,
    repW 512 (NROW / 4) 15, repW 512 (NROW / 4) 0x0f0f, repW 512 (NROW / 4) 0xff,
    mkCB 128 (4 * b) 15 (cbSpec b 0),
    mkCB 256 (4 * b) 14 (cbSpec b 1),
    mkCB 512 (4 * b) 13 (cbSpec b 2)⟩

noncomputable def pop32F (rm : RowMasks) (x : Nat) : Nat :=
  pop32V2Core rm.m55 rm.m33 rm.m0f rm.m15_32 x

noncomputable def extract4F (rm : RowMasks) (l maskQ a0 a1 a2 a3 : Nat) : Nat :=
  let x := (l &&& (maskQ >>> a0)) ||| ((l &&& (maskQ >>> a1)) <<< 32) |||
           ((l &&& (maskQ >>> a2)) <<< 64) ||| ((l &&& (maskQ >>> a3)) <<< 96)
  pack4Core rm.mffff_128 (pop32F rm x)

noncomputable def sumGroupF (rm : RowMasks) (liveMasks : List (Nat × Nat)) (a0 a1 a2 a3 : Nat) : Nat :=
  liveMasks.foldl (fun acc p => acc + extract4F rm p.1 p.2 a0 a1 a2 a3) 0

noncomputable def fStep (S hi fm x : Nat) : Option Nat :=
  if (x &&& hi) == 0 then some ((x &&& fm) + ((x >>> S) &&& fm)) else none

noncomputable def pNib (b bad m y : Nat) : Option Nat :=
  if (y &&& bad) == 0 then
    if b = 4 then some y
    else if b = 2 then
      some ((y &&& m) ||| (((y >>> 4) &&& m) <<< 2) ||| (((y >>> 8) &&& m) <<< 4) ||| (((y >>> 12) &&& m) <<< 6))
    else
      some ((y &&& m) ||| (((y >>> 4) &&& m) <<< 1) ||| (((y >>> 8) &&& m) <<< 2) ||| (((y >>> 12) &&& m) <<< 3))
  else none

noncomputable def fp4Fast (rm : RowMasks) (gm : GroupMasks) (sh g : Nat) : Option Nat :=
  let b := gm.b
  match sh with
  | 0 => (pNib b rm.bad0 rm.pk0 g).map (compactWithMasks 128 (4 * b) 0 gm.cm0)
  | 1 => (fStep 128 rm.hi0 rm.fm0 g).bind fun y1 =>
         (pNib b rm.bad1 rm.pk1 y1).map (compactWithMasks 256 (4 * b) 0 gm.cm1)
  | 2 => (fStep 128 rm.hi0 rm.fm0 g).bind fun y1 =>
         (fStep 256 rm.hi1 rm.fm1 y1).bind fun y2 =>
         (pNib b rm.bad2 rm.pk2 y2).map (compactWithMasks 512 (4 * b) 0 gm.cm2)
  | _ => (fStep 128 rm.hi0 rm.fm0 g).bind fun y1 =>
         (fStep 256 rm.hi1 rm.fm1 y1).bind fun y2 =>
         (fStep 512 rm.hi2 rm.fm2 y2).bind fun y3 =>
         (pNib b rm.bad3 rm.pk3 y3).map (compactWithMasks 1024 (4 * b) 0 gm.cm3)

noncomputable def fp4FastV2 (rm : RowMasks) (sh g : Nat) : Option Nat :=
  match sh with
  | 0 => (pNibV2 rm.b rm.bad0 rm.m15_0 rm.m0f0 rm.mff0 g).map (compactBlocks rm.cb0)
  | 1 => (fStep 128 rm.hi0 rm.fm0 g).bind fun y1 =>
         (pNibV2 rm.b rm.bad1 rm.m15_1 rm.m0f1 rm.mff1 y1).map (compactBlocks rm.cb1)
  | _ => (fStep 128 rm.hi0 rm.fm0 g).bind fun y1 =>
         (fStep 256 rm.hi1 rm.fm1 y1).bind fun y2 =>
         (pNibV2 rm.b rm.bad2 rm.m15_2 rm.m0f2 rm.mff2 y2).map (compactBlocks rm.cb2)

noncomputable def cb1_k8 : List (Nat × Nat × Nat × Nat × Nat) :=
  mkCB 256 32 14 [(3, true), (3, false), (3, false), (3, false), (2, false)]
noncomputable def cb2_k8 : List (Nat × Nat × Nat × Nat × Nat) :=
  mkCB 512 32 13 [(4, true), (4, false), (4, false), (1, false)]
noncomputable def de1_32 : List (Nat × Nat × Nat × Nat × Nat) :=
  mkCB 32 4 14 [(3, true), (3, true), (3, false), (3, false), (2, false)]
noncomputable def de2_32 : List (Nat × Nat × Nat × Nat × Nat) :=
  mkCB 32 4 13 [(3, true), (3, true), (3, false), (3, false), (1, false)]
noncomputable def m32_1 : Nat := repW 256 16384 0xffffffff
noncomputable def m32_2 : Nat := repW 512 8192 0xffffffff
noncomputable def m4_32_14 : Nat := repW 32 16384 15
noncomputable def m4_32_13 : Nat := repW 32 8192 15

noncomputable def toSB1 (m7f sh l maskQ a0 a1 a2 a3 : Nat) : Nat :=
  let x := (l &&& (maskQ >>> a0)) ||| ((l &&& (maskQ >>> a1)) <<< 32) |||
           ((l &&& (maskQ >>> a2)) <<< 64) ||| ((l &&& (maskQ >>> a3)) <<< 96)
  let p := ((x + m7f) >>> 31) &&& ones32
  let s1 := p + (p >>> 128)
  if sh = 1 then s1 else s1 + (s1 >>> 256)

noncomputable def orAll : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| orAll xs

noncomputable def packShift4 : Nat → List Nat → Nat
  | _, [] => 0
  | s, x :: xs => (x <<< s) ||| packShift4 (s + 4) xs

noncomputable def unpackDe (cbDe : List (Nat × Nat × Nat × Nat × Nat)) (m4 big : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | s, k + 1 => compactBlocks cbDe ((big >>> s) &&& m4) :: unpackDe cbDe m4 big (s + 4) k

noncomputable def fusedBatch8 (rm : RowMasks) (sh l maskQ : Nat)
    (grps : List (Nat × Nat × Nat × Nat)) : Option (List Nat) :=
  let ss := grps.map fun (a0, a1, a2, a3) => toSB1 rm.m7f32 sh l maskQ a0 a1 a2 a3
  if sh = 1 then
    if (orAll ss &&& rm.bad32_sh1) == 0 then
      let S := packShift4 0 ss
      let q1 := S ||| (S >>> 31)
      let pk := (q1 ||| (q1 >>> 62)) &&& m32_1
      let big := compactBlocks cb1_k8 pk
      some (unpackDe de1_32 m4_32_14 big 0 grps.length)
    else none
  else
    if (orAll ss &&& rm.bad32_sh2) == 0 then
      let S := packShift4 0 ss
      let q1 := S ||| (S >>> 31)
      let pk := (q1 ||| (q1 >>> 62)) &&& m32_2
      let big := compactBlocks cb2_k8 pk
      some (unpackDe de2_32 m4_32_13 big 0 grps.length)
    else none

noncomputable def fastGrpsB1 (rm : RowMasks) (sh l maskQ : Nat)
    (grps : List (Nat × Nat × Nat × Nat)) : Option (List Nat) :=
  if grps.length ≤ 8 then
    fusedBatch8 rm sh l maskQ grps
  else
    match fusedBatch8 rm sh l maskQ (grps.take 8), fusedBatch8 rm sh l maskQ (grps.drop 8) with
    | some a, some b => some (a ++ b)
    | _, _ => none

noncomputable def extractRowForSpecF (rm : RowMasks) (lives : List (Nat × Nat)) (sp : ModSpec) : Option (List Nat) :=
  if sp.q ≤ 5 then extractRowForSpec rm.gmW lives sp
  else
    let lm := lives.map fun p => (p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)
    match lm with
    | [(l, maskQ)] =>
      if rm.b = 1 ∧ 17 ≤ sp.q ∧ sp.phi ≤ 64 ∧ (sp.shMin = 1 ∨ sp.shMin = 2) then
        fastGrpsB1 rm sp.shMin l maskQ (classGroups sp)
      else if sp.shMin ≤ 2 then
        mapOption (fun (a0, a1, a2, a3) => fp4FastV2 rm sp.shMin (extract4F rm l maskQ a0 a1 a2 a3)) (classGroups sp)
      else
        mapOption (fun (a0, a1, a2, a3) => fp4Fast rm rm.gm sp.shMin (extract4F rm l maskQ a0 a1 a2 a3)) (classGroups sp)
    | _ =>
      mapOption (fun (a0, a1, a2, a3) => fp4Fast rm rm.gm sp.shMin (sumGroupF rm lm a0 a1 a2 a3)) (classGroups sp)

noncomputable def extractOneRowF (rm : RowMasks) (specs : List ModSpec) (r : Nat) : Option (List (List Nat)) :=
  (rowEnds r).bind fun p =>
    let passes := rowPasses r p.1 p.2.2
    let lives := passes.map fun x => (x.1, liveW9 x.1 x.2)
    mapOption (extractRowForSpecF rm lives) specs

noncomputable def spQ0 : List ModSpec := [spec47, spec43, spec41]

noncomputable def spQ1 : List ModSpec := [spec37, spec31, spec29]

noncomputable def spQ2 : List ModSpec := [spec23, spec19, spec17]

noncomputable def spQ3 : List ModSpec := [spec13, spec11, spec7]

noncomputable def spH0 : List ModSpec := [spec47, spec43, spec41, spec37, spec31, spec29, spec23]

noncomputable def spH1 : List ModSpec := [spec19, spec17, spec13, spec11, spec7]

end
end RowSieve
end F260
namespace F260
namespace UBound
open PackedWord HistSieve RowSieve
noncomputable section
noncomputable def ub (sh k : Nat) : Nat :=
  match sh, k with
  | 0, 1 => 5  | 0, 2 => 16 | 0, 3 => 17 | 0, 4 => 17 | 0, 5 => 15 | 0, 6 => 13 | 0, _ => 12
  | 1, 1 => 6  | 1, 2 => 17 | 1, 3 => 18 | 1, 4 => 18 | 1, 5 => 16 | 1, 6 => 14 | 1, _ => 12
  | 2, 1 => 7  | 2, 2 => 18 | 2, 3 => 19 | 2, 4 => 19 | 2, 5 => 17 | 2, 6 => 14 | 2, _ => 12
  | 3, 1 => 8  | 3, 2 => 19 | 3, 3 => 20 | 3, 4 => 20 | 3, 5 => 18 | 3, 6 => 14 | 3, _ => 12
  | _, 1 => 9  | _, 2 => 20 | _, 3 => 21 | _, 4 => 21 | _, 5 => 19 | _, 6 => 15 | _, _ => 12

noncomputable def checkLanesLt (w len b x : Nat) : Bool :=
  if b ≥ w then true
  else
    let hiMask := repW w len ((((1 : Nat) <<< (w - b)) - 1) <<< b)
    (x &&& hiMask) == 0

noncomputable def truncW (w len x : Nat) : Nat :=
  x &&& (((1 : Nat) <<< (w * len)) - 1)

noncomputable def buildU1 (rows9 : List (List Nat)) (sh w : Nat) : Nat :=
  let hs := buildAllH1 spec7 rows9 sh w
  hs.getD 0 0 + hs.getD 1 0 + hs.getD 2 0 + hs.getD 3 0 + hs.getD 4 0 + hs.getD 5 0

noncomputable def expand1872 (x : Nat) : Nat :=
  expandWithMasks 184 20 11 (mkExpandMasks 184 20 11 1) x

noncomputable def mapU1Rows12 (sm1 sm2 sm4 : Nat) (em1 em2 em4 : List Nat) (fms : List (Nat × List (Nat × Nat))) :
    Nat → List (List Nat) → List Nat
  | _, [] => []
  | r, rgs :: rest =>
    let getC (c : Nat) : Nat :=
      let rw_ := rgs.getD (c / 4) 0
      if r < 196 then unpackClassRow 1 20 15 (c % 4) sm1 em1 rw_
      else if r < 219 then unpackClassRow 2 20 15 (c % 4) sm2 em2 rw_
      else unpackClassRow 4 20 15 (c % 4) sm4 em4 rw_
    foldRowWithMasks 20 fms (getC 0 + getC 1 + getC 2 + getC 3 + getC 4 + getC 5) ::
      mapU1Rows12 sm1 sm2 sm4 em1 em2 em4 fms (r + 1) rest

noncomputable def buildU1Coarse12 (rows9 : List (List Nat)) : Nat :=
  let sm1 := repW 4 NROW 1; let em1 := mkExpandMasks 20 4 15 1
  let sm2 := repW 8 NROW 3; let em2 := mkExpandMasks 20 8 15 1
  let sm4 := repW 16 NROW 15; let em4 := mkExpandMasks 20 16 15 1
  let fms := mkFoldMasks 20 15 12
  expand1872 (catTree (20 * 8) (mapU1Rows12 sm1 sm2 sm4 em1 em2 em4 fms 0 rows9)).2

noncomputable def checkCoarse12 (rows9 : List (List Nat)) : Bool :=
  let u1 := buildU1Coarse12 rows9
  let u2 := truncW 184 (lenK 12 2) (u1 * u1)
  let u3 := truncW 184 (lenK 12 3) (u2 * u1)
  let u4 := truncW 184 (lenK 12 4) (u2 * u2)
  let u5 := truncW 184 (lenK 12 5) (u4 * u1)
  let u6 := truncW 184 (lenK 12 6) (u4 * u2)
  let u7 := truncW 184 (lenK 12 7) (u4 * u3)
  checkLanesLt 184 (lenK 12 1) 32 u1 &&
  checkLanesLt 184 (lenK 12 2) 32 u2 &&
  checkLanesLt 184 (lenK 12 3) 32 u3 &&
  checkLanesLt 184 (lenK 12 4) 32 u4 &&
  checkLanesLt 184 (lenK 12 5) 32 u5 &&
  checkLanesLt 184 (lenK 12 6) 32 u6 &&
  checkLanesLt 184 (lenK 12 7) 32 u7

noncomputable def checkShiftU (rows9 : List (List Nat)) (sh w kMax : Nat) : Bool :=
  let u1 := buildU1 rows9 sh w
  if !checkLanesLt w (lenK sh 1) (ub sh 1) u1 then false
  else
    let u2 := truncW w (lenK sh 2) (u1 * u1)
    if !checkLanesLt w (lenK sh 2) (ub sh 2) u2 then false
    else
      let u3 := truncW w (lenK sh 3) (u2 * u1)
      if !checkLanesLt w (lenK sh 3) (ub sh 3) u3 then false
      else
        let u4 := truncW w (lenK sh 4) (u2 * u2)
        if !checkLanesLt w (lenK sh 4) (ub sh 4) u4 then false
        else if kMax ≤ 4 then true
        else
          let u5 := truncW w (lenK sh 5) (u4 * u1)
          if !checkLanesLt w (lenK sh 5) (ub sh 5) u5 then false
          else
            let u6 := truncW w (lenK sh 6) (u4 * u2)
            if !checkLanesLt w (lenK sh 6) (ub sh 6) u6 then false
            else
              let u7 := truncW w (lenK sh 7) (u4 * u3)
              checkLanesLt w (lenK sh 7) (ub sh 7) u7

noncomputable def checkAllU (rows9 : List (List Nat)) : Bool :=
  checkCoarse12 rows9 &&
  checkShiftU rows9 4 35 7 &&
  checkShiftU rows9 3 24 7 &&
  checkShiftU rows9 2 23 7 &&
  checkShiftU rows9 1 22 7 &&
  checkShiftU rows9 0 21 7

end
end UBound
end F260
namespace F260
namespace FastUnpack
open PackedWord HistSieve RowSieve UBound
noncomputable section
noncomputable def expandFast (S w : Nat) : Nat → List Nat → Nat → Nat
  | 0, _, x => x
  | d + 1, m :: rest, x =>
    let h := 1 <<< d
    let lo := x &&& m
    expandFast S w d rest (lo + ((x - lo) <<< ((S - w) * h)))
  | _, [], x => x

noncomputable def foldInPlace (S0 nLanes : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x =>
    let half := nLanes / 2
    let m := repW (2 * S0) half (((1 : Nat) <<< S0) - 1)
    foldInPlace (2 * S0) half k ((x &&& m) + ((x >>> S0) &&& m))

noncomputable def resizeLanes (S1 w d : Nat) (em : List Nat) (cm : List (Nat × Nat)) (x : Nat) : Nat :=
  if S1 = w then x
  else if S1 < w then expandFast w S1 d em x
  else compactWithMasks S1 w 0 cm x

noncomputable def chunksOf {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | f + 1, xs => xs.take k :: chunksOf k f (xs.drop k)

noncomputable def catGroupSlabs (slabPow b rlen0 : Nat) (rows : List (List Nat)) (g : Nat) : List (Nat × Nat) :=
  let k := 1 <<< slabPow
  (chunksOf k 256 rows).map fun sl =>
    (sl.length, (catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2)

noncomputable def catVar (rowBitsOut : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (n, x) :: rest =>
    let (nr, xr) := catVar rowBitsOut rest
    (n + nr, x + (xr <<< (rowBitsOut * n)))

noncomputable def catVarTree (rowBitsOut : Nat) : Nat → List (Nat × Nat) → Nat × Nat
  | _, [] => (0, 0)
  | _, [p] => p
  | 0, ps => catVar rowBitsOut ps
  | fuel + 1, ps =>
    let h := ps.length / 2
    let (nl, xl) := catVarTree rowBitsOut fuel (ps.take h)
    let (nr, xr) := catVarTree rowBitsOut fuel (ps.drop h)
    (nl + nr, xl + (xr <<< (rowBitsOut * nl)))

noncomputable def buildAllH1FastRaw (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) : List Nat :=
  let slabPow := 4
  let k := 1 <<< slabPow
  let d0 := 15 - sp.shMin
  let rlen0 := 1 <<< d0
  let dsh := sh - sp.shMin
  let rlen := rlen0 >>> dsh
  let dOut := d0 + slabPow - dsh
  let nSlabLanes := k * rlen0
  let nOutLanes := 1 <<< dOut
  let r1 := rows.take 196
  let r2 := (rows.drop 196).take 23
  let r3 := rows.drop 219
  let ng := (sp.phi + 3) / 4
  if dsh = 0 then
    let em1 := if 4 < w then mkExpandMasks w 4 dOut 1 else []
    let em2 := if 8 < w then mkExpandMasks w 8 dOut 1 else []
    let em3 := if 16 < w then mkExpandMasks w 16 dOut 1 else []
    let g1 := (List.range ng).map fun g =>
      (catVarTree (w * rlen) 8 ((catGroupSlabs slabPow 1 rlen0 r1 g).map fun p =>
        (p.1, resizeLanes 4 w dOut em1 [] p.2))).2
    let g2 := (List.range ng).map fun g =>
      (catVarTree (w * rlen) 8 ((catGroupSlabs slabPow 2 rlen0 r2 g).map fun p =>
        (p.1, resizeLanes 8 w dOut em2 [] p.2))).2
    let g3 := (List.range ng).map fun g =>
      (catVarTree (w * rlen) 8 ((catGroupSlabs slabPow 4 rlen0 r3 g).map fun p =>
        (p.1, resizeLanes 16 w dOut em3 [] p.2))).2
    let mw1 := repW w (196 * rlen) 1
    let mw2 := repW w (23 * rlen) 3
    let mw3 := repW w (15 * rlen) 15
    (List.range sp.phi).map fun c =>
      let g := c / 4; let t := c % 4
      let e1 := ((g1.getD g 0) >>> t) &&& mw1
      let e2 := ((g2.getD g 0) >>> (2 * t)) &&& mw2
      let e3 := ((g3.getD g 0) >>> (4 * t)) &&& mw3
      e1 + (e2 <<< (w * 196 * rlen)) + (e3 <<< (w * 219 * rlen))
  else if dsh = 1 then
    let g1 := (List.range ng).map (catGroupSlabs slabPow 1 rlen0 r1)
    let g2 := (List.range ng).map (catGroupSlabs slabPow 2 rlen0 r2)
    let g3 := (List.range ng).map (catGroupSlabs slabPow 4 rlen0 r3)
    let pm1 := repW 2 (2 * nSlabLanes) 1
    let pm2 := repW 4 (2 * nSlabLanes) 3
    let pm3 := repW 8 (2 * nSlabLanes) 15
    let em1 := if 8 < w then mkExpandMasks w 8 dOut 1 else []
    let em2 := if 16 < w then mkExpandMasks w 16 dOut 1 else []
    let cm1 := if w < 8 then mkCompactMasks 8 w nOutLanes 0 dOut else []
    let cm2 := if w < 16 then mkCompactMasks 16 w nOutLanes 0 dOut else []
    let cm3 := if w < 32 then mkCompactMasks 32 w nOutLanes 0 dOut else []
    let e1g := (List.range ng).map fun g =>
      (catVarTree (w * rlen) 8 ((g1.getD g []).map fun p =>
        let f0 := foldInPlace 4 nSlabLanes 1 (p.2 &&& pm1)
        let f1 := foldInPlace 4 nSlabLanes 1 ((p.2 >>> 1) &&& pm1)
        (p.1, resizeLanes 8 w dOut em1 cm1 (f0 + (f1 <<< 4))))).2
    let e2g := (List.range ng).map fun g =>
      (catVarTree (w * rlen) 8 ((g2.getD g []).map fun p =>
        let f0 := foldInPlace 8 nSlabLanes 1 (p.2 &&& pm2)
        let f1 := foldInPlace 8 nSlabLanes 1 ((p.2 >>> 2) &&& pm2)
        (p.1, resizeLanes 16 w dOut em2 cm2 (f0 + (f1 <<< 8))))).2
    let e3p := (List.range (2 * ng)).map fun gp =>
      let g := gp / 2; let p0 := gp % 2
      (catVarTree (w * rlen) 8 ((g3.getD g []).map fun p =>
        (p.1, resizeLanes 32 w dOut (if 32 < w then mkExpandMasks w 32 dOut 1 else []) cm3 (foldInPlace 16 nSlabLanes 1 ((p.2 >>> (4 * p0)) &&& pm3))))).2
    let mw1 := repW w (196 * rlen) 3
    let mw2 := repW w (23 * rlen) 15
    let mw3 := repW w (15 * rlen) 255
    (List.range sp.phi).map fun c =>
      let g := c / 4; let t := c % 4; let p0 := t % 2; let hi := t / 2; let gp := 2 * g + p0
      let e1 := ((e1g.getD g 0) >>> (4 * p0 + 2 * hi)) &&& mw1
      let e2 := ((e2g.getD g 0) >>> (8 * p0 + 4 * hi)) &&& mw2
      let e3 := ((e3p.getD gp 0) >>> (8 * hi)) &&& mw3
      e1 + (e2 <<< (w * 196 * rlen)) + (e3 <<< (w * 219 * rlen))
  else
    let g1 := (List.range ng).map (catGroupSlabs slabPow 1 rlen0 r1)
    let g2 := (List.range ng).map (catGroupSlabs slabPow 2 rlen0 r2)
    let g3 := (List.range ng).map (catGroupSlabs slabPow 4 rlen0 r3)
    let sm1 := repW 4 nSlabLanes 1
    let sm2 := repW 8 nSlabLanes 3
    let sm3 := repW 16 nSlabLanes 15
    let S1 := 4 <<< dsh; let S2 := 8 <<< dsh; let S3 := 16 <<< dsh
    let em1 := if S1 < w then mkExpandMasks w S1 dOut 1 else []
    let em2 := if S2 < w then mkExpandMasks w S2 dOut 1 else []
    let em3 := if S3 < w then mkExpandMasks w S3 dOut 1 else []
    let cm1 := if w < S1 then mkCompactMasks S1 w nOutLanes 0 dOut else []
    let cm2 := if w < S2 then mkCompactMasks S2 w nOutLanes 0 dOut else []
    let cm3 := if w < S3 then mkCompactMasks S3 w nOutLanes 0 dOut else []
    (List.range sp.phi).map fun c =>
      let g := c / 4; let t := c % 4
      let e1 := (catVarTree (w * rlen) 8 ((g1.getD g []).map fun p =>
        (p.1, resizeLanes S1 w dOut em1 cm1 (foldInPlace 4 nSlabLanes dsh ((p.2 >>> t) &&& sm1))))).2
      let e2 := (catVarTree (w * rlen) 8 ((g2.getD g []).map fun p =>
        (p.1, resizeLanes S2 w dOut em2 cm2 (foldInPlace 8 nSlabLanes dsh ((p.2 >>> (2 * t)) &&& sm2))))).2
      let e3 := (catVarTree (w * rlen) 8 ((g3.getD g []).map fun p =>
        (p.1, resizeLanes S3 w dOut em3 cm3 (foldInPlace 16 nSlabLanes dsh ((p.2 >>> (4 * t)) &&& sm3))))).2
      e1 + (e2 <<< (w * 196 * rlen)) + (e3 <<< (w * 219 * rlen))

noncomputable def sum6Tier (b nLanes : Nat) (rows : List (List Nat)) : Nat :=
  let m := repW (4 * b) nLanes (((1 : Nat) <<< b) - 1)
  let g0 := (catTree (4 * b * NROW) (rows.map fun rgs => rgs.getD 0 0)).2
  let g1 := (catTree (4 * b * NROW) (rows.map fun rgs => rgs.getD 1 0)).2
  (g0 &&& m) + ((g0 >>> b) &&& m) + ((g0 >>> (2 * b)) &&& m) + ((g0 >>> (3 * b)) &&& m) +
    (g1 &&& m) + ((g1 >>> b) &&& m)

noncomputable def sumChunksMod12 (b : Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let cBits := 4 * b * 4096
    let ch := x &&& (((1 : Nat) <<< cBits) - 1)
    let f := foldInPlace (4 * b) 4096 3 ch
    let s := f % (((1 : Nat) <<< (32 * b)) - 1)
    s + (sumChunksMod12 b (x >>> cBits) n <<< 184)

noncomputable def buildU1_12FastAux (c1 c2 c3 : Nat) (rows9 : List (List Nat)) : Nat :=
  let s1 := sum6Tier 1 (c1 * NROW) (rows9.take c1)
  let s2 := sum6Tier 2 (c2 * NROW) ((rows9.drop c1).take c2)
  let s3 := sum6Tier 4 (c3 * NROW) (rows9.drop (c1 + c2))
  let e1 := sumChunksMod12 1 s1 (c1 * 8)
  let e2 := sumChunksMod12 2 s2 (c2 * 8)
  let e3 := sumChunksMod12 4 s3 (c3 * 8)
  e1 + (e2 <<< (184 * c1 * 8)) + (e3 <<< (184 * (c1 + c2) * 8))

noncomputable def buildU1_12Fast (rows9 : List (List Nat)) : Nat :=
  buildU1_12FastAux 196 23 15 rows9

noncomputable def buildU1ShFast (rows9 : List (List Nat)) (sh w : Nat) : Nat :=
  let S1 := 4 <<< sh; let S2 := 8 <<< sh; let S3 := 16 <<< sh
  let dSlab := 15 - sh
  let em1 := if S1 < w then mkExpandMasks w S1 dSlab 1 else []
  let em2 := if S2 < w then mkExpandMasks w S2 dSlab 1 else []
  let em3 := if S3 < w then mkExpandMasks w S3 dSlab 1 else []
  let cm1 := if w < S1 then mkCompactMasks S1 w (1 <<< dSlab) 0 dSlab else []
  let cm2 := if w < S2 then mkCompactMasks S2 w (1 <<< dSlab) 0 dSlab else []
  let cm3 := if w < S3 then mkCompactMasks S3 w (1 <<< dSlab) 0 dSlab else []
  let rlen := NROW >>> sh
  let e1 := (catVarTree (w * rlen) 8 ((chunksOf 1 256 (rows9.take 196)).map fun sl =>
    (sl.length, resizeLanes S1 w dSlab em1 cm1 (foldInPlace 4 (sl.length * NROW) sh (sum6Tier 1 (sl.length * NROW) sl))))).2
  let e2 := (catVarTree (w * rlen) 8 ((chunksOf 1 256 ((rows9.drop 196).take 23)).map fun sl =>
    (sl.length, resizeLanes S2 w dSlab em2 cm2 (foldInPlace 8 (sl.length * NROW) sh (sum6Tier 2 (sl.length * NROW) sl))))).2
  let e3 := (catVarTree (w * rlen) 8 ((chunksOf 1 256 (rows9.drop 219)).map fun sl =>
    (sl.length, resizeLanes S3 w dSlab em3 cm3 (foldInPlace 16 (sl.length * NROW) sh (sum6Tier 4 (sl.length * NROW) sl))))).2
  e1 + (e2 <<< (w * 196 * rlen)) + (e3 <<< (w * 219 * rlen))

noncomputable def checkU12F (rows9 : List (List Nat)) : Bool :=
  let u1 := buildU1_12Fast rows9
  let u2 := truncW 184 (lenK 12 2) (u1 * u1)
  let u3 := truncW 184 (lenK 12 3) (u2 * u1)
  let u4 := truncW 184 (lenK 12 4) (u2 * u2)
  let u5 := truncW 184 (lenK 12 5) (u4 * u1)
  let u6 := truncW 184 (lenK 12 6) (u4 * u2)
  let u7 := truncW 184 (lenK 12 7) (u4 * u3)
  checkLanesLt 184 (lenK 12 1) 32 u1 &&
  checkLanesLt 184 (lenK 12 2) 32 u2 &&
  checkLanesLt 184 (lenK 12 3) 32 u3 &&
  checkLanesLt 184 (lenK 12 4) 32 u4 &&
  checkLanesLt 184 (lenK 12 5) 32 u5 &&
  checkLanesLt 184 (lenK 12 6) 32 u6 &&
  checkLanesLt 184 (lenK 12 7) 32 u7

noncomputable def checkUShF (rows9 : List (List Nat)) (sh w kMax : Nat) : Bool :=
  let u1 := buildU1ShFast rows9 sh w
  if !checkLanesLt w (lenK sh 1) (ub sh 1) u1 then false
  else
    let u2 := truncW w (lenK sh 2) (u1 * u1)
    if !checkLanesLt w (lenK sh 2) (ub sh 2) u2 then false
    else
      let u3 := truncW w (lenK sh 3) (u2 * u1)
      if !checkLanesLt w (lenK sh 3) (ub sh 3) u3 then false
      else
        let u4 := truncW w (lenK sh 4) (u2 * u2)
        if !checkLanesLt w (lenK sh 4) (ub sh 4) u4 then false
        else if kMax ≤ 4 then true
        else
          let u5 := truncW w (lenK sh 5) (u4 * u1)
          if !checkLanesLt w (lenK sh 5) (ub sh 5) u5 then false
          else
            let u6 := truncW w (lenK sh 6) (u4 * u2)
            if !checkLanesLt w (lenK sh 6) (ub sh 6) u6 then false
            else
              let u7 := truncW w (lenK sh 7) (u4 * u3)
              checkLanesLt w (lenK sh 7) (ub sh 7) u7

noncomputable def buildAllH1Fast (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) : List Nat :=
  if sp.q ≤ 5 then buildAllH1 sp rows sh w else buildAllH1FastRaw sp rows sh w

end
end FastUnpack
end F260
namespace F260
namespace PowerEngine
open PackedWord HistSieve RowSieve ZModEngine UBound FastUnpack
noncomputable section
noncomputable def maskNat (m x : Nat) : Nat := x &&& m

noncomputable def maskList (m : Nat) (xs : List Nat) : List Nat := xs.map (· &&& m)

noncomputable def maskPair {α β : Type} (fa : Nat → α → α) (fb : Nat → β → β) (m : Nat) (p : α × β) : α × β :=
  (fa m p.1, fb m p.2)

structure GRFam (α ι : Type) where
  mkG    : Nat → GroupRing α ι
  maskFn : Nat → α → α
  s2     : Nat
  sO     : Nat

noncomputable def famUnit : GRFam Nat Unit :=
  ⟨fun N => let c := (1 : Nat) <<< N; grUnit c (c - 1), maskNat, 0, 1⟩

noncomputable def famPrimeCyc (p : Nat) : GRFam (Nat × List Nat) Nat :=
  ⟨fun N => let c := (1 : Nat) <<< N; grPrimeCyc p N c (c - 1), maskPair maskNat maskList, 0, p⟩

noncomputable def famC9 : GRFam C9St Nat :=
  ⟨fun N => let c := (1 : Nat) <<< N; grC9 N c (c - 1),
   maskPair (maskPair maskNat (maskPair maskNat maskNat)) (maskPair maskList maskList), 0, 9⟩

noncomputable def famC16 : GRFam C16St Nat :=
  ⟨fun N => let c := (1 : Nat) <<< N; grC16 N c (c - 1),
   maskPair (maskPair maskNat (maskPair maskNat (maskPair maskNat maskNat)))
            (maskPair maskList (maskPair maskList maskList)), 4, 1⟩

noncomputable def famC2 {α ι : Type} (f : GRFam α ι) : GRFam (α × α) (Nat × ι) :=
  ⟨fun N => liftC2 (f.mkG N), maskPair f.maskFn f.maskFn, f.s2 + 1, f.sO⟩

noncomputable def famI {α ι : Type} (f : GRFam α ι) : GRFam (α × α) (Nat × ι) :=
  ⟨fun N => liftI (f.mkG N), maskPair f.maskFn f.maskFn, f.s2, f.sO⟩

noncomputable def famC3 {α ι : Type} (f : GRFam α ι) : GRFam (α × α × α) (Nat × ι) :=
  ⟨fun N => liftC3 (f.mkG N), maskPair f.maskFn (maskPair f.maskFn f.maskFn), f.s2, f.sO * 3⟩

noncomputable def famC4 {α ι : Type} (f : GRFam α ι) : GRFam (α × α × α × α) (Nat × ι) :=
  ⟨fun N => liftC4 (f.mkG N), maskPair f.maskFn (maskPair f.maskFn (maskPair f.maskFn f.maskFn)), f.s2 + 2, f.sO⟩

noncomputable def famNeg4 {α ι : Type} (f : GRFam α ι) : GRFam (α × α × α × α) (Nat × ι) :=
  ⟨fun N => liftNeg4 (f.mkG N), maskPair f.maskFn (maskPair f.maskFn (maskPair f.maskFn f.maskFn)), f.s2, f.sO⟩

noncomputable def famC8 {α ι : Type} (f : GRFam α ι) : GRFam ((α × α × α × α) × (α × α × α × α)) (Nat × ι) :=
  let m4 := maskPair f.maskFn (maskPair f.maskFn (maskPair f.maskFn f.maskFn))
  ⟨fun N => liftC8 (f.mkG N), maskPair m4 m4, f.s2 + 3, f.sO⟩

noncomputable def extractLvl {α ι β : Type} (fam : GRFam α ι) (ofIdx : Nat → ι) (phi sh w k : Nat)
    (onClass : Nat → Nat → Nat → Nat → β) (x : α) : List β :=
  let N := w * lenK sh k + fam.s2
  let G := fam.mkG N
  let cap := (1 : Nat) <<< N
  (List.range phi).map fun c =>
    onClass k sh w (unscaleN cap fam.s2 fam.sO (G.inv x (ofIdx c)))

noncomputable def runChainFam {α ι β : Type} (fam : GRFam α ι) (toIdx : ι → Nat) (ofIdx : Nat → ι) (phi : Nat)
    (sh w : Nat) (ks : List Nat) (h1s : List Nat) (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  let nOf (k : Nat) := w * lenK sh k + fam.s2
  let mOf (k : Nat) := ((1 : Nat) <<< nOf k) - 1
  let fwdAt (k : Nat) :=
    let N := nOf k; let m := ((1 : Nat) <<< N) - 1
    (fam.mkG N).fwd (fun i => (h1s.getD (toIdx i) 0) &&& m)
  let ext (k : Nat) (x : α) := (k, extractLvl fam ofIdx phi sh w k onClass x)
  match ks with
  | [2, 3, 4, 5, 6, 7] =>
    let b1_2 := fwdAt 2
    let b2_2 := (fam.mkG (nOf 2)).ops.sq b1_2
    let r2 := ext 2 b2_2
    let b1_3 := fam.maskFn (mOf 3) b1_2
    let b2_3 := fam.maskFn (mOf 3) b2_2
    let b3_3 := (fam.mkG (nOf 3)).ops.mul b2_3 b1_3
    let r3 := ext 3 b3_3
    let b2_4 := fam.maskFn (mOf 4) b2_3
    let b4_4 := (fam.mkG (nOf 4)).ops.sq b2_4
    let r4 := ext 4 b4_4
    let b4_5 := fam.maskFn (mOf 5) b4_4
    let b5_5 := (fam.mkG (nOf 5)).ops.mul b4_5 (fam.maskFn (mOf 5) b1_3)
    let r5 := ext 5 b5_5
    let b6_6 := (fam.mkG (nOf 6)).ops.mul (fam.maskFn (mOf 6) b4_5) (fam.maskFn (mOf 6) b2_4)
    let r6 := ext 6 b6_6
    let b7_7 := (fam.mkG (nOf 7)).ops.mul (fam.maskFn (mOf 7) b4_5) (fam.maskFn (mOf 7) b3_3)
    [r2, r3, r4, r5, r6, ext 7 b7_7]
  | [2, 3, 4] =>
    let b1_2 := fwdAt 2
    let b2_2 := (fam.mkG (nOf 2)).ops.sq b1_2
    let r2 := ext 2 b2_2
    let b2_3 := fam.maskFn (mOf 3) b2_2
    let b3_3 := (fam.mkG (nOf 3)).ops.mul b2_3 (fam.maskFn (mOf 3) b1_2)
    let b4_4 := (fam.mkG (nOf 4)).ops.sq (fam.maskFn (mOf 4) b2_3)
    [r2, ext 3 b3_3, ext 4 b4_4]
  | [2, 3] =>
    let b1_2 := fwdAt 2
    let b2_2 := (fam.mkG (nOf 2)).ops.sq b1_2
    let r2 := ext 2 b2_2
    let b3_3 := (fam.mkG (nOf 3)).ops.mul (fam.maskFn (mOf 3) b2_2) (fam.maskFn (mOf 3) b1_2)
    [r2, ext 3 b3_3]
  | [3, 4] =>
    let b1_3 := fwdAt 3
    let b2_3 := (fam.mkG (nOf 3)).ops.sq b1_3
    let r3 := ext 3 ((fam.mkG (nOf 3)).ops.mul b2_3 b1_3)
    let b4_4 := (fam.mkG (nOf 4)).ops.sq (fam.maskFn (mOf 4) b2_3)
    [r3, ext 4 b4_4]
  | [4, 5, 6, 7] =>
    let b1_4 := fwdAt 4
    let b2_4 := (fam.mkG (nOf 4)).ops.sq b1_4
    let b4_4 := (fam.mkG (nOf 4)).ops.sq b2_4
    let r4 := ext 4 b4_4
    let b1_5 := fam.maskFn (mOf 5) b1_4
    let b4_5 := fam.maskFn (mOf 5) b4_4
    let b5_5 := (fam.mkG (nOf 5)).ops.mul b4_5 b1_5
    let r5 := ext 5 b5_5
    let b2_6 := fam.maskFn (mOf 6) b2_4
    let b6_6 := (fam.mkG (nOf 6)).ops.mul (fam.maskFn (mOf 6) b4_5) b2_6
    let r6 := ext 6 b6_6
    let b3_7 := (fam.mkG (nOf 7)).ops.mul (fam.maskFn (mOf 7) b2_6) (fam.maskFn (mOf 7) b1_5)
    let b7_7 := (fam.mkG (nOf 7)).ops.mul (fam.maskFn (mOf 7) b4_5) b3_7
    [r4, r5, r6, ext 7 b7_7]
  | [4, 5] =>
    let b1_4 := fwdAt 4
    let b2_4 := (fam.mkG (nOf 4)).ops.sq b1_4
    let b4_4 := (fam.mkG (nOf 4)).ops.sq b2_4
    let r4 := ext 4 b4_4
    let b5_5 := (fam.mkG (nOf 5)).ops.mul (fam.maskFn (mOf 5) b4_4) (fam.maskFn (mOf 5) b1_4)
    [r4, ext 5 b5_5]
  | [4] =>
    let b1_4 := fwdAt 4
    let b2_4 := (fam.mkG (nOf 4)).ops.sq b1_4
    [ext 4 ((fam.mkG (nOf 4)).ops.sq b2_4)]
  | [5, 6, 7] =>
    let b1_5 := fwdAt 5
    let b2_5 := (fam.mkG (nOf 5)).ops.sq b1_5
    let b4_5 := (fam.mkG (nOf 5)).ops.sq b2_5
    let b5_5 := (fam.mkG (nOf 5)).ops.mul b4_5 b1_5
    let r5 := ext 5 b5_5
    let b2_6 := fam.maskFn (mOf 6) b2_5
    let b6_6 := (fam.mkG (nOf 6)).ops.mul (fam.maskFn (mOf 6) b4_5) b2_6
    let r6 := ext 6 b6_6
    let b3_7 := (fam.mkG (nOf 7)).ops.mul (fam.maskFn (mOf 7) b2_6) (fam.maskFn (mOf 7) b1_5)
    let b7_7 := (fam.mkG (nOf 7)).ops.mul (fam.maskFn (mOf 7) b4_5) b3_7
    [r5, r6, ext 7 b7_7]
  | [5] =>
    let b1_5 := fwdAt 5
    let b2_5 := (fam.mkG (nOf 5)).ops.sq b1_5
    let b4_5 := (fam.mkG (nOf 5)).ops.sq b2_5
    [ext 5 ((fam.mkG (nOf 5)).ops.mul b4_5 b1_5)]
  | [6, 7] =>
    let b1_6 := fwdAt 6
    let b2_6 := (fam.mkG (nOf 6)).ops.sq b1_6
    let b3_6 := (fam.mkG (nOf 6)).ops.mul b2_6 b1_6
    let b6_6 := (fam.mkG (nOf 6)).ops.sq b3_6
    let r6 := ext 6 b6_6
    let b7_7 := (fam.mkG (nOf 7)).ops.mul (fam.maskFn (mOf 7) b6_6) (fam.maskFn (mOf 7) b1_6)
    [r6, ext 7 b7_7]
  | [2] =>
    let b1_2 := fwdAt 2
    [ext 2 ((fam.mkG (nOf 2)).ops.sq b1_2)]
  | [3] =>
    let b1_3 := fwdAt 3
    let b2_3 := (fam.mkG (nOf 3)).ops.sq b1_3
    [ext 3 ((fam.mkG (nOf 3)).ops.mul b2_3 b1_3)]
  | _ => []

noncomputable def runModChain {β : Type} (sp : ModSpec) (sh w : Nat) (ks : List Nat) (h1s : List Nat)
    (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  match sp.m1, sp.m2, sp.m3 with
  | 1, 2, 3  => runChainFam (famC2 (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun c => (c / 3, c % 3, ())) sp.phi sh w ks h1s onClass
  | 1, 2, 4  => runChainFam (famC2 (famC4 famUnit)) (fun (v, r, _) => v * 4 + r) (fun c => (c / 4, c % 4, ())) sp.phi sh w ks h1s onClass
  | 2, 2, 3  => runChainFam (famC2 (famC2 (famC3 famUnit))) (fun (u, v, r, _) => (u * 2 + v) * 3 + r) (fun c => (c / 6, (c / 3) % 2, c % 3, ())) sp.phi sh w ks h1s onClass
  | 1, 4, 5  => runChainFam (famC4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun c => (c / 5, c % 5)) sp.phi sh w ks h1s onClass
  | 1, 2, 9  => runChainFam (famC2 famC9) (fun (v, r) => v * 9 + r) (fun c => (c / 9, c % 9)) sp.phi sh w ks h1s onClass
  | 2, 2, 5  => runChainFam (famC2 (famC2 (famPrimeCyc 5))) (fun (u, v, r) => (u * 2 + v) * 5 + r) (fun c => (c / 10, (c / 5) % 2, c % 5)) sp.phi sh w ks h1s onClass
  | 2, 4, 3  => runChainFam (famC2 (famC4 (famC3 famUnit))) (fun (u, v, r, _) => (u * 4 + v) * 3 + r) (fun c => (c / 12, (c / 3) % 4, c % 3, ())) sp.phi sh w ks h1s onClass
  | 2, 3, 7  => runChainFam (famC2 (famC3 (famPrimeCyc 7))) (fun (u, v, r) => (u * 3 + v) * 7 + r) (fun c => (c / 21, (c / 7) % 3, c % 7)) sp.phi sh w ks h1s onClass
  | 1, 2, 16 => runChainFam (famC2 famC16) (fun (v, r) => v * 16 + r) (fun c => (c / 16, c % 16)) sp.phi sh w ks h1s onClass
  | 1, 4, 1  => runChainFam (famC4 famUnit) (fun (r, _) => r) (fun c => (c, ())) sp.phi sh w ks h1s onClass
  | 1, 4, 3  => runChainFam (famC4 (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun c => (c / 3, c % 3, ())) sp.phi sh w ks h1s onClass
  | 1, 4, 7 => runChainFam (famC4 (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun c => (c / 7, c % 7)) sp.phi sh w ks h1s onClass
  | 1, 4, 9 => runChainFam (famC4 famC9) (fun (v, r) => v * 9 + r) (fun c => (c / 9, c % 9)) sp.phi sh w ks h1s onClass
  | 1, 1, 16 => runChainFam famC16 id id sp.phi sh w ks h1s onClass
  | 1, 8, 5 => runChainFam (famC8 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun c => (c / 5, c % 5)) sp.phi sh w ks h1s onClass
  | 2, 1, 1  => runChainFam (famC2 famUnit) (fun (u, _) => u) (fun c => (c, ())) sp.phi sh w ks h1s onClass
  | 1, 2, 5 => runChainFam (famC2 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun c => (c / 5, c % 5)) sp.phi sh w ks h1s onClass
  | 1, 2, 11 => runChainFam (famC2 (famPrimeCyc 11)) (fun (v, r) => v * 11 + r) (fun c => (c / 11, c % 11)) sp.phi sh w ks h1s onClass
  | 1, 2, 23 => runChainFam (famC2 (famPrimeCyc 23)) (fun (v, r) => v * 23 + r) (fun c => (c / 23, c % 23)) sp.phi sh w ks h1s onClass
  | 2, 3, 5  => runChainFam (famC2 (famC3 (famPrimeCyc 5))) (fun (u, v, r) => (u * 3 + v) * 5 + r) (fun c => (c / 15, (c / 5) % 3, c % 5)) sp.phi sh w ks h1s onClass
  | _, _, _  => []

noncomputable def evalModBatch {β : Type} (sp : ModSpec) (rows : List (List Nat))
    (sh w : Nat) (ks : List Nat) (inc1 : Bool)
    (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  let h1s := buildAllH1Fast sp rows sh w
  let rest := runModChain sp sh w ks h1s onClass
  if inc1 then (1, h1s.map (onClass 1 sh w)) :: rest else rest

noncomputable def runHalfFam {α ι : Type} (fam : GRFam α ι) (toSub : ι → Nat) (ofSub : Nat → ι) (half : Nat)
    (sh w : Nat) (ks : List Nat) (isOdd : Bool) (h1s : List Nat) : List (Nat × List Nat) :=
  let nOf (k : Nat) := w * lenK sh k + (fam.s2 + 1)
  let capOf (k : Nat) := (1 : Nat) <<< nOf k
  let mOf (k : Nat) := capOf k - 1
  let fwdAt (k : Nat) :=
    let N := nOf k; let c := capOf k; let m := c - 1
    (fam.mkG N).fwd fun j =>
      let idx := toSub j
      let a := (h1s.getD idx 0) &&& m
      let b := (h1s.getD (half + idx) 0) &&& m
      if isOdd then subN c a b else addN c a b
  let ext (k : Nat) (x : α) :=
    let G := fam.mkG (nOf k)
    (k, (List.range half).map fun j => G.inv x (ofSub j))
  match ks with
  | [2, 3, 4, 5] =>
    let b1_2 := fwdAt 2
    let b2_2 := (fam.mkG (nOf 2)).ops.sq b1_2
    let r2 := ext 2 b2_2
    let b2_3 := fam.maskFn (mOf 3) b2_2
    let b3_3 := (fam.mkG (nOf 3)).ops.mul b2_3 (fam.maskFn (mOf 3) b1_2)
    let r3 := ext 3 b3_3
    let b4_4 := (fam.mkG (nOf 4)).ops.sq (fam.maskFn (mOf 4) b2_3)
    let r4 := ext 4 b4_4
    let b5_5 := (fam.mkG (nOf 5)).ops.mul (fam.maskFn (mOf 5) b4_4) (fam.maskFn (mOf 5) b1_2)
    [r2, r3, r4, ext 5 b5_5]
  | [3, 4, 5] =>
    let b1_3 := fwdAt 3
    let b2_3 := (fam.mkG (nOf 3)).ops.sq b1_3
    let r3 := ext 3 ((fam.mkG (nOf 3)).ops.mul b2_3 b1_3)
    let b4_4 := (fam.mkG (nOf 4)).ops.sq (fam.maskFn (mOf 4) b2_3)
    let r4 := ext 4 b4_4
    let b5_5 := (fam.mkG (nOf 5)).ops.mul (fam.maskFn (mOf 5) b4_4) (fam.maskFn (mOf 5) b1_3)
    [r3, r4, ext 5 b5_5]
  | [2, 3] =>
    let b1_2 := fwdAt 2
    let b2_2 := (fam.mkG (nOf 2)).ops.sq b1_2
    let r2 := ext 2 b2_2
    let b3_3 := (fam.mkG (nOf 3)).ops.mul (fam.maskFn (mOf 3) b2_2) (fam.maskFn (mOf 3) b1_2)
    [r2, ext 3 b3_3]
  | [2, 3, 4] =>
    let b1_2 := fwdAt 2
    let b2_2 := (fam.mkG (nOf 2)).ops.sq b1_2
    let r2 := ext 2 b2_2
    let b2_3 := fam.maskFn (mOf 3) b2_2
    let b3_3 := (fam.mkG (nOf 3)).ops.mul b2_3 (fam.maskFn (mOf 3) b1_2)
    let b4_4 := (fam.mkG (nOf 4)).ops.sq (fam.maskFn (mOf 4) b2_3)
    [r2, ext 3 b3_3, ext 4 b4_4]
  | [3, 4] =>
    let b1_3 := fwdAt 3
    let b2_3 := (fam.mkG (nOf 3)).ops.sq b1_3
    let r3 := ext 3 ((fam.mkG (nOf 3)).ops.mul b2_3 b1_3)
    let b4_4 := (fam.mkG (nOf 4)).ops.sq (fam.maskFn (mOf 4) b2_3)
    [r3, ext 4 b4_4]
  | [4, 5] =>
    let b1_4 := fwdAt 4
    let b2_4 := (fam.mkG (nOf 4)).ops.sq b1_4
    let b4_4 := (fam.mkG (nOf 4)).ops.sq b2_4
    let r4 := ext 4 b4_4
    let b5_5 := (fam.mkG (nOf 5)).ops.mul (fam.maskFn (mOf 5) b4_4) (fam.maskFn (mOf 5) b1_4)
    [r4, ext 5 b5_5]
  | [2] =>
    let b1_2 := fwdAt 2
    [ext 2 ((fam.mkG (nOf 2)).ops.sq b1_2)]
  | [3] =>
    let b1_3 := fwdAt 3
    let b2_3 := (fam.mkG (nOf 3)).ops.sq b1_3
    [ext 3 ((fam.mkG (nOf 3)).ops.mul b2_3 b1_3)]
  | [4] =>
    let b1_4 := fwdAt 4
    let b2_4 := (fam.mkG (nOf 4)).ops.sq b1_4
    [ext 4 ((fam.mkG (nOf 4)).ops.sq b2_4)]
  | [5] =>
    let b1_5 := fwdAt 5
    let b2_5 := (fam.mkG (nOf 5)).ops.sq b1_5
    let b4_5 := (fam.mkG (nOf 5)).ops.sq b2_5
    [ext 5 ((fam.mkG (nOf 5)).ops.mul b4_5 b1_5)]
  | [5, 6, 7] =>
    let b1_5 := fwdAt 5
    let b2_5 := (fam.mkG (nOf 5)).ops.sq b1_5
    let b4_5 := (fam.mkG (nOf 5)).ops.sq b2_5
    let r5 := ext 5 ((fam.mkG (nOf 5)).ops.mul b4_5 b1_5)
    let b2_6 := fam.maskFn (mOf 6) b2_5
    let b6_6 := (fam.mkG (nOf 6)).ops.mul (fam.maskFn (mOf 6) b4_5) b2_6
    let r6 := ext 6 b6_6
    let b7_7 := (fam.mkG (nOf 7)).ops.mul (fam.maskFn (mOf 7) b6_6) (fam.maskFn (mOf 7) b1_5)
    [r5, r6, ext 7 b7_7]
  | _ => []

noncomputable def evalModBatchH1 {β : Type} (sp : ModSpec) (h1s : List Nat)
    (sh w : Nat) (ks : List Nat) (inc1 : Bool)
    (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  let rest := runModChain sp sh w ks h1s onClass
  if inc1 then (1, h1s.map (onClass 1 sh w)) :: rest else rest

noncomputable def unscaleHalf (s2 sO w len : Nat) (isOdd : Bool) (y : Nat) : Nat :=
  let M := w * len + s2
  let cap := (1 : Nat) <<< M
  let mask := cap - 1
  if isOdd then
    let bias := repW w len ((1 : Nat) <<< (w - 1))
    unscaleN cap s2 sO ((y + ((sO * bias) <<< s2)) &&& mask)
  else
    unscaleN cap s2 sO (y &&& mask)

noncomputable def runHalfFamOn {α ι β : Type} (fam : GRFam α ι) (toSub : ι → Nat) (ofSub : Nat → ι)
    (half sh w : Nat) (ks : List Nat) (isOdd : Bool) (h1s : List Nat)
    (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  (runHalfFam fam toSub ofSub half sh w ks isOdd h1s).map fun (k, xs) =>
    let len := lenK sh k
    (k, xs.map fun y => onClass k sh w (unscaleHalf fam.s2 fam.sO w len isOdd y))


noncomputable def hfN {α ι : Type} (fam : GRFam α ι) (sh w k : Nat) : Nat :=
  w * lenK sh k + (fam.s2 + 1)

noncomputable def hfFwd {α ι : Type} (fam : GRFam α ι) (toSub : ι → Nat) (half sh w k : Nat)
    (isOdd : Bool) (h1s : List Nat) : α :=
  let N := hfN fam sh w k; let c := (1 : Nat) <<< N; let m := c - 1
  (fam.mkG N).fwd fun j =>
    let idx := toSub j
    let a := (h1s.getD idx 0) &&& m
    let b := (h1s.getD (half + idx) 0) &&& m
    if isOdd then subN c a b else addN c a b

noncomputable def hfSq {α ι : Type} (fam : GRFam α ι) (sh w k : Nat) (x : α) : α :=
  (fam.mkG (hfN fam sh w k)).ops.sq x

noncomputable def hfMul {α ι : Type} (fam : GRFam α ι) (sh w k : Nat) (x y : α) : α :=
  (fam.mkG (hfN fam sh w k)).ops.mul x y

noncomputable def hfMask {α ι : Type} (fam : GRFam α ι) (sh w k : Nat) (x : α) : α :=
  fam.maskFn (((1 : Nat) <<< hfN fam sh w k) - 1) x

noncomputable def hfFinish {α ι β : Type} (fam : GRFam α ι) (ofSub : Nat → ι) (half sh w k : Nat)
    (isOdd : Bool) (onClass : Nat → Nat → Nat → Nat → β) (x : α) : List β :=
  let G := fam.mkG (hfN fam sh w k)
  let len := lenK sh k
  ((List.range half).map fun j => G.inv x (ofSub j)).map fun y =>
    onClass k sh w (unscaleHalf fam.s2 fam.sO w len isOdd y)

noncomputable def evalModC2HalfOnH1 {β : Type} (sp : ModSpec) (h1s : List Nat)
    (sh w : Nat) (ks : List Nat) (isOdd inc1 : Bool)
    (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  let rest := match sp.m1, sp.m2, sp.m3 with
    | 2, 3, 7  => runHalfFamOn (famC3 (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 21 sh w ks isOdd h1s onClass
    | 1, 2, 9  => runHalfFamOn famC9 id id 9 sh w ks isOdd h1s onClass
    | 1, 2, 16 => runHalfFamOn famC16 id id 16 sh w ks isOdd h1s onClass
    | 2, 4, 3  => runHalfFamOn (famC4 (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun j => (j / 3, j % 3, ())) 12 sh w ks isOdd h1s onClass
    | 2, 2, 5  => runHalfFamOn (famC2 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 10 sh w ks isOdd h1s onClass
    | 2, 2, 3  => runHalfFamOn (famC2 (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun j => (j / 3, j % 3, ())) 6 sh w ks isOdd h1s onClass
    | 1, 2, 4  => runHalfFamOn (famC4 famUnit) (fun (r, _) => r) (fun j => (j, ())) 4 sh w ks isOdd h1s onClass
    | 1, 2, 3  => runHalfFamOn (famC3 famUnit) (fun (r, _) => r) (fun j => (j, ())) 3 sh w ks isOdd h1s onClass
    | 1, 2, 5 => runHalfFamOn (famPrimeCyc 5) id id 5 sh w ks isOdd h1s onClass
    | 1, 2, 11 => runHalfFamOn (famPrimeCyc 11) id id 11 sh w ks isOdd h1s onClass
    | 1, 2, 23 => runHalfFamOn (famPrimeCyc 23) id id 23 sh w ks isOdd h1s onClass
    | 2, 3, 5 => runHalfFamOn (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 15 sh w ks isOdd h1s onClass
    | 2, 1, 1 => runHalfFamOn famUnit (fun _ => 0) (fun _ => ()) 1 sh w ks isOdd h1s onClass
    | 1, 4, 9 => if isOdd then runHalfFamOn (famI famC9) (fun (v, r) => v * 9 + r) (fun j => (j / 9, j % 9)) 18 sh w ks true h1s onClass
                 else runHalfFamOn (famC2 famC9) (fun (v, r) => v * 9 + r) (fun j => (j / 9, j % 9)) 18 sh w ks false h1s onClass
    | 1, 4, 7 => if isOdd then runHalfFamOn (famI (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 14 sh w ks true h1s onClass
                 else runHalfFamOn (famC2 (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 14 sh w ks false h1s onClass
    | 1, 4, 5 => if isOdd then runHalfFamOn (famI (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 10 sh w ks true h1s onClass
                 else runHalfFamOn (famC2 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 10 sh w ks false h1s onClass
    | 1, 4, 3 => if isOdd then runHalfFamOn (famI (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun j => (j / 3, j % 3, ())) 6 sh w ks true h1s onClass
                 else runHalfFamOn (famC2 (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun j => (j / 3, j % 3, ())) 6 sh w ks false h1s onClass
    | 1, 8, 5 => if isOdd then runHalfFamOn (famNeg4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 20 sh w ks true h1s onClass
                 else runHalfFamOn (famC4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 20 sh w ks false h1s onClass
    | _, _, _  => []
  if inc1 then (1, h1s.map (onClass 1 sh w)) :: rest else rest

noncomputable def evalModC2HalfOn {β : Type} (sp : ModSpec) (rows : List (List Nat))
    (sh w : Nat) (ks : List Nat) (isOdd inc1 : Bool)
    (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  evalModC2HalfOnH1 sp (buildAllH1Fast sp rows sh w) sh w ks isOdd inc1 onClass

noncomputable def c23Fwd (sp : ModSpec) (rows : List (List Nat)) (sh w k : Nat) (isOdd : Bool) : Nat × List Nat :=
  let h1s := buildAllH1Fast sp rows sh w
  let N := w * lenK sh k + 1
  let cap := (1 : Nat) <<< N
  let mask := cap - 1
  ((famPrimeCyc 23).mkG N).fwd fun j =>
    let a := (h1s.getD j 0) &&& mask
    let b := (h1s.getD (23 + j) 0) &&& mask
    if isOdd then subN cap a b else addN cap a b

noncomputable def c23MulPart (N part : Nat) (x y : Nat × List Nat) : List Nat :=
  let cap := (1 : Nat) <<< N
  let mask := cap - 1
  let S := 2 * N + 5
  if part = 0 then polyMulKron 11 S mask (x.2.take 11) (y.2.take 11)
  else if part = 1 then polyMulKron 11 S mask (x.2.drop 11) (y.2.drop 11)
  else polyMulKron 11 S mask (listAddN cap (x.2.take 11) (x.2.drop 11)) (listAddN cap (y.2.take 11) (y.2.drop 11))

noncomputable def comb22 (cap : Nat) (p0 p2 p1 : List Nat) : List Nat :=
  (List.range 43).map fun k =>
    let v0 := if k < 21 then p0.getD k 0 else 0
    let vm := if 11 ≤ k ∧ k < 32 then subN cap (subN cap (p1.getD (k - 11) 0) (p0.getD (k - 11) 0)) (p2.getD (k - 11) 0) else 0
    let v2 := if 22 ≤ k then p2.getD (k - 22) 0 else 0
    addN cap (addN cap v0 vm) v2

noncomputable def c23CombMul (N : Nat) (x y : Nat × List Nat) (p0 p2 p1 : List Nat) : Nat × List Nat :=
  let cap := (1 : Nat) <<< N
  let mask := cap - 1
  (mulN mask x.1 y.1, reducePhi 23 cap (comb22 cap p0 p2 p1))

noncomputable def c23Finish {β : Type} (sh w k : Nat) (isOdd : Bool)
    (onClass : Nat → Nat → Nat → Nat → β) (xk : Nat × List Nat) : List β :=
  let N := w * lenK sh k + 1
  ((List.range 23).map fun j => ((famPrimeCyc 23).mkG N).inv xk j).map fun y =>
    onClass k sh w (unscaleHalf 0 23 w (lenK sh k) isOdd y)

noncomputable def c23WrapK2 {β : Type} (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) (isOdd inc1 : Bool)
    (x2 : Nat × List Nat) (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  let rest := [(2, c23Finish sh w 2 isOdd onClass x2)]
  if inc1 then (1, (buildAllH1Fast sp rows sh w).map (onClass 1 sh w)) :: rest else rest

noncomputable def c23WrapK3 {β : Type} (sh w : Nat) (isOdd : Bool)
    (x3 : Nat × List Nat) (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  [(3, c23Finish sh w 3 isOdd onClass x3)]

noncomputable def c11Fwd (sp : ModSpec) (rows : List (List Nat)) (sh w k : Nat) (isOdd : Bool) : Nat × List Nat :=
  let h1s := buildAllH1Fast sp rows sh w
  let N := w * lenK sh k + 1
  let cap := (1 : Nat) <<< N
  let mask := cap - 1
  ((famPrimeCyc 11).mkG N).fwd fun j =>
    let a := (h1s.getD j 0) &&& mask
    let b := (h1s.getD (11 + j) 0) &&& mask
    if isOdd then subN cap a b else addN cap a b

noncomputable def c11MulPart (N part : Nat) (x y : Nat × List Nat) : List Nat :=
  let cap := (1 : Nat) <<< N
  let mask := cap - 1
  let S := 2 * N + 5
  if part = 0 then polyMulKron 5 S mask (x.2.take 5) (y.2.take 5)
  else if part = 1 then polyMulKron 5 S mask (x.2.drop 5) (y.2.drop 5)
  else polyMulKron 5 S mask (listAddN cap (x.2.take 5) (x.2.drop 5)) (listAddN cap (y.2.take 5) (y.2.drop 5))

noncomputable def comb10 (cap : Nat) (p0 p2 p1 : List Nat) : List Nat :=
  (List.range 19).map fun k =>
    let v0 := if k < 9 then p0.getD k 0 else 0
    let vm := if 5 ≤ k ∧ k < 14 then subN cap (subN cap (p1.getD (k - 5) 0) (p0.getD (k - 5) 0)) (p2.getD (k - 5) 0) else 0
    let v2 := if 10 ≤ k then p2.getD (k - 10) 0 else 0
    addN cap (addN cap v0 vm) v2

noncomputable def c11CombMul (N : Nat) (x y : Nat × List Nat) (p0 p2 p1 : List Nat) : Nat × List Nat :=
  let cap := (1 : Nat) <<< N
  let mask := cap - 1
  (mulN mask x.1 y.1, reducePhi 11 cap (comb10 cap p0 p2 p1))

noncomputable def c11Finish {β : Type} (sh w k : Nat) (isOdd : Bool)
    (onClass : Nat → Nat → Nat → Nat → β) (xk : Nat × List Nat) : List β :=
  let N := w * lenK sh k + 1
  ((List.range 11).map fun j => ((famPrimeCyc 11).mkG N).inv xk j).map fun y =>
    onClass k sh w (unscaleHalf 0 11 w (lenK sh k) isOdd y)

noncomputable def c11WrapK2 {β : Type} (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) (isOdd inc1 : Bool)
    (x2 : Nat × List Nat) (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  let rest := [(2, c11Finish sh w 2 isOdd onClass x2)]
  if inc1 then (1, (buildAllH1Fast sp rows sh w).map (onClass 1 sh w)) :: rest else rest

abbrev C43St := (Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat)

noncomputable def c43Fwd (sp : ModSpec) (rows : List (List Nat)) (sh w k : Nat) (isOdd : Bool) : C43St :=
  let h1s := buildAllH1Fast sp rows sh w
  let N := w * lenK sh k + 1
  let cap := (1 : Nat) <<< N
  let mask := cap - 1
  ((famC3 (famPrimeCyc 7)).mkG N).fwd fun (v, r) =>
    let j := v * 7 + r
    let a := (h1s.getD j 0) &&& mask
    let b := (h1s.getD (21 + j) 0) &&& mask
    if isOdd then subN cap a b else addN cap a b

noncomputable def c43SqPart (N part : Nat) (x : C43St) : Nat × List Nat :=
  let G := (famPrimeCyc 7).mkG N
  if part = 0 then G.ops.sq x.1
  else if part = 1 then G.ops.mul (G.ops.add x.2.1 x.2.2) (G.ops.sub x.2.1 x.2.2)
  else G.ops.mul x.2.2 (G.ops.sub (G.ops.add x.2.1 x.2.1) x.2.2)

noncomputable def c43Finish {β : Type} (sh w k : Nat) (isOdd : Bool)
    (onClass : Nat → Nat → Nat → Nat → β) (xk : C43St) : List β :=
  let N := w * lenK sh k + 1
  ((List.range 21).map fun j => ((famC3 (famPrimeCyc 7)).mkG N).inv xk (j / 7, j % 7)).map fun y =>
    onClass k sh w (unscaleHalf 0 21 w (lenK sh k) isOdd y)

noncomputable def c43WrapK2 {β : Type} (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) (isOdd inc1 : Bool)
    (x2 : C43St) (onClass : Nat → Nat → Nat → Nat → β) : List (Nat × List β) :=
  let rest := [(2, c43Finish sh w 2 isOdd onClass x2)]
  if inc1 then (1, (buildAllH1Fast sp rows sh w).map (onClass 1 sh w)) :: rest else rest


noncomputable def c23SqOp (N : Nat) (x : Nat × List Nat) : Nat × List Nat := ((famPrimeCyc 23).mkG N).ops.sq x
noncomputable def c23MulOp (N : Nat) (x y : Nat × List Nat) : Nat × List Nat := ((famPrimeCyc 23).mkG N).ops.mul x y
noncomputable def c23Mask (N : Nat) (x : Nat × List Nat) : Nat × List Nat := (famPrimeCyc 23).maskFn (((1 : Nat) <<< N) - 1) x

noncomputable def c11SqOp (N : Nat) (x : Nat × List Nat) : Nat × List Nat := ((famPrimeCyc 11).mkG N).ops.sq x
noncomputable def c11MulOp (N : Nat) (x y : Nat × List Nat) : Nat × List Nat := ((famPrimeCyc 11).mkG N).ops.mul x y
noncomputable def c11Mask (N : Nat) (x : Nat × List Nat) : Nat × List Nat := (famPrimeCyc 11).maskFn (((1 : Nat) <<< N) - 1) x

noncomputable def c43SqOp (N : Nat) (x : C43St) : C43St := ((famC3 (famPrimeCyc 7)).mkG N).ops.sq x
noncomputable def c43MulOp (N : Nat) (x y : C43St) : C43St := ((famC3 (famPrimeCyc 7)).mkG N).ops.mul x y
noncomputable def c43Mask (N : Nat) (x : C43St) : C43St := (famC3 (famPrimeCyc 7)).maskFn (((1 : Nat) <<< N) - 1) x

noncomputable def c16Fwd (sp : ModSpec) (rows : List (List Nat)) (sh w : Nat) : C16St :=
  let h1s := buildAllH1Fast sp rows sh w
  let N := w * lenK sh 2 + 4
  let m := ((1 : Nat) <<< N) - 1
  (famC16.mkG N).fwd (fun i => (h1s.getD i 0) &&& m)

noncomputable def c16SqOp (N : Nat) (x : C16St) : C16St := (famC16.mkG N).ops.sq x
noncomputable def c16MulOp (N : Nat) (x y : C16St) : C16St := (famC16.mkG N).ops.mul x y
noncomputable def c16Mask (N : Nat) (x : C16St) : C16St := famC16.maskFn (((1 : Nat) <<< N) - 1) x
noncomputable def c16Finish {β : Type} (sh w k : Nat) (onClass : Nat → Nat → Nat → Nat → β) (xk : C16St) : List β :=
  extractLvl famC16 id 16 sh w k onClass xk

end
end PowerEngine
end F260
