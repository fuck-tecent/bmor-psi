import Conjectures.MolsTen.UuTargetKleinFour.Assemble

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero.Eval
open KTen KTen.Front KTen.Front.Carrier KTen.Gate

-- Restore the edge omitted in an anchored carrier, in every lane.
def whole (k e : Nat) : Nat :=
  Nat.lor ((carrier k).getD e 0) (Nat.shiftLeft (rep 144 224) e)

-- A column in canonical row zero selects a whole matching. Choose
-- the leftmost and rightmost columns outside the two top matchings.
def blocked (k a b : Nat) : Nat :=
  Nat.lor (Nat.mul (Iso.target k) (rep 144 224)) (Nat.lor (whole k a) (whole k b))

def mux (w e x y : Nat) : Nat :=
  let mask := Nat.mul (scatter w e) (2^144-1)
  Nat.xor x (Nat.land mask (Nat.xor x y))

def spare (k w : Nat) : List Nat → Nat
  | [] => 0
  | e::es => mux w e (whole k e) (spare k w es)

def lo : List Nat := [1,2,3,4,5]
def hi : List Nat := [5,4,3,2,1]

def pick (w i : Nat) : List Nat → Nat
  | [] => 0
  | e::es => bif w.testBit (144*i+e) then pick w i es else e

def twin (u v b c d : Nat) : Nat :=
  let m := rep 144 224
  Nat.land (Nat.xor m (Nat.land m (Nat.shiftRight u b)))
    (Nat.land (Nat.shiftRight u c) (Nat.shiftRight v d))

def band (x y r s pad a b : Nat) :=
  let q := lineC r s (openSet x 0) (openSet y 0) pad a b
  let u := lineC r s (openSet x 1) (openSet y 1) pad a b
  let v := lineC r s (openSet x 2) (openSet y 2) pad a b
  let z := lineC r s (openSet x 3) (openSet y 3) pad a b
  Nat.lor (Nat.lor q (Nat.shiftLeft u 36))
    (Nat.lor (Nat.shiftLeft v 72) (Nat.shiftLeft z 108))

def cycle (x y r s pad a b c d : Nat) :=
  let q := lineC r s (openSet x 0) (openSet y 0) pad b c
  let u := lineC r s (openSet x 1) (openSet y 1) pad a b
  let v := lineC r s (openSet x 2) (openSet y 2) pad d a
  let z := lineC r s (openSet x 3) (openSet y 3) pad c d
  Nat.lor (Nat.lor q (Nat.shiftLeft u 36))
    (Nat.lor (Nat.shiftLeft v 72) (Nat.shiftLeft z 108))

def word (x y ax k r s a b c d : Nat) : Nat :=
  let w := carrier k
  bif Nat.beq ax 0 then
    let used := blocked k a b
    band x y r s (pads 0) (spare k used lo) (spare k used hi)
  else
    let A := w.getD a 0
    let B := w.getD b 0
    let C := w.getD c 0
    let D := w.getD d 0
    bif Nat.beq ax 1 then cycle x y r s (pads 0) A B C D
    else cycle x y r s (pads 1) C D A B

def valid (ax k a b c d : Nat) : Nat :=
  let w := carrier k
  bif Nat.beq ax 0 then twin (w.getD a 0) (w.getD b 0) b c d
  else decidePairs (w.getD a 0) (w.getD b 0) (w.getD c 0) b c d

def table (x y ax k r s a b c d : Nat) : Nat × Nat :=
  let w := word x y ax k r s a b c d
  (w, Nat.land (valid ax k a b c d) (Nat.shiftRight (swar (rep 36 896) w) 35))

def stored (x y t ax k r s : Nat) : Nat × Nat :=
  strict (canonical r s (slot t 0)) fun a =>
  strict (canonical r s (slot t 1)) fun b =>
  strict (canonical r s (slot t 2)) fun c =>
  strict (canonical r s (slot t 3)) fun d =>
  table x y ax k r s a b c d

def bound0 (i j t ax : Nat) : Nat × Nat :=
  let g := iso i j
  stored (farAxis i) (farAxis j) t ax g.1 g.2.1 g.2.2

def recover (g : Packed) (entries : Mark → Nat) (i : Nat) : Nat :=
  let row := g.2.1
  let col := Quick.revMap g.2.2
  let m := fun h => Nat.shiftRight (Quick.dTable g.1)
    (Nat.mul 18 (codeAt (links g.1 (entries h)) i))
  packD 18 ((List.range 6).map fun x =>
    Quick.fastDraw col (m 0) (m 1) (m 2) (m 3) (Quick.direct row x))

def labels (g : Packed) (t i : Nat) (rev : Bool) : Mark → Nat :=
  let a := label g t 0
  let b := label g t 1
  let w := blocked g.1 a b
  let l := pick w i lo
  let r := pick w i hi
  bif rev then ![a,b,r,l] else ![a,b,l,r]

def colors (g : Packed) (t i : Nat) (rev : Bool) := recover g (labels g t i rev) i

end KZero.Eval

namespace KZero.Close
open KTen KTen.Cl KTen.Front KTen.RunnerS

def s0 (a h : Nat) :=
  bif Nat.beq a 0 then 2 else Nat.mod (Nat.sub (bif Nat.beq a 1 then 5 else 7) h) 4

def s1 (a h : Nat) :=
  bif Nat.beq a 0 then 3 else Nat.mod (Nat.sub (bif Nat.beq a 1 then 6 else 4) h) 4

def topsAt0 (t : Packed) (h : Nat) : List Nat :=
  [armBits 0 (Nat.mod h 2) (Cl.tops t.1 h), armBits 1 h (Cl.tops t.2.1 h),
   armBits 2 h (Cl.tops t.2.2 h)]

def midsAt0 (w : Hs) (h : Nat) : List Nat :=
  let z := hAt w h
  [armBits 0 (s0 0 h) z.1.1, armBits 1 (s0 1 h) z.2.1.1, armBits 2 (s0 2 h) z.2.2.1,
   armBits 0 (s1 0 h) z.1.2, armBits 1 (s1 1 h) z.2.1.2, armBits 2 (s1 2 h) z.2.2.2]

def line0 (t c : Packed) (w : Hs) (h v : Nat) : Bool :=
  (topsAt0 t (Nat.mod (h+2) 4)).any fun a =>
    clear v a &&
    ((midsAt0 w (Nat.mod h 2)).any fun b =>
      let x := Nat.lor v a
      clear x b &&
      ((midsAt0 w (Nat.mod h 2 + 2)).any fun d =>
        let y := Nat.lor x b
        clear y d &&
        fill (core t c w) (Nat.lor y d) [0,1,2,3,4,5,6,7,8,9,10,11]))

def extra (l : Nat → Nat → Bool) (a b : Nat) :=
  l 0 (seed a 2 1) && (l 1 (seed a 3 2) && (l 2 (seed a 0 3) && (l 3 (seed a 1 0) &&
    l 0 (seed b 1 2))))

def down0 (t c : Packed) (w : Hs) : Bool :=
  let l := line0 t c w
  l 0 (seed 1 3 3) && (l 1 (seed 0 0 0) && (l 2 (seed 1 1 1) && (l 3 (seed 0 2 2) &&
    (extra l 2 3 || extra l 3 2))))

def chart0 (f t c : Packed) (a : Ax) (h v : Nat) : List Pair :=
  let B := coord f (a+1)
  let D := coord f (a+2)
  let U := tmask (coord t a)
  let C := coord c a
  (List.range 4).filterMap fun q =>
    let qr := quadCell (dir a) v q
    let qs := quadCell (dir a) v (Nat.mod (q+2) 4)
    let x := box B D h qr
    let y := box B D h qs
    bif Nat.beq (colorAt C x) (s0 a.val h) && Nat.beq (colorAt C y) (s1 a.val h) &&
        !U.testBit (3*x) && !U.testBit (3*y) then some (x,y) else none

def menu0 (f t c rel : Packed) (h : Nat) : List Tri :=
  let X := rowBits rel.1 h
  let Y := rowBits rel.2.1 h
  let Z := rowBits rel.2.2 h
  (scan 36 X).flatMap fun p => KTen.Batch.forceN p fun p =>
    let i := Nat.div p 6
    let j := Nat.mod p 6
    ((scan 6 (sext Y j)).filter fun k => Z.testBit (6*i+k)).flatMap (fun k => KTen.Batch.forceN k fun k =>
      let q := 6*j+k
      let r := 6*i+k
      (chart0 f t c 0 h p).flatMap fun a =>
        (chart0 f t c 1 h q).flatMap fun b =>
          (chart0 f t c 2 h r).map fun d => (a,b,d))

def walk0 (f t c rel : Packed) (g : Hs → Bool) : Bool :=
  let W := menu0 f t c rel
  (W 0).any fun a =>
    (W 1).any fun b =>
      let x := triMask a
      let y := triMask b
      clear x y &&
      ((W 2).any fun d =>
        let z := triMask d
        clear (Nat.lor x y) z &&
        ((W 3).any fun e =>
          clear (Nat.lor (Nat.lor x y) z) (triMask e) && g (a,b,d,e)))

def close0 (f t c rel : Packed) : Bool :=
  !(walk0 f t c rel (down0 t c))

end KZero.Close

namespace KZero.Eval
open KTen KTen.Front

open KTen.Cl KTen.RunnerS
open KTen.Batch (forceN)

-- Test disjointness of the four pairs on the repeated axis before
-- reconstructing any of the three full colourings.
def diag (g : Packed) (w b d h v q : Nat) (acc : List Nat) : List Nat :=
  let edge := fun j => box b d h (quadCell 0 v j)
  let e := edge q
  bif w.testBit (canonical g.2.1 g.2.2 e) then acc
  else Nat.lor (cellBit e) (cellBit (edge (q+2))) :: acc

def shadow (b d : Nat) (g : Packed) (w h x : Nat) : List Nat :=
  (scan 36 (rowBits x h)).flatMap fun v =>
    forceN v fun u => diag g w b d h u 0 (diag g w b d h u 1 [])

def feasible (b d : Nat) (g : Packed) (w x : Nat) : Bool :=
  let l := fun h => shadow b d g w h x
  (l 0).any fun a =>
    (l 1).any fun b => clear a b &&
      ((l 2).any fun c => clear (Nat.lor a b) c &&
        ((l 3).any fun d => clear (Nat.lor (Nat.lor a b) c) d))

def attempt (f t : Packed) (p q r x y z : Nat) : Bool :=
  forceN p fun a => forceN q fun b => forceN r fun c =>
    Close.close0 f t (a,b,c) (x,y,z)

def ban (g : Packed) (t i : Nat) :=
  Nat.shiftRight (blocked g.1 (Carrier.label g t 0) (Carrier.label g t 1)) (Nat.mul 144 i)

def via (f t g : Packed) (i q r x y z : Nat) : Bool :=
  forceN (Nat.land x (KTen.Support.compose z (KTen.Support.flip y))) fun u =>
  bif feasible f.2.1 f.2.2 g (ban g t.1 i) u then
    attempt f t (colors g t.1 i false) q r u y z
  else true

def inspectAt0 (f t g0 g1 g2 : Packed) (xs ys zs : List (Nat × Nat)) (u : Packed) : Bool :=
  forceN u.1 fun i =>
  forceN u.2.1 fun j =>
  forceN u.2.2 fun k =>
  forceN (relAt xs i) fun x =>
  forceN (relAt ys j) fun y =>
  forceN (relAt zs k) fun z =>
  via f t g0 (xs[i]?.getD (0,0)).1 (fromPool g1 t.2.1 ys j) (fromPool g2 t.2.2 zs k) x y z

def finish0 (f t g0 g1 g2 : Packed) (a b c : Nat × Nat) : Bool :=
  KTen.Dense.dense a b c (inspectAt0 f t g0 g1 g2 (KTen.Dense.view a) (KTen.Dense.view b) (KTen.Dense.view c))

def check0 (f t g0 g1 g2 : Packed) (a b c : Nat × Nat) : Bool :=
  bif Nat.beq a.2 0 || Nat.beq b.2 0 || Nat.beq c.2 0 then true else
    let x := KTen.Support.union a
    let y := KTen.Support.union b
    let c' := KTen.Support.select c (KTen.Support.compose x y)
    bif Nat.beq c'.2 0 then true else
      let z := KTen.Support.union c'
      let a' := KTen.Support.select a (KTen.Support.compose z (KTen.Support.flip y))
      bif Nat.beq a'.2 0 then true else
        let b' := KTen.Support.select b (KTen.Support.compose (KTen.Support.flip x) z)
        bif Nat.beq b'.2 0 then true else finish0 f t g0 g1 g2 a' b' c'

def joined0 (i j k x y z : Nat) : Bool :=
  check0 (farAxis i, farAxis j, farAxis k) (x, y, z) (iso j k) (iso k i) (iso i j)
    (bound0 j k x 0) (bound0 k i y 1) (bound0 i j z 2)

def separate (t : Nat) : Bool :=
  let a := slot t 0
  let b := slot t 1
  let c := slot t 2
  let d := slot t 3
  !(Nat.beq (Nat.div a 6) (Nat.div c 6) || Nat.beq (Nat.mod a 6) (Nat.mod c 6) ||
    Nat.beq (Nat.div b 6) (Nat.div d 6) || Nat.beq (Nat.mod b 6) (Nat.mod d 6))

def one (i j k : Nat) (t : Packed) : Bool :=
  KTen.Batch.forceN t.1 fun x =>
    KTen.Batch.forceN t.2.1 fun y =>
      KTen.Batch.forceN t.2.2 fun z =>
        bif separate x then joined0 i j k x y z else true

def raw (i j k : Nat) : Bool :=
  (Reject.upper i j k).all (one i j k)

def check (w : Packed) : Bool :=
  KTen.Batch.forceN w.1 fun i =>
    KTen.Batch.forceN w.2.1 fun j =>
      KTen.Batch.forceN w.2.2 fun k => raw i j k

end KZero.Eval
