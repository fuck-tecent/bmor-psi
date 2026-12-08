import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/Linnik4MajorantCore.lean
Modified by cjz97: computed table moved to the data page; command scopes and ordinary tree helpers
-/

namespace Goldbach.Linnik4.MCore
structure Z2 where
  p : Nat
  n : Nat
deriving DecidableEq
structure G4 where
  rp : Nat
  rn : Nat
  ip : Nat
  im : Nat
def U1 : Nat := 33554432
def U2 : Nat := 1125899906842624
def U4 : Nat := 1267650600228229401496703205376
def adiff (a b : Nat) : Nat := bif Nat.ble a b then Nat.sub b a else Nat.sub a b
def absUp (a b : Nat) : Nat :=
  bif Nat.ble a b then Nat.add b (Nat.div (Nat.add (Nat.mul 27 a) 63) 64)
  else Nat.add a (Nat.div (Nat.add (Nat.mul 27 b) 63) 64)
def zabs (x : Z2) : Nat := adiff x.p x.n
def zadd (x y : Z2) : Z2 := ⟨Nat.add x.p y.p, Nat.add x.n y.n⟩
def zsub (x y : Z2) : Z2 := ⟨Nat.add x.p y.n, Nat.add x.n y.p⟩
def zmul (x y : Z2) : Z2 :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n), Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p)⟩
def zsmul (k : Nat) (x : Z2) : Z2 := ⟨Nat.mul k x.p, Nat.mul k x.n⟩
def gzero : G4 := ⟨0, 0, 0, 0⟩
def gone : G4 := ⟨1, 0, 0, 0⟩
def gofZ (z : Z2) : G4 := ⟨z.p, z.n, 0, 0⟩
def gadd (x y : G4) : G4 := ⟨Nat.add x.rp y.rp, Nat.add x.rn y.rn, Nat.add x.ip y.ip, Nat.add x.im y.im⟩
def gsub (x y : G4) : G4 := ⟨Nat.add x.rp y.rn, Nat.add x.rn y.rp, Nat.add x.ip y.im, Nat.add x.im y.ip⟩
def gmul (x y : G4) : G4 :=
  ⟨Nat.add (Nat.add (Nat.mul x.rp y.rp) (Nat.mul x.rn y.rn)) (Nat.add (Nat.mul x.ip y.im) (Nat.mul x.im y.ip)),
   Nat.add (Nat.add (Nat.mul x.rp y.rn) (Nat.mul x.rn y.rp)) (Nat.add (Nat.mul x.ip y.ip) (Nat.mul x.im y.im)),
   Nat.add (Nat.add (Nat.mul x.rp y.ip) (Nat.mul x.rn y.im)) (Nat.add (Nat.mul x.ip y.rp) (Nat.mul x.im y.rn)),
   Nat.add (Nat.add (Nat.mul x.rp y.im) (Nat.mul x.rn y.ip)) (Nat.add (Nat.mul x.ip y.rn) (Nat.mul x.im y.rp))⟩
def gsmul (k : Nat) (x : G4) : G4 := ⟨Nat.mul k x.rp, Nat.mul k x.rn, Nat.mul k x.ip, Nat.mul k x.im⟩
def gzmul (c : Z2) (x : G4) : G4 :=
  ⟨Nat.add (Nat.mul c.p x.rp) (Nat.mul c.n x.rn), Nat.add (Nat.mul c.p x.rn) (Nat.mul c.n x.rp),
   Nat.add (Nat.mul c.p x.ip) (Nat.mul c.n x.im), Nat.add (Nat.mul c.p x.im) (Nat.mul c.n x.ip)⟩
def gconj (x : G4) : G4 := ⟨x.rp, x.rn, x.im, x.ip⟩
def gitimes (x : G4) : G4 := ⟨x.im, x.ip, x.rp, x.rn⟩
def gabs (x : G4) : Nat := absUp (adiff x.rp x.rn) (adiff x.ip x.im)
def gdot (x y : G4) : Z2 :=
  ⟨Nat.add (Nat.add (Nat.mul x.rp y.rp) (Nat.mul x.rn y.rn)) (Nat.add (Nat.mul x.ip y.ip) (Nat.mul x.im y.im)),
   Nat.add (Nat.add (Nat.mul x.rp y.rn) (Nat.mul x.rn y.rp)) (Nat.add (Nat.mul x.ip y.im) (Nat.mul x.im y.ip))⟩
structure Facet where
  t0 : Z2
  t1 : Z2
  t2 : Z2
  t3 : Z2
  b : Nat
deriving DecidableEq
structure Des where
  c20 : Z2
  c11 : Z2
  c02 : Z2
  c30 : Z2
  c21 : Z2
  c12 : Z2
  c03 : Z2
  c40 : Z2
  c31 : Z2
  c22 : Z2
  c13 : Z2
  c04 : Z2
  nWW : Z2
  nWDb : Z2
  nDWb : Z2
  nDD : Z2
  aPi : Nat
  bPi : Nat
  k0 : Nat
structure Box where
  l0 : Nat
  h0 : Nat
  l1 : Nat
  h1 : Nat
  l2 : Nat
  h2 : Nat
  sl : Nat
  sh : Nat
def emptyBox : Box := ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
def boxEq (a b : Box) : Bool :=
  Nat.beq a.l0 b.l0 && Nat.beq a.h0 b.h0 && Nat.beq a.l1 b.l1 && Nat.beq a.h1 b.h1 &&
  Nat.beq a.l2 b.l2 && Nat.beq a.h2 b.h2 && Nat.beq a.sl b.sl && Nat.beq a.sh b.sh
inductive Tree where
  | split (dim : Nat) (a b : Tree)
  | clip (facet : Nat) (t : Tree)
  | leafA
  | leafB (mult : List (Nat × Nat))
  | out (facet : Nat)
  | ref (j : Nat)
structure Ctr where
  y0 : Z2
  y1 : Z2
  y2 : Z2
  y3 : Z2
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  s : Nat
  rs : Nat
def centre (k : Nat) (sg : Bool) (b : Box) : Ctr :=
  let c0 : Z2 := ⟨Nat.add b.l0 b.h0, U1⟩
  let c1 : Z2 := ⟨Nat.add b.l1 b.h1, U1⟩
  let c2 : Z2 := ⟨Nat.add b.l2 b.h2, U1⟩
  let q0 := Nat.sub b.h0 b.l0
  let q1 := Nat.sub b.h1 b.l1
  let q2 := Nat.sub b.h2 b.l2
  let f : Z2 := bif sg then ⟨U1, 0⟩ else ⟨0, U1⟩
  let s := Nat.add b.sl b.sh
  let rs := Nat.sub b.sh b.sl
  match k with
  | 0 => ⟨f, c0, c1, c2, 0, q0, q1, q2, s, rs⟩
  | 1 => ⟨c0, f, c1, c2, q0, 0, q1, q2, s, rs⟩
  | 2 => ⟨c0, c1, f, c2, q0, q1, 0, q2, s, rs⟩
  | _ => ⟨c0, c1, c2, f, q0, q1, q2, 0, s, rs⟩
structure HAF where
  c : G4
  aW : G4
  aD : G4
  e : Nat
structure CAF where
  c : G4
  aW : G4
  aWb : G4
  aD : G4
  aDb : G4
  aS : G4
  e : Nat
def hell (rW rD : Nat) (x : HAF) : Nat := Nat.add (Nat.mul (gabs x.aW) rW) (Nat.mul (gabs x.aD) rD)
def herr (lx ly : Nat) (x y : HAF) : Nat :=
  Nat.add (Nat.add (Nat.mul lx ly) (Nat.mul (Nat.add (gabs x.c) lx) y.e))
    (Nat.mul x.e (Nat.add (Nat.add (gabs y.c) ly) y.e))
def hmul (rW rD : Nat) (x y : HAF) : HAF :=
  ⟨gmul x.c y.c, gadd (gmul x.c y.aW) (gmul y.c x.aW), gadd (gmul x.c y.aD) (gmul y.c x.aD),
    herr (hell rW rD x) (hell rW rD y) x y⟩
def hadd (x y : HAF) : HAF := ⟨gadd x.c y.c, gadd x.aW y.aW, gadd x.aD y.aD, Nat.add x.e y.e⟩
def hsmul (k : Z2) (x : HAF) : HAF := ⟨gzmul k x.c, gzmul k x.aW, gzmul k x.aD, Nat.mul (zabs k) x.e⟩
def cell (rW rD rs : Nat) (x : CAF) : Nat :=
  Nat.add (Nat.add (Nat.mul (Nat.add (gabs x.aW) (gabs x.aWb)) rW) (Nat.mul (Nat.add (gabs x.aD) (gabs x.aDb)) rD))
    (Nat.mul (gabs x.aS) rs)
def cerr (lx ly : Nat) (x y : CAF) : Nat :=
  Nat.add (Nat.add (Nat.mul lx ly) (Nat.mul (Nat.add (gabs x.c) lx) y.e))
    (Nat.mul x.e (Nat.add (Nat.add (gabs y.c) ly) y.e))
def cmul (rW rD rs : Nat) (x y : CAF) : CAF :=
  ⟨gmul x.c y.c, gadd (gmul x.c y.aW) (gmul y.c x.aW), gadd (gmul x.c y.aWb) (gmul y.c x.aWb),
    gadd (gmul x.c y.aD) (gmul y.c x.aD), gadd (gmul x.c y.aDb) (gmul y.c x.aDb),
    gadd (gmul x.c y.aS) (gmul y.c x.aS), cerr (cell rW rD rs x) (cell rW rD rs y) x y⟩
def cadd (x y : CAF) : CAF :=
  ⟨gadd x.c y.c, gadd x.aW y.aW, gadd x.aWb y.aWb, gadd x.aD y.aD, gadd x.aDb y.aDb, gadd x.aS y.aS,
    Nat.add x.e y.e⟩
def csmul (k : Nat) (x : CAF) : CAF :=
  ⟨gsmul k x.c, gsmul k x.aW, gsmul k x.aWb, gsmul k x.aD, gsmul k x.aDb, gsmul k x.aS, Nat.mul k x.e⟩
def ofH (x : HAF) : CAF := ⟨x.c, x.aW, gzero, x.aD, gzero, gzero, x.e⟩
def smulS (s rs rW rD : Nat) (x : CAF) : CAF :=
  ⟨gsmul s x.c, gsmul s x.aW, gsmul s x.aWb, gsmul s x.aD, gsmul s x.aDb, gadd (gsmul s x.aS) x.c,
    Nat.add (Nat.mul rs (cell rW rD rs x)) (Nat.mul (Nat.add s rs) x.e)⟩
structure P2 where
  w2 : HAF
  wd : HAF
  d2 : HAF
structure P3 where
  w3 : HAF
  w2d : HAF
  wd2 : HAF
  d3 : HAF
structure P4 where
  w4 : HAF
  w3d : HAF
  w2d2 : HAF
  wd3 : HAF
  d4 : HAF
def pw2 (rW rD : Nat) (W D : HAF) : P2 := ⟨hmul rW rD W W, hmul rW rD W D, hmul rW rD D D⟩
def pw3 (rW rD : Nat) (W D : HAF) (p : P2) : P3 :=
  ⟨hmul rW rD p.w2 W, hmul rW rD p.w2 D, hmul rW rD p.wd D, hmul rW rD p.d2 D⟩
def pw4 (rW rD : Nat) (W D : HAF) (p : P3) : P4 :=
  ⟨hmul rW rD p.w3 W, hmul rW rD p.w3 D, hmul rW rD p.w2d D, hmul rW rD p.wd2 D, hmul rW rD p.d3 D⟩
def hp2 (des : Des) (p : P2) : HAF :=
  hadd (hadd (hsmul des.c20 p.w2) (hsmul des.c11 p.wd)) (hsmul des.c02 p.d2)
def hp3 (des : Des) (p : P3) : HAF :=
  hadd (hadd (hsmul des.c30 p.w3) (hsmul des.c21 p.w2d)) (hadd (hsmul des.c12 p.wd2) (hsmul des.c03 p.d3))
def hp4 (des : Des) (p : P4) : HAF :=
  hadd (hadd (hadd (hsmul des.c40 p.w4) (hsmul des.c31 p.w3d)) (hadd (hsmul des.c22 p.w2d2) (hsmul des.c13 p.wd3)))
    (hsmul des.c04 p.d4)
def cW (c : Ctr) : G4 := ⟨c.y0.p, c.y0.n, c.y1.p, c.y1.n⟩
def cD (c : Ctr) : G4 := ⟨c.y2.p, c.y2.n, c.y3.p, c.y3.n⟩
def baseW (c : Ctr) : HAF := ⟨cW c, gone, gzero, 0⟩
def baseD (c : Ctr) : HAF := ⟨cD c, gzero, gone, 0⟩
def conjLin (c : Ctr) (m n : Z2) : CAF :=
  ⟨gadd (gzmul m (gconj (cW c))) (gzmul n (gconj (cD c))), gzero, gofZ m, gzero, gofZ n, gzero, 0⟩
def hermN (des : Des) (c : Ctr) (rW rD : Nat) : CAF :=
  cadd (cmul rW rD c.rs (ofH (baseW c)) (conjLin c des.nWW des.nWDb))
    (cmul rW rD c.rs (ofH (baseD c)) (conjLin c des.nDWb des.nDD))
def qAssemble (des : Des) (c : Ctr) (rW rD : Nat) (h2 h3 h4 : HAF) : CAF :=
  cadd (cadd (csmul U4 (cadd (ofH h2) (hermN des c rW rD))) (csmul U2 (smulS c.s c.rs rW rD (ofH h3))))
    (smulS c.s c.rs rW rD (smulS c.s c.rs rW rD (ofH h4)))
def qPows (des : Des) (c : Ctr) (rW rD : Nat) (p2 : P2) (p3 : P3) : CAF :=
  qAssemble des c rW rD (hp2 des p2) (hp3 des p3) (hp4 des (pw4 rW rD (baseW c) (baseD c) p3))
def qP2 (des : Des) (c : Ctr) (rW rD : Nat) (p2 : P2) : CAF :=
  qPows des c rW rD p2 (pw3 rW rD (baseW c) (baseD c) p2)
def qR (des : Des) (c : Ctr) (rW rD : Nat) : CAF := qP2 des c rW rD (pw2 rW rD (baseW c) (baseD c))
def qAF (des : Des) (c : Ctr) : CAF := qR des c (absUp c.r0 c.r1) (absUp c.r2 c.r3)
def qbar (c : Ctr) (q : CAF) : Nat :=
  Nat.add (Nat.add (gabs q.c) (cell (absUp c.r0 c.r1) (absUp c.r2 c.r3) c.rs q)) q.e
def lowsq (y : Z2) (r : Nat) : Nat :=
  let d := Nat.sub (zabs y) r
  Nat.mul d d
def piLow (des : Des) (c : Ctr) : Nat :=
  Nat.mul U4 (Nat.add (Nat.mul des.aPi (Nat.add (lowsq c.y0 c.r0) (lowsq c.y1 c.r1)))
    (Nat.mul des.bPi (Nat.add (lowsq c.y2 c.r2) (lowsq c.y3 c.r3))))
def testA0 (des : Des) (c : Ctr) : Bool := Nat.ble (qbar c (qAF des c)) (piLow des c)
def testA (des : Des) (k : Nat) (sg : Bool) (b : Box) : Bool :=
  Nat.blt b.sh 16777216 && testA0 des (centre k sg b)
def facetAt (fac : List Facet) (i : Nat) : Facet := fac.getD i ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0⟩
def tdot (c : Ctr) (f : Facet) : Z2 :=
  zadd (zadd (zmul f.t0 c.y0) (zmul f.t1 c.y1)) (zadd (zmul f.t2 c.y2) (zmul f.t3 c.y3))
def tabs (c : Ctr) (f : Facet) : Nat :=
  Nat.add (Nat.add (Nat.mul (zabs f.t0) c.r0) (Nat.mul (zabs f.t1) c.r1))
    (Nat.add (Nat.mul (zabs f.t2) c.r2) (Nat.mul (zabs f.t3) c.r3))
def wlo (c : Ctr) (f : Facet) : Z2 :=
  let d := tdot c f
  ⟨d.p, Nat.add d.n (tabs c f)⟩
def testOut (fac : List Facet) (k : Nat) (sg : Bool) (i : Nat) (b : Box) : Bool :=
  let f := facetAt fac i
  let w := wlo (centre k sg b) f
  Nat.blt w.n w.p && Nat.blt (Nat.mul f.b 1048576) (Nat.mul b.sl (Nat.sub w.p w.n))
def clipVal (fb ww : Nat) : Nat := Nat.div (Nat.sub (Nat.add (Nat.mul fb 1048576) ww) 1) ww
def clipBox (fac : List Facet) (k : Nat) (sg : Bool) (i : Nat) (b : Box) : Option Box :=
  let f := facetAt fac i
  let w := wlo (centre k sg b) f
  bif Nat.blt w.n w.p then
    let cv := clipVal f.b (Nat.sub w.p w.n)
    some { b with sh := bif Nat.ble cv b.sh then cv else b.sh }
  else none
structure Acc where
  lb : Z2
  g0 : Z2
  g1 : Z2
  g2 : Z2
  g3 : Z2
  gs : Z2
def accStep (des : Des) (fac : List Facet) (c : Ctr) (a : Acc) (im : Nat × Nat) : Acc :=
  let f := facetAt fac im.1
  let lam := Nat.mul im.2 des.k0
  let ty := tdot c f
  let ce : Z2 := ⟨Nat.add (Nat.add (Nat.mul f.b 2097152) (Nat.mul c.s ty.n)) (Nat.mul c.rs (tabs c f)),
    Nat.mul c.s ty.p⟩
  let ls := Nat.mul lam c.s
  ⟨zsub a.lb (zsmul lam ce), zadd a.g0 (zsmul ls f.t0), zadd a.g1 (zsmul ls f.t1), zadd a.g2 (zsmul ls f.t2),
    zadd a.g3 (zsmul ls f.t3), zadd a.gs (zsmul lam ty)⟩
def accFold (des : Des) (fac : List Facet) (c : Ctr) : List (Nat × Nat) → Acc → Acc
  | [], a => a
  | im :: rest, a => accFold des fac c rest (accStep des fac c a im)
def p6 (des : Des) (c : Ctr) : Nat :=
  let a0 := zabs c.y0
  let a1 := zabs c.y1
  let a2 := zabs c.y2
  let a3 := zabs c.y3
  Nat.mul U4 (Nat.add (Nat.mul des.aPi (Nat.add (Nat.mul a0 a0) (Nat.mul a1 a1)))
    (Nat.mul des.bPi (Nat.add (Nat.mul a2 a2) (Nat.mul a3 a3))))
def remB (l e cb : Nat) : Nat := Nat.add (Nat.mul (Nat.mul 2 cb) e) (Nat.mul (Nat.add l e) (Nat.add l e))
def acc0 (des : Des) (c : Ctr) (q : CAF) (P : Nat) : Acc :=
  let qr := adiff q.c.rp q.c.rn
  let qi := adiff q.c.ip q.c.im
  let ka := Nat.mul (Nat.mul 4 P) (Nat.mul des.aPi U4)
  let kb := Nat.mul (Nat.mul 4 P) (Nat.mul des.bPi U4)
  ⟨⟨Nat.mul P P, Nat.add (Nat.add (Nat.mul qr qr) (Nat.mul qi qi))
      (remB (cell (absUp c.r0 c.r1) (absUp c.r2 c.r3) c.rs q) q.e (gabs q.c))⟩,
    zsub (zsmul ka c.y0) (zsmul 2 (gdot q.c (gadd q.aW q.aWb))),
    zsub (zsmul ka c.y1) (zsmul 2 (gdot q.c (gitimes (gsub q.aW q.aWb)))),
    zsub (zsmul kb c.y2) (zsmul 2 (gdot q.c (gadd q.aD q.aDb))),
    zsub (zsmul kb c.y3) (zsmul 2 (gdot q.c (gitimes (gsub q.aD q.aDb)))),
    zsub ⟨0, 0⟩ (zsmul 2 (gdot q.c q.aS))⟩
def accOK (c : Ctr) (a : Acc) : Bool :=
  Nat.ble (Nat.add a.lb.n (Nat.add (Nat.add (Nat.add (Nat.mul (zabs a.g0) c.r0) (Nat.mul (zabs a.g1) c.r1))
      (Nat.add (Nat.mul (zabs a.g2) c.r2) (Nat.mul (zabs a.g3) c.r3))) (Nat.mul (zabs a.gs) c.rs))) a.lb.p
def testB0 (des : Des) (fac : List Facet) (mult : List (Nat × Nat)) (c : Ctr) : Bool :=
  accOK c (accFold des fac c mult (acc0 des c (qAF des c) (p6 des c)))
def testB (des : Des) (fac : List Facet) (k : Nat) (sg : Bool) (mult : List (Nat × Nat)) (b : Box) : Bool :=
  Nat.blt b.sh 16777216 && testB0 des fac mult (centre k sg b)
def splitBox (d : Nat) (b : Box) : Box × Box :=
  match d with
  | 0 => let m := Nat.div (Nat.add b.l0 b.h0) 2; ({ b with h0 := m }, { b with l0 := m })
  | 1 => let m := Nat.div (Nat.add b.l1 b.h1) 2; ({ b with h1 := m }, { b with l1 := m })
  | 2 => let m := Nat.div (Nat.add b.l2 b.h2) 2; ({ b with h2 := m }, { b with l2 := m })
  | _ => let m := Nat.div (Nat.add b.sl b.sh) 2; ({ b with sh := m }, { b with sl := m })
def check (des : Des) (fac : List Facet) (k : Nat) (sg : Bool) (refs : List Box) : Tree → Box → Bool
  | .split d a b, bx =>
    check des fac k sg refs a (splitBox d bx).1 && check des fac k sg refs b (splitBox d bx).2
  | .clip i t, bx =>
    match clipBox fac k sg i bx with
    | some bx' => check des fac k sg refs t bx'
    | none => false
  | .leafA, bx => testA des k sg bx
  | .leafB m, bx => testB des fac k sg m bx
  | .out i, bx => testOut fac k sg i bx
  | .ref j, bx => boxEq (refs.getD j emptyBox) bx
open Complex
open scoped ComplexConjugate
noncomputable section
def Z2.val (x : Z2) : ℝ := (x.p : ℝ) - x.n
def G4.val (x : G4) : ℂ := ⟨(x.rp : ℝ) - x.rn, (x.ip : ℝ) - x.im⟩
structure Pt where
  y0 : ℝ
  y1 : ℝ
  y2 : ℝ
  y3 : ℝ
  s : ℝ
def Uc : ℝ := 33554432
def vW (z : Pt) : ℂ := ⟨Uc * z.y0, Uc * z.y1⟩
def vD (z : Pt) : ℂ := ⟨Uc * z.y2, Uc * z.y3⟩
def vS (z : Pt) : ℝ := Uc * z.s
def qval (des : Des) (W D : ℂ) (S : ℝ) : ℂ :=
  let c := fun x : Z2 => ((x.val : ℝ) : ℂ)
  let h2 := c des.c20 * (W * W) + c des.c11 * (W * D) + c des.c02 * (D * D)
  let h3 := c des.c30 * (W * W * W) + c des.c21 * (W * W * D) + (c des.c12 * (W * D * D) + c des.c03 * (D * D * D))
  let h4 := c des.c40 * (W * W * W * W) + c des.c31 * (W * W * W * D) +
      (c des.c22 * (W * W * D * D) + c des.c13 * (W * D * D * D)) + c des.c04 * (D * D * D * D)
  let N := W * (c des.nWW * conj W + c des.nWDb * conj D) + D * (c des.nDWb * conj W + c des.nDD * conj D)
  (U4 : ℂ) * (h2 + N) + (U2 : ℂ) * ((S : ℂ) * h3) + (S : ℂ) * ((S : ℂ) * h4)
def pval (des : Des) (W D : ℂ) : ℝ := (U4 : ℝ) * ((des.aPi : ℝ) * ‖W‖ ^ 2 + (des.bPi : ℝ) * ‖D‖ ^ 2)
def sat (f : Facet) (z : Pt) : Prop :=
  vS z * (f.t0.val * (Uc * z.y0) + f.t1.val * (Uc * z.y1) + f.t2.val * (Uc * z.y2) + f.t3.val * (Uc * z.y3))
    ≤ (f.b : ℝ) * 2097152
def inI (l h : Nat) (y : ℝ) : Prop := (l : ℝ) ≤ 16777216 * (y + 1) ∧ 16777216 * (y + 1) ≤ (h : ℝ)
def inS (l h : Nat) (s : ℝ) : Prop := (l : ℝ) ≤ 16777216 * s ∧ 16777216 * s ≤ (h : ℝ)
def fc : Nat → Nat → Pt → ℝ
  | 0, 0, z => z.y1
  | 0, 1, z => z.y2
  | 0, _, z => z.y3
  | 1, 0, z => z.y0
  | 1, 1, z => z.y2
  | 1, _, z => z.y3
  | 2, 0, z => z.y0
  | 2, 1, z => z.y1
  | 2, _, z => z.y3
  | _, 0, z => z.y0
  | _, 1, z => z.y1
  | _, _, z => z.y2
def fixc : Nat → Pt → ℝ
  | 0, z => z.y0
  | 1, z => z.y1
  | 2, z => z.y2
  | _, z => z.y3
def sgv (sg : Bool) : ℝ := if sg then 1 else -1
def inBox (k : Nat) (sg : Bool) (b : Box) (z : Pt) : Prop :=
  inI b.l0 b.h0 (fc k 0 z) ∧ inI b.l1 b.h1 (fc k 1 z) ∧ inI b.l2 b.h2 (fc k 2 z) ∧ fixc k z = sgv sg ∧
    inS b.sl b.sh z.s
def Good (des : Des) (fac : List Facet) (k : Nat) (sg : Bool) (b : Box) : Prop :=
  ∀ z : Pt, inBox k sg b z → (∀ f ∈ fac, sat f z) →
    z.s < 1 ∧ ‖qval des (vW z) (vD z) (vS z)‖ ≤ pval des (vW z) (vD z)
@[simp] lemma nadd (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] lemma nmul (a b : Nat) : Nat.mul a b = a * b := rfl
@[simp] lemma nsub (a b : Nat) : Nat.sub a b = a - b := rfl
@[simp] lemma ndiv (a b : Nat) : Nat.div a b = a / b := rfl
lemma adiff_cast (a b : Nat) : (adiff a b : ℝ) = |(a : ℝ) - b| := by
  unfold adiff
  cases h : Nat.ble a b
  · have : b < a := by
      have : ¬ a ≤ b := fun hh => by simp [Nat.ble_eq_true_of_le hh] at h
      omega
    simp only [cond_false, nsub]
    rw [Nat.cast_sub this.le, abs_of_nonneg (by linarith [(Nat.cast_lt (α := ℝ)).2 this])]
  · have : a ≤ b := by simpa using h
    simp only [cond_true, nsub]
    rw [Nat.cast_sub this, abs_of_nonpos (by linarith [(Nat.cast_le (α := ℝ)).2 this])]
    ring
@[simp] lemma zabs_cast (x : Z2) : (zabs x : ℝ) = |x.val| := adiff_cast _ _
@[simp] lemma zadd_val (x y : Z2) : (zadd x y).val = x.val + y.val := by
  simp [zadd, Z2.val]; ring
@[simp] lemma zsub_val (x y : Z2) : (zsub x y).val = x.val - y.val := by
  simp [zsub, Z2.val]; ring
@[simp] lemma zmul_val (x y : Z2) : (zmul x y).val = x.val * y.val := by
  simp [zmul, Z2.val]; ring
@[simp] lemma zsmul_val (k : Nat) (x : Z2) : (zsmul k x).val = k * x.val := by
  simp [zsmul, Z2.val]; ring
@[simp] lemma G4.val_re (x : G4) : x.val.re = (x.rp : ℝ) - x.rn := rfl
@[simp] lemma G4.val_im (x : G4) : x.val.im = (x.ip : ℝ) - x.im := rfl
@[simp] lemma gzero_val : gzero.val = 0 := by apply Complex.ext <;> simp [gzero]
@[simp] lemma gone_val : gone.val = 1 := by apply Complex.ext <;> simp [gone]
@[simp] lemma gofZ_val (z : Z2) : (gofZ z).val = ((z.val : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [gofZ, Z2.val]
@[simp] lemma gadd_val (x y : G4) : (gadd x y).val = x.val + y.val := by
  apply Complex.ext <;> simp [gadd] <;> ring
@[simp] lemma gsub_val (x y : G4) : (gsub x y).val = x.val - y.val := by
  apply Complex.ext <;> simp [gsub] <;> ring
@[simp] lemma gmul_val (x y : G4) : (gmul x y).val = x.val * y.val := by
  apply Complex.ext <;> simp [gmul, Complex.mul_re, Complex.mul_im] <;> ring
@[simp] lemma gsmul_val (k : Nat) (x : G4) : (gsmul k x).val = (k : ℂ) * x.val := by
  apply Complex.ext <;> simp [gsmul] <;> ring
@[simp] lemma gzmul_val (c : Z2) (x : G4) : (gzmul c x).val = ((c.val : ℝ) : ℂ) * x.val := by
  apply Complex.ext <;> simp [gzmul, Z2.val] <;> ring
@[simp] lemma gconj_val (x : G4) : (gconj x).val = conj x.val := by
  apply Complex.ext <;> simp [gconj]
@[simp] lemma gitimes_val (x : G4) : (gitimes x).val = I * x.val := by
  apply Complex.ext <;> simp [gitimes] <;> ring
@[simp] lemma gdot_val (x y : G4) : (gdot x y).val = (conj x.val * y.val).re := by
  simp [gdot, Z2.val, Complex.mul_re]; ring
lemma absUp_sq (a b : Nat) : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ (absUp a b : ℝ) ^ 2 := by
  have key : ∀ x y : Nat, x ≤ y → (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ ((y + (27 * x + 63) / 64 : Nat) : ℝ) ^ 2 := by
    intro x y hxy
    have h1 : 27 * x ≤ 64 * ((27 * x + 63) / 64) := by omega
    have h1' : (27 : ℝ) * x ≤ 64 * (((27 * x + 63) / 64 : Nat) : ℝ) := by exact_mod_cast h1
    have h2 : (x : ℝ) ≤ y := by exact_mod_cast hxy
    have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    push_cast
    set q : ℝ := (((27 * x + 63) / 64 : Nat) : ℝ)
    nlinarith [mul_nonneg hx (sub_nonneg.2 h2)]
  unfold absUp
  cases h : Nat.ble a b
  · have : b ≤ a := by
      have : ¬ a ≤ b := fun hh => by simp [Nat.ble_eq_true_of_le hh] at h
      omega
    simpa [add_comm] using key b a this
  · have : a ≤ b := by simpa using h
    simpa using key a b this
lemma norm_le_of_sq {x g : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) (h : x ^ 2 ≤ g ^ 2) : x ≤ g := by
  nlinarith
lemma gabs_ge (x : G4) : ‖x.val‖ ≤ gabs x := by
  have h := absUp_sq (adiff x.rp x.rn) (adiff x.ip x.im)
  rw [adiff_cast, adiff_cast, sq_abs, sq_abs] at h
  apply norm_le_of_sq (norm_nonneg _) (Nat.cast_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [G4.val_re, G4.val_im]
  unfold gabs
  nlinarith
lemma prod_bound {c c' L L' E E' : ℂ} {cb cb' l l' e e' : ℝ} (hc : ‖c‖ ≤ cb) (hc' : ‖c'‖ ≤ cb')
    (hL : ‖L‖ ≤ l) (hL' : ‖L'‖ ≤ l') (hE : ‖E‖ ≤ e) (hE' : ‖E'‖ ≤ e') :
    ‖(c + L + E) * (c' + L' + E') - (c * c' + (c * L' + c' * L))‖ ≤
      l * l' + (cb + l) * e' + e * (cb' + l' + e') := by
  have hid : (c + L + E) * (c' + L' + E') - (c * c' + (c * L' + c' * L)) =
      L * L' + (c + L) * E' + E * (c' + L' + E') := by ring
  rw [hid]
  have h0 : 0 ≤ ‖E‖ := norm_nonneg _
  have h1 : ‖c + L‖ ≤ cb + l := (norm_add_le _ _).trans (add_le_add hc hL)
  have h2 : ‖c' + L' + E'‖ ≤ cb' + l' + e' :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hc' hL')) hE')
  calc ‖L * L' + (c + L) * E' + E * (c' + L' + E')‖
      ≤ ‖L‖ * ‖L'‖ + ‖c + L‖ * ‖E'‖ + ‖E‖ * ‖c' + L' + E'‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
          exact norm_mul_le _ _
    _ ≤ l * l' + (cb + l) * e' + e * (cb' + l' + e') := by
        gcongr
        · exact (norm_nonneg _).trans hL
        · exact (norm_nonneg _).trans h1
        · exact h0.trans hE
structure Env where
  dW : ℂ
  dD : ℂ
  ds : ℝ
  rW : Nat
  rD : Nat
  rs : Nat
  hW : ‖dW‖ ≤ rW
  hD : ‖dD‖ ≤ rD
  hs : |ds| ≤ rs
def HAF.lin (x : HAF) (ev : Env) : ℂ := x.aW.val * ev.dW + x.aD.val * ev.dD
def HAF.Holds (ev : Env) (x : HAF) (v : ℂ) : Prop := ‖v - (x.c.val + x.lin ev)‖ ≤ x.e
lemma HAF.lin_le (ev : Env) (x : HAF) : ‖x.lin ev‖ ≤ hell ev.rW ev.rD x := by
  unfold HAF.lin hell
  simp only [nadd, nmul, Nat.cast_add, Nat.cast_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;>
    exact mul_le_mul (gabs_ge _) (by first | exact ev.hW | exact ev.hD) (norm_nonneg _) (Nat.cast_nonneg _)
lemma hmul_holds (ev : Env) {x y : HAF} {v w : ℂ} (hx : x.Holds ev v) (hy : y.Holds ev w) :
    (hmul ev.rW ev.rD x y).Holds ev (v * w) := by
  unfold HAF.Holds at *
  set E := v - (x.c.val + x.lin ev)
  set E' := w - (y.c.val + y.lin ev)
  have hv : v = x.c.val + x.lin ev + E := by simp [E]
  have hw : w = y.c.val + y.lin ev + E' := by simp [E']
  have hlin : (hmul ev.rW ev.rD x y).c.val + (hmul ev.rW ev.rD x y).lin ev =
      x.c.val * y.c.val + (x.c.val * y.lin ev + y.c.val * x.lin ev) := by
    simp [hmul, HAF.lin]; ring
  rw [hlin, hv, hw]
  have := prod_bound (gabs_ge x.c) (gabs_ge y.c) (HAF.lin_le ev x) (HAF.lin_le ev y) hx hy
  refine this.trans (le_of_eq ?_)
  simp [hmul, herr]
lemma hadd_holds (ev : Env) {x y : HAF} {v w : ℂ} (hx : x.Holds ev v) (hy : y.Holds ev w) :
    (hadd x y).Holds ev (v + w) := by
  unfold HAF.Holds at *
  have : v + w - ((hadd x y).c.val + (hadd x y).lin ev) =
      (v - (x.c.val + x.lin ev)) + (w - (y.c.val + y.lin ev)) := by
    simp [hadd, HAF.lin]; ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  simp only [hadd, nadd, Nat.cast_add]
  exact add_le_add hx hy
lemma hsmul_holds (ev : Env) (k : Z2) {x : HAF} {v : ℂ} (hx : x.Holds ev v) :
    (hsmul k x).Holds ev (((k.val : ℝ) : ℂ) * v) := by
  unfold HAF.Holds at *
  have : ((k.val : ℝ) : ℂ) * v - ((hsmul k x).c.val + (hsmul k x).lin ev) =
      ((k.val : ℝ) : ℂ) * (v - (x.c.val + x.lin ev)) := by
    simp [hsmul, HAF.lin]; ring
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp only [hsmul, nmul, Nat.cast_mul, zabs_cast]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
def CAF.lin (x : CAF) (ev : Env) : ℂ :=
  x.aW.val * ev.dW + x.aWb.val * conj ev.dW + x.aD.val * ev.dD + x.aDb.val * conj ev.dD +
    x.aS.val * (ev.ds : ℂ)
def CAF.Holds (ev : Env) (x : CAF) (v : ℂ) : Prop := ‖v - (x.c.val + x.lin ev)‖ ≤ x.e
lemma CAF.lin_le (ev : Env) (x : CAF) : ‖x.lin ev‖ ≤ cell ev.rW ev.rD ev.rs x := by
  unfold CAF.lin cell
  simp only [nadd, nmul, Nat.cast_add, Nat.cast_mul]
  have hW := ev.hW
  have hD := ev.hD
  have hs : ‖((ev.ds : ℝ) : ℂ)‖ ≤ ev.rs := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ev.hs
  have t : ∀ (a : G4) (d : ℂ) (r : ℝ), ‖d‖ ≤ r → ‖a.val * d‖ ≤ gabs a * r := fun a d r h => by
    rw [norm_mul]; exact mul_le_mul (gabs_ge _) h (norm_nonneg _) (Nat.cast_nonneg _)
  have hWc : ‖conj ev.dW‖ ≤ ev.rW := by rw [Complex.norm_conj]; exact hW
  have hDc : ‖conj ev.dD‖ ≤ ev.rD := by rw [Complex.norm_conj]; exact hD
  calc _ ≤ ‖x.aW.val * ev.dW‖ + ‖x.aWb.val * conj ev.dW‖ + ‖x.aD.val * ev.dD‖ +
        ‖x.aDb.val * conj ev.dD‖ + ‖x.aS.val * ((ev.ds : ℝ) : ℂ)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ gabs x.aW * ev.rW + gabs x.aWb * ev.rW + gabs x.aD * ev.rD + gabs x.aDb * ev.rD +
        gabs x.aS * ev.rs := by
        gcongr
        · exact t _ _ _ hW
        · exact t _ _ _ hWc
        · exact t _ _ _ hD
        · exact t _ _ _ hDc
        · exact t _ _ _ hs
    _ = _ := by ring
lemma cmul_holds (ev : Env) {x y : CAF} {v w : ℂ} (hx : x.Holds ev v) (hy : y.Holds ev w) :
    (cmul ev.rW ev.rD ev.rs x y).Holds ev (v * w) := by
  unfold CAF.Holds at *
  set E := v - (x.c.val + x.lin ev)
  set E' := w - (y.c.val + y.lin ev)
  have hv : v = x.c.val + x.lin ev + E := by simp [E]
  have hw : w = y.c.val + y.lin ev + E' := by simp [E']
  have hlin : (cmul ev.rW ev.rD ev.rs x y).c.val + (cmul ev.rW ev.rD ev.rs x y).lin ev =
      x.c.val * y.c.val + (x.c.val * y.lin ev + y.c.val * x.lin ev) := by
    simp [cmul, CAF.lin]; ring
  rw [hlin, hv, hw]
  have := prod_bound (gabs_ge x.c) (gabs_ge y.c) (CAF.lin_le ev x) (CAF.lin_le ev y) hx hy
  refine this.trans (le_of_eq ?_)
  simp [cmul, cerr]
lemma cadd_holds (ev : Env) {x y : CAF} {v w : ℂ} (hx : x.Holds ev v) (hy : y.Holds ev w) :
    (cadd x y).Holds ev (v + w) := by
  unfold CAF.Holds at *
  have : v + w - ((cadd x y).c.val + (cadd x y).lin ev) =
      (v - (x.c.val + x.lin ev)) + (w - (y.c.val + y.lin ev)) := by
    simp [cadd, CAF.lin]; ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  simp only [cadd, nadd, Nat.cast_add]
  exact add_le_add hx hy
lemma csmul_holds (ev : Env) (k : Nat) {x : CAF} {v : ℂ} (hx : x.Holds ev v) :
    (csmul k x).Holds ev ((k : ℂ) * v) := by
  unfold CAF.Holds at *
  have : (k : ℂ) * v - ((csmul k x).c.val + (csmul k x).lin ev) = (k : ℂ) * (v - (x.c.val + x.lin ev)) := by
    simp [csmul, CAF.lin]; ring
  rw [this, norm_mul, Complex.norm_natCast]
  simp only [csmul, nmul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
lemma ofH_holds (ev : Env) {x : HAF} {v : ℂ} (hx : x.Holds ev v) : (ofH x).Holds ev v := by
  unfold CAF.Holds HAF.Holds at *
  have : (ofH x).c.val + (ofH x).lin ev = x.c.val + x.lin ev := by simp [ofH, CAF.lin, HAF.lin]
  rw [this]; exact hx
lemma smulS_holds (ev : Env) (s : Nat) {x : CAF} {v : ℂ} (hx : x.Holds ev v) :
    (smulS s ev.rs ev.rW ev.rD x).Holds ev ((((s : ℝ) + ev.ds : ℝ) : ℂ) * v) := by
  unfold CAF.Holds at *
  set E := v - (x.c.val + x.lin ev)
  have hv : v = x.c.val + x.lin ev + E := by simp [E]
  have hid : (((s : ℝ) + ev.ds : ℝ) : ℂ) * v - ((smulS s ev.rs ev.rW ev.rD x).c.val +
      (smulS s ev.rs ev.rW ev.rD x).lin ev) = ((ev.ds : ℝ) : ℂ) * x.lin ev + (((s : ℝ) + ev.ds : ℝ) : ℂ) * E := by
    rw [hv]; simp [smulS, CAF.lin]; ring
  rw [hid]
  have hds : ‖((ev.ds : ℝ) : ℂ)‖ ≤ ev.rs := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ev.hs
  have hS : ‖(((s : ℝ) + ev.ds : ℝ) : ℂ)‖ ≤ (s : ℝ) + ev.rs := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by rw [Nat.abs_cast]; linarith [ev.hs])
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  simp only [smulS, nadd, nmul, Nat.cast_add, Nat.cast_mul]
  exact add_le_add (mul_le_mul hds (CAF.lin_le ev x) (norm_nonneg _) (Nat.cast_nonneg _))
    (mul_le_mul hS hx (norm_nonneg _) (by positivity))
def dW (c : Ctr) (z : Pt) : ℂ := vW z - (cW c).val
def dD (c : Ctr) (z : Pt) : ℂ := vD z - (cD c).val
def dS (c : Ctr) (z : Pt) : ℝ := vS z - c.s
def InCtr (c : Ctr) (z : Pt) : Prop :=
  |Uc * z.y0 - c.y0.val| ≤ c.r0 ∧ |Uc * z.y1 - c.y1.val| ≤ c.r1 ∧ |Uc * z.y2 - c.y2.val| ≤ c.r2 ∧
    |Uc * z.y3 - c.y3.val| ≤ c.r3 ∧ |vS z - c.s| ≤ c.rs
lemma cW_val (c : Ctr) : (cW c).val = ⟨c.y0.val, c.y1.val⟩ := by
  apply Complex.ext <;> simp [cW, Z2.val]
lemma cD_val (c : Ctr) : (cD c).val = ⟨c.y2.val, c.y3.val⟩ := by
  apply Complex.ext <;> simp [cD, Z2.val]
lemma norm_pair_le {a b : ℝ} {ra rb : Nat} (ha : |a| ≤ ra) (hb : |b| ≤ rb) :
    ‖(⟨a, b⟩ : ℂ)‖ ≤ absUp ra rb := by
  apply norm_le_of_sq (norm_nonneg _) (Nat.cast_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h := absUp_sq ra rb
  have h1 : a * a ≤ (ra : ℝ) ^ 2 := by rw [← sq, ← sq_abs]; gcongr
  have h2 : b * b ≤ (rb : ℝ) ^ 2 := by rw [← sq, ← sq_abs]; gcongr
  simp only
  linarith
def envOf (c : Ctr) (z : Pt) (h : InCtr c z) : Env where
  dW := dW c z
  dD := dD c z
  ds := dS c z
  rW := absUp c.r0 c.r1
  rD := absUp c.r2 c.r3
  rs := c.rs
  hW := by
    have : dW c z = ⟨Uc * z.y0 - c.y0.val, Uc * z.y1 - c.y1.val⟩ := by
      apply Complex.ext <;> simp [dW, vW, cW_val]
    rw [this]; exact norm_pair_le h.1 h.2.1
  hD := by
    have : dD c z = ⟨Uc * z.y2 - c.y2.val, Uc * z.y3 - c.y3.val⟩ := by
      apply Complex.ext <;> simp [dD, vD, cD_val]
    rw [this]; exact norm_pair_le h.2.2.1 h.2.2.2.1
  hs := h.2.2.2.2
lemma baseW_holds (c : Ctr) (z : Pt) (h : InCtr c z) : (baseW c).Holds (envOf c z h) (vW z) := by
  unfold HAF.Holds HAF.lin
  simp [baseW, envOf, dW]
lemma baseD_holds (c : Ctr) (z : Pt) (h : InCtr c z) : (baseD c).Holds (envOf c z h) (vD z) := by
  unfold HAF.Holds HAF.lin
  simp [baseD, envOf, dD]
lemma conjLin_holds (c : Ctr) (z : Pt) (h : InCtr c z) (m n : Z2) :
    (conjLin c m n).Holds (envOf c z h)
      (((m.val : ℝ) : ℂ) * conj (vW z) + ((n.val : ℝ) : ℂ) * conj (vD z)) := by
  unfold CAF.Holds CAF.lin
  simp [conjLin, envOf, dW, dD]
  ring_nf
lemma q_holds (des : Des) (c : Ctr) (z : Pt) (h : InCtr c z) :
    (qAF des c).Holds (envOf c z h) (qval des (vW z) (vD z) (vS z)) := by
  set ev := envOf c z h
  have eW : ev.rW = absUp c.r0 c.r1 := rfl
  have eD : ev.rD = absUp c.r2 c.r3 := rfl
  have eS : ev.rs = c.rs := rfl
  have hW := baseW_holds c z h
  have hD := baseD_holds c z h
  have m := fun {x y : HAF} {v w : ℂ} (hx : x.Holds ev v) (hy : y.Holds ev w) => hmul_holds ev hx hy
  rw [eW, eD] at m
  have p2w := m hW hW
  have p2m := m hW hD
  have p2d := m hD hD
  have p3a := m p2w hW
  have p3b := m p2w hD
  have p3c := m p2m hD
  have p3d := m p2d hD
  have p4a := m p3a hW
  have p4b := m p3a hD
  have p4c := m p3b hD
  have p4d := m p3c hD
  have p4e := m p3d hD
  have H2 := hadd_holds ev (hadd_holds ev (hsmul_holds ev des.c20 p2w) (hsmul_holds ev des.c11 p2m))
    (hsmul_holds ev des.c02 p2d)
  have H3 := hadd_holds ev (hadd_holds ev (hsmul_holds ev des.c30 p3a) (hsmul_holds ev des.c21 p3b))
    (hadd_holds ev (hsmul_holds ev des.c12 p3c) (hsmul_holds ev des.c03 p3d))
  have H4 := hadd_holds ev (hadd_holds ev (hadd_holds ev (hsmul_holds ev des.c40 p4a)
    (hsmul_holds ev des.c31 p4b)) (hadd_holds ev (hsmul_holds ev des.c22 p4c) (hsmul_holds ev des.c13 p4d)))
    (hsmul_holds ev des.c04 p4e)
  have cm := fun {x y : CAF} {v w : ℂ} (hx : x.Holds ev v) (hy : y.Holds ev w) => cmul_holds ev hx hy
  rw [eW, eD, eS] at cm
  have HN := cadd_holds ev (cm (ofH_holds ev hW) (conjLin_holds c z h des.nWW des.nWDb))
    (cm (ofH_holds ev hD) (conjLin_holds c z h des.nDWb des.nDD))
  have sm := fun {x : CAF} {v : ℂ} (hx : x.Holds ev v) => smulS_holds ev c.s hx
  rw [eS, eW, eD] at sm
  have HQ := cadd_holds ev (cadd_holds ev (csmul_holds ev U4 (cadd_holds ev (ofH_holds ev H2) HN))
    (csmul_holds ev U2 (sm (ofH_holds ev H3)))) (sm (sm (ofH_holds ev H4)))
  have hS : (((c.s : ℝ) + ev.ds : ℝ) : ℂ) = ((vS z : ℝ) : ℂ) := by
    simp [ev, envOf, dS]
  rw [hS] at HQ
  exact HQ
lemma env_lin_split (q : CAF) (ev : Env) (d0 d1 d2 d3 : ℝ) (h1 : ev.dW = ⟨d0, d1⟩) (h2 : ev.dD = ⟨d2, d3⟩) :
    (conj q.c.val * q.lin ev).re =
      (gdot q.c (gadd q.aW q.aWb)).val * d0 + (gdot q.c (gitimes (gsub q.aW q.aWb))).val * d1 +
      (gdot q.c (gadd q.aD q.aDb)).val * d2 + (gdot q.c (gitimes (gsub q.aD q.aDb))).val * d3 +
      (gdot q.c q.aS).val * ev.ds := by
  have hW : ev.dW = (d0 : ℂ) + (d1 : ℂ) * I := by rw [h1]; apply Complex.ext <;> simp
  have hD : ev.dD = (d2 : ℂ) + (d3 : ℂ) * I := by rw [h2]; apply Complex.ext <;> simp
  simp only [gdot_val, gadd_val, gitimes_val, gsub_val]
  unfold CAF.lin
  rw [hW, hD]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im]
  ring
lemma sq_bound_upper {a L E : ℂ} {cb l e : ℝ} (hc : ‖a‖ ≤ cb) (hL : ‖L‖ ≤ l) (hE : ‖E‖ ≤ e) :
    ‖a + L + E‖ ^ 2 ≤ a.re ^ 2 + a.im ^ 2 + 2 * (conj a * L).re + (2 * cb * e + (l + e) * (l + e)) := by
  have hid : ‖a + L + E‖ ^ 2 = ‖a‖ ^ 2 + 2 * (conj a * (L + E)).re + ‖L + E‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : (conj a * E).re ≤ cb * e := by
    calc (conj a * E).re ≤ ‖conj a * E‖ := Complex.re_le_norm _
      _ = ‖a‖ * ‖E‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ cb * e := mul_le_mul hc hE (norm_nonneg _) ((norm_nonneg _).trans hc)
  have hLE : ‖L + E‖ ≤ l + e := (norm_add_le _ _).trans (add_le_add hL hE)
  have hLE2 : ‖L + E‖ ^ 2 ≤ (l + e) * (l + e) := by
    rw [sq]; exact mul_le_mul hLE hLE (norm_nonneg _) ((norm_nonneg _).trans hLE)
  rw [hid, ha, mul_add, Complex.add_re]
  nlinarith
lemma inI_ctr {l h : Nat} {y : ℝ} (hy : inI l h y) :
    |Uc * y - (⟨Nat.add l h, U1⟩ : Z2).val| ≤ ((Nat.sub h l : Nat) : ℝ) := by
  obtain ⟨h1, h2⟩ := hy
  have hlh : l ≤ h := by exact_mod_cast h1.trans h2
  simp only [Z2.val, nadd, nsub, Nat.cast_add, Nat.cast_sub hlh, U1, Uc]
  push_cast
  rw [abs_le]; constructor <;> linarith
lemma inS_ctr {l h : Nat} {s : ℝ} (hs : inS l h s) :
    |Uc * s - ((Nat.add l h : Nat) : ℝ)| ≤ ((Nat.sub h l : Nat) : ℝ) := by
  obtain ⟨h1, h2⟩ := hs
  have hlh : l ≤ h := by exact_mod_cast h1.trans h2
  simp only [nadd, nsub, Nat.cast_add, Nat.cast_sub hlh, Uc]
  rw [abs_le]; constructor <;> linarith
lemma fix_ctr {y : ℝ} {sg : Bool} (hy : y = sgv sg) :
    |Uc * y - (bif sg then (⟨U1, 0⟩ : Z2) else ⟨0, U1⟩).val| ≤ ((0 : Nat) : ℝ) := by
  cases sg <;> simp [hy, sgv, Z2.val, U1, Uc]
lemma inBox_ctr {k : Nat} {sg : Bool} {b : Box} {z : Pt} (h : inBox k sg b z) :
    InCtr (centre k sg b) z := by
  obtain ⟨h0, h1, h2, hf, hs⟩ := h
  have e0 := inI_ctr h0
  have e1 := inI_ctr h1
  have e2 := inI_ctr h2
  have ef := fix_ctr hf
  have es := inS_ctr hs
  rcases k with _ | _ | _ | k
  · exact ⟨ef, e0, e1, e2, es⟩
  · exact ⟨e0, ef, e1, e2, es⟩
  · exact ⟨e0, e1, ef, e2, es⟩
  · exact ⟨e0, e1, e2, ef, es⟩
lemma inBox_s_nonneg {k : Nat} {sg : Bool} {b : Box} {z : Pt} (h : inBox k sg b z) : 0 ≤ z.s := by
  have := h.2.2.2.2.1
  have : (0 : ℝ) ≤ b.sl := Nat.cast_nonneg _
  linarith
lemma inBox_s_lt {k : Nat} {sg : Bool} {b : Box} {z : Pt} (h : inBox k sg b z)
    (hs : Nat.blt b.sh 16777216 = true) : z.s < 1 := by
  have h2 := h.2.2.2.2.2
  have : b.sh < 16777216 := by simpa [Nat.blt_eq] using hs
  have : (b.sh : ℝ) < 16777216 := by exact_mod_cast this
  linarith
lemma lowsq_le {y : Z2} {r : Nat} {x : ℝ} (h : |x - y.val| ≤ r) : (lowsq y r : ℝ) ≤ x ^ 2 := by
  unfold lowsq
  simp only [nsub, nmul]
  by_cases hr : zabs y ≤ r
  · rw [Nat.sub_eq_zero_of_le hr]; simp; positivity
  · push_neg at hr
    have hc : ((zabs y - r : Nat) : ℝ) = |y.val| - r := by
      rw [Nat.cast_sub hr.le, zabs_cast]
    have hr' : (r : ℝ) < |y.val| := by rw [← zabs_cast]; exact_mod_cast hr
    have : |y.val| - r ≤ |x| := by
      have := abs_sub_abs_le_abs_sub y.val x
      rw [abs_sub_comm] at h
      linarith
    rw [Nat.cast_mul, hc, ← sq_abs x]
    nlinarith
lemma norm_sq_pair (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
lemma piLow_le (des : Des) (c : Ctr) (z : Pt) (h : InCtr c z) :
    (piLow des c : ℝ) ≤ pval des (vW z) (vD z) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  unfold piLow pval vW vD
  rw [norm_sq_pair, norm_sq_pair]
  simp only [nadd, nmul, Nat.cast_add, Nat.cast_mul]
  have := lowsq_le h0
  have := lowsq_le h1
  have := lowsq_le h2
  have := lowsq_le h3
  have ha : (0 : ℝ) ≤ des.aPi := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ des.bPi := Nat.cast_nonneg _
  have hU : (0 : ℝ) ≤ (U4 : ℝ) := Nat.cast_nonneg _
  gcongr <;> linarith
lemma norm_le_of_holds {ev : Env} {x : CAF} {v : ℂ} (h : x.Holds ev v) :
    ‖v‖ ≤ gabs x.c + cell ev.rW ev.rD ev.rs x + x.e := by
  have e1 : v = x.c.val + x.lin ev + (v - (x.c.val + x.lin ev)) := by ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (gabs_ge _) (CAF.lin_le ev x))) h)
lemma testA0_sound (des : Des) (c : Ctr) (z : Pt) (h : InCtr c z) (ht : testA0 des c = true) :
    ‖qval des (vW z) (vD z) (vS z)‖ ≤ pval des (vW z) (vD z) := by
  have hq := norm_le_of_holds (q_holds des c z h)
  have ht' : qbar c (qAF des c) ≤ piLow des c := by simpa [testA0] using ht
  have ht'' : (qbar c (qAF des c) : ℝ) ≤ piLow des c := by exact_mod_cast ht'
  refine hq.trans (le_trans ?_ (ht''.trans (piLow_le des c z h)))
  simp [qbar, envOf]
def accVal (a : Acc) (d0 d1 d2 d3 ds : ℝ) : ℝ :=
  a.lb.val + a.g0.val * d0 + a.g1.val * d1 + a.g2.val * d2 + a.g3.val * d3 + a.gs.val * ds
lemma sat_facetAt {fac : List Facet} {z : Pt} (h : ∀ f ∈ fac, sat f z) (i : Nat) : sat (facetAt fac i) z := by
  unfold facetAt
  rw [List.getD_eq_getElem?_getD]
  cases hh : fac[i]? with
  | none => simp [sat, Z2.val]
  | some f => simpa using h f (List.mem_of_getElem? hh)
lemma tdot_split (c : Ctr) (f : Facet) (z : Pt) (h : InCtr c z) :
    f.t0.val * (Uc * z.y0) + f.t1.val * (Uc * z.y1) + f.t2.val * (Uc * z.y2) + f.t3.val * (Uc * z.y3) =
      (tdot c f).val + (f.t0.val * (Uc * z.y0 - c.y0.val) + f.t1.val * (Uc * z.y1 - c.y1.val) +
        f.t2.val * (Uc * z.y2 - c.y2.val) + f.t3.val * (Uc * z.y3 - c.y3.val)) ∧
    |f.t0.val * (Uc * z.y0 - c.y0.val) + f.t1.val * (Uc * z.y1 - c.y1.val) +
        f.t2.val * (Uc * z.y2 - c.y2.val) + f.t3.val * (Uc * z.y3 - c.y3.val)| ≤ (tabs c f : ℝ) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  refine ⟨by simp [tdot]; ring, ?_⟩
  simp only [tabs, nadd, nmul, Nat.cast_add, Nat.cast_mul, zabs_cast]
  have m : ∀ (a d : ℝ) (r : Nat), |d| ≤ r → |a * d| ≤ |a| * r := fun a d r hd => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (m _ _ _ h0) (m _ _ _ h1))) (m _ _ _ h2))) (m _ _ _ h3) |>.trans (le_of_eq ?_)
  ring
lemma accStep_le (des : Des) (fac : List Facet) (c : Ctr) (z : Pt) (h : InCtr c z)
    (hs : ∀ f ∈ fac, sat f z) (a : Acc) (im : Nat × Nat) :
    accVal (accStep des fac c a im) (Uc * z.y0 - c.y0.val) (Uc * z.y1 - c.y1.val) (Uc * z.y2 - c.y2.val)
      (Uc * z.y3 - c.y3.val) (vS z - c.s) ≤
    accVal a (Uc * z.y0 - c.y0.val) (Uc * z.y1 - c.y1.val) (Uc * z.y2 - c.y2.val)
      (Uc * z.y3 - c.y3.val) (vS z - c.s) := by
  set f := facetAt fac im.1
  have hf : sat f z := sat_facetAt hs im.1
  obtain ⟨e1, e2⟩ := tdot_split c f z h
  have hds : |vS z - c.s| ≤ c.rs := h.2.2.2.2
  set T := f.t0.val * (Uc * z.y0 - c.y0.val) + f.t1.val * (Uc * z.y1 - c.y1.val) +
        f.t2.val * (Uc * z.y2 - c.y2.val) + f.t3.val * (Uc * z.y3 - c.y3.val) with hT
  have hprod : |(vS z - c.s) * T| ≤ c.rs * tabs c f := by
    rw [abs_mul]; exact mul_le_mul hds e2 (abs_nonneg _) (Nat.cast_nonneg _)
  have hsat : vS z * ((tdot c f).val + T) ≤ (f.b : ℝ) * 2097152 := by
    have := hf; unfold sat at this; rw [e1] at this; exact this
  have hlam : (0 : ℝ) ≤ ((im.2 * des.k0 : Nat) : ℝ) := Nat.cast_nonneg _
  have key : 0 ≤ (f.b : ℝ) * 2097152 - (c.s : ℝ) * (tdot c f).val + (c.rs : ℝ) * (tabs c f) -
      (c.s : ℝ) * T - (tdot c f).val * (vS z - c.s) := by
    have := neg_abs_le ((vS z - c.s) * T)
    nlinarith
  have hval : accVal (accStep des fac c a im) (Uc * z.y0 - c.y0.val) (Uc * z.y1 - c.y1.val)
      (Uc * z.y2 - c.y2.val) (Uc * z.y3 - c.y3.val) (vS z - c.s) =
      accVal a (Uc * z.y0 - c.y0.val) (Uc * z.y1 - c.y1.val) (Uc * z.y2 - c.y2.val)
        (Uc * z.y3 - c.y3.val) (vS z - c.s) -
      ((im.2 * des.k0 : Nat) : ℝ) * ((f.b : ℝ) * 2097152 - (c.s : ℝ) * (tdot c f).val +
        (c.rs : ℝ) * (tabs c f) - (c.s : ℝ) * T - (tdot c f).val * (vS z - c.s)) := by
    simp only [accVal, accStep, zsub_val, zadd_val, zsmul_val]
    simp only [Z2.val, nadd, nmul, Nat.cast_add, Nat.cast_mul, hT]
    simp only [f]
    ring
  rw [hval]
  nlinarith [mul_nonneg hlam key]
lemma accFold_le (des : Des) (fac : List Facet) (c : Ctr) (z : Pt) (h : InCtr c z)
    (hs : ∀ f ∈ fac, sat f z) : ∀ (mult : List (Nat × Nat)) (a : Acc),
    accVal (accFold des fac c mult a) (Uc * z.y0 - c.y0.val) (Uc * z.y1 - c.y1.val) (Uc * z.y2 - c.y2.val)
      (Uc * z.y3 - c.y3.val) (vS z - c.s) ≤
    accVal a (Uc * z.y0 - c.y0.val) (Uc * z.y1 - c.y1.val) (Uc * z.y2 - c.y2.val)
      (Uc * z.y3 - c.y3.val) (vS z - c.s)
  | [], a => le_rfl
  | im :: rest, a => (accFold_le des fac c z h hs rest _).trans (accStep_le des fac c z h hs a im)
lemma accOK_sound (c : Ctr) (z : Pt) (h : InCtr c z) (a : Acc) (ha : accOK c a = true) :
    0 ≤ accVal a (Uc * z.y0 - c.y0.val) (Uc * z.y1 - c.y1.val) (Uc * z.y2 - c.y2.val)
      (Uc * z.y3 - c.y3.val) (vS z - c.s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have ha' : (a.lb.n : ℝ) + ((zabs a.g0 : ℝ) * c.r0 + (zabs a.g1 : ℝ) * c.r1 +
      ((zabs a.g2 : ℝ) * c.r2 + (zabs a.g3 : ℝ) * c.r3) + (zabs a.gs : ℝ) * c.rs) ≤ a.lb.p := by
    have := ha; simp only [accOK, Nat.ble_eq] at this
    exact_mod_cast this
  simp only [zabs_cast] at ha'
  have m : ∀ (g d : ℝ) (r : Nat), |d| ≤ r → -(|g| * r) ≤ g * d := fun g d r hd => by
    have := neg_abs_le (g * d)
    rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg g)]
  have := m a.g0.val _ _ h0
  have := m a.g1.val _ _ h1
  have := m a.g2.val _ _ h2
  have := m a.g3.val _ _ h3
  have := m a.gs.val _ _ h4
  unfold accVal
  simp only [Z2.val] at *
  linarith
lemma p6_cast (des : Des) (c : Ctr) : (p6 des c : ℝ) =
    (U4 : ℝ) * ((des.aPi : ℝ) * (c.y0.val ^ 2 + c.y1.val ^ 2) + (des.bPi : ℝ) * (c.y2.val ^ 2 + c.y3.val ^ 2)) := by
  simp only [p6, nadd, nmul, Nat.cast_add, Nat.cast_mul, zabs_cast]
  simp only [← sq, sq_abs]
lemma testB_alg {nq P B Qd re im lin rem : ℝ} (hup : nq ≤ re ^ 2 + im ^ 2 + 2 * lin + rem)
    (hchain : 0 ≤ P ^ 2 - (re ^ 2 + im ^ 2 + rem) + 2 * P * B - 2 * lin) (hp0 : 0 ≤ P) (hq0 : 0 ≤ Qd) :
    nq ≤ (P + B + Qd) ^ 2 := by
  nlinarith [sq_nonneg (B + Qd), mul_nonneg hp0 hq0]
lemma testB0_sound (des : Des) (fac : List Facet) (mult : List (Nat × Nat)) (c : Ctr) (z : Pt)
    (h : InCtr c z) (hs : ∀ f ∈ fac, sat f z) (ht : testB0 des fac mult c = true) :
    ‖qval des (vW z) (vD z) (vS z)‖ ≤ pval des (vW z) (vD z) := by
  have hpos := accOK_sound c z h _ ht
  have hfold := accFold_le des fac c z h hs mult (acc0 des c (qAF des c) (p6 des c))
  have hQ := q_holds des c z h
  have hup := sq_bound_upper (L := (qAF des c).lin (envOf c z h))
    (E := qval des (vW z) (vD z) (vS z) - ((qAF des c).c.val + (qAF des c).lin (envOf c z h)))
    (gabs_ge (qAF des c).c) (CAF.lin_le (envOf c z h) (qAF des c)) hQ
  have hrw : (qAF des c).c.val + (qAF des c).lin (envOf c z h) +
      (qval des (vW z) (vD z) (vS z) - ((qAF des c).c.val + (qAF des c).lin (envOf c z h))) =
      qval des (vW z) (vD z) (vS z) := by ring
  rw [hrw] at hup
  have e1 : (envOf c z h).rW = absUp c.r0 c.r1 := rfl
  have e2 : (envOf c z h).rD = absUp c.r2 c.r3 := rfl
  have e3 : (envOf c z h).rs = c.rs := rfl
  rw [e1, e2, e3] at hup
  have hW : (envOf c z h).dW = ⟨Uc * z.y0 - c.y0.val, Uc * z.y1 - c.y1.val⟩ := by
    apply Complex.ext <;> simp [envOf, dW, vW, cW_val]
  have hD : (envOf c z h).dD = ⟨Uc * z.y2 - c.y2.val, Uc * z.y3 - c.y3.val⟩ := by
    apply Complex.ext <;> simp [envOf, dD, vD, cD_val]
  have hsplit := env_lin_split (qAF des c) (envOf c z h) _ _ _ _ hW hD
  have hds : (envOf c z h).ds = vS z - c.s := rfl
  rw [hds] at hsplit
  have hP : pval des (vW z) (vD z) = (p6 des c : ℝ) +
      (U4 : ℝ) * (2 * des.aPi * (c.y0.val * (Uc * z.y0 - c.y0.val) + c.y1.val * (Uc * z.y1 - c.y1.val)) +
        2 * des.bPi * (c.y2.val * (Uc * z.y2 - c.y2.val) + c.y3.val * (Uc * z.y3 - c.y3.val))) +
      (U4 : ℝ) * (des.aPi * ((Uc * z.y0 - c.y0.val) ^ 2 + (Uc * z.y1 - c.y1.val) ^ 2) +
        des.bPi * ((Uc * z.y2 - c.y2.val) ^ 2 + (Uc * z.y3 - c.y3.val) ^ 2)) := by
    rw [p6_cast]; unfold pval vW vD; rw [norm_sq_pair, norm_sq_pair]; ring
  have hq0 : 0 ≤ (U4 : ℝ) * (des.aPi * ((Uc * z.y0 - c.y0.val) ^ 2 + (Uc * z.y1 - c.y1.val) ^ 2) +
        des.bPi * ((Uc * z.y2 - c.y2.val) ^ 2 + (Uc * z.y3 - c.y3.val) ^ 2)) := by positivity
  have hp0 : (0 : ℝ) ≤ p6 des c := Nat.cast_nonneg _
  have hpv : 0 ≤ pval des (vW z) (vD z) := by unfold pval; positivity
  have hlb : (acc0 des c (qAF des c) (p6 des c)).lb.val = (p6 des c : ℝ) ^ 2 -
      ((qAF des c).c.val.re ^ 2 + (qAF des c).c.val.im ^ 2 + (2 * (gabs (qAF des c).c : ℝ) * (qAF des c).e +
        ((cell (absUp c.r0 c.r1) (absUp c.r2 c.r3) c.rs (qAF des c) : ℝ) + (qAF des c).e) *
        ((cell (absUp c.r0 c.r1) (absUp c.r2 c.r3) c.rs (qAF des c) : ℝ) + (qAF des c).e))) := by
    simp only [acc0, remB, Z2.val, nadd, nmul, Nat.cast_add, Nat.cast_mul, adiff_cast, Nat.cast_ofNat,
      G4.val_re, G4.val_im, abs_mul_abs_self]
    ring
  have hacc : accVal (acc0 des c (qAF des c) (p6 des c)) (Uc * z.y0 - c.y0.val) (Uc * z.y1 - c.y1.val)
      (Uc * z.y2 - c.y2.val) (Uc * z.y3 - c.y3.val) (vS z - c.s) =
      (p6 des c : ℝ) ^ 2 - ((qAF des c).c.val.re ^ 2 + (qAF des c).c.val.im ^ 2 +
        (2 * (gabs (qAF des c).c : ℝ) * (qAF des c).e +
        ((cell (absUp c.r0 c.r1) (absUp c.r2 c.r3) c.rs (qAF des c) : ℝ) + (qAF des c).e) *
        ((cell (absUp c.r0 c.r1) (absUp c.r2 c.r3) c.rs (qAF des c) : ℝ) + (qAF des c).e))) +
      2 * (p6 des c : ℝ) * ((U4 : ℝ) * (2 * des.aPi * (c.y0.val * (Uc * z.y0 - c.y0.val) +
        c.y1.val * (Uc * z.y1 - c.y1.val)) + 2 * des.bPi * (c.y2.val * (Uc * z.y2 - c.y2.val) +
        c.y3.val * (Uc * z.y3 - c.y3.val)))) -
      2 * (conj (qAF des c).c.val * (qAF des c).lin (envOf c z h)).re := by
    rw [hsplit]
    unfold accVal
    rw [hlb]
    simp only [acc0, zsub_val, zsmul_val]
    simp only [Z2.val, nmul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
    ring
  have hchain := hfold.trans' hpos
  rw [hacc] at hchain
  have hG := testB_alg hup hchain hp0 hq0
  rw [← hP] at hG
  exact norm_le_of_sq (norm_nonneg _) hpv hG
lemma wlo_le (c : Ctr) (f : Facet) (z : Pt) (h : InCtr c z) :
    (wlo c f).val ≤ f.t0.val * (Uc * z.y0) + f.t1.val * (Uc * z.y1) + f.t2.val * (Uc * z.y2) + f.t3.val * (Uc * z.y3) := by
  obtain ⟨e1, e2⟩ := tdot_split c f z h
  rw [e1]
  have : (wlo c f).val = (tdot c f).val - tabs c f := by
    simp [wlo, Z2.val]; ring
  rw [this]
  linarith [neg_abs_le (f.t0.val * (Uc * z.y0 - c.y0.val) + f.t1.val * (Uc * z.y1 - c.y1.val) +
        f.t2.val * (Uc * z.y2 - c.y2.val) + f.t3.val * (Uc * z.y3 - c.y3.val))]
lemma wlo_pos_val {w : Z2} (h : Nat.blt w.n w.p = true) : ((Nat.sub w.p w.n : Nat) : ℝ) = w.val ∧ 0 < w.p - w.n := by
  have h' : w.n < w.p := by simpa [Nat.blt_eq] using h
  refine ⟨?_, by omega⟩
  simp [Z2.val, Nat.cast_sub h'.le]
lemma testOut_sound (fac : List Facet) (k : Nat) (sg : Bool) (i : Nat) (b : Box) (z : Pt)
    (hb : inBox k sg b z) (hs : ∀ f ∈ fac, sat f z) (ht : testOut fac k sg i b = true) : False := by
  have hc := inBox_ctr hb
  set f := facetAt fac i
  have hf : sat f z := sat_facetAt hs i
  simp only [testOut, Bool.and_eq_true] at ht
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨hw, -⟩ := wlo_pos_val h1
  have h2' : (f.b : ℝ) * 1048576 < (b.sl : ℝ) * ((Nat.sub (wlo (centre k sg b) f).p (wlo (centre k sg b) f).n : Nat) : ℝ) := by
    have := h2; simp only [Nat.blt_eq, nmul] at this; exact_mod_cast this
  rw [hw] at h2'
  have hle := wlo_le _ f z hc
  have hs0 := inBox_s_nonneg hb
  have hsl : (b.sl : ℝ) ≤ 16777216 * z.s := hb.2.2.2.2.1
  have hwpos : 0 < (wlo (centre k sg b) f).val := by
    have : (0 : ℝ) ≤ (f.b : ℝ) * 1048576 := by positivity
    have hsl0 : (0 : ℝ) ≤ b.sl := Nat.cast_nonneg _
    by_contra hneg; push_neg at hneg
    nlinarith
  unfold sat at hf
  unfold vS at hf
  have : (b.sl : ℝ) * (wlo (centre k sg b) f).val ≤ 16777216 * z.s *
      (f.t0.val * (Uc * z.y0) + f.t1.val * (Uc * z.y1) + f.t2.val * (Uc * z.y2) + f.t3.val * (Uc * z.y3)) := by
    have hsl0 : (0 : ℝ) ≤ b.sl := Nat.cast_nonneg _
    calc (b.sl : ℝ) * (wlo (centre k sg b) f).val ≤ 16777216 * z.s * (wlo (centre k sg b) f).val :=
          mul_le_mul_of_nonneg_right hsl hwpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  simp only [Uc] at hf this
  nlinarith
lemma clipVal_ge (fb ww : Nat) (hw : 0 < ww) : fb * 1048576 ≤ ww * clipVal fb ww := by
  unfold clipVal
  simp only [nadd, nmul, nsub, ndiv]
  have h1 := Nat.div_add_mod (fb * 1048576 + ww - 1) ww
  have h2 := Nat.mod_lt (fb * 1048576 + ww - 1) hw
  set q := (fb * 1048576 + ww - 1) / ww
  set r := (fb * 1048576 + ww - 1) % ww
  omega
lemma clip_sound (fac : List Facet) (k : Nat) (sg : Bool) (i : Nat) (b b' : Box) (z : Pt)
    (hb : inBox k sg b z) (hs : ∀ f ∈ fac, sat f z) (hc : clipBox fac k sg i b = some b') : inBox k sg b' z := by
  have hcz := inBox_ctr hb
  have hf : sat (facetAt fac i) z := sat_facetAt hs i
  unfold clipBox at hc
  cases h1 : Nat.blt (wlo (centre k sg b) (facetAt fac i)).n (wlo (centre k sg b) (facetAt fac i)).p
  · simp [h1] at hc
  · simp only [h1, cond_true, Option.some.injEq] at hc
    subst hc
    obtain ⟨hw, hwp⟩ := wlo_pos_val h1
    set ww := Nat.sub (wlo (centre k sg b) (facetAt fac i)).p (wlo (centre k sg b) (facetAt fac i)).n
    have hcv := clipVal_ge (facetAt fac i).b ww hwp
    have hcv' : ((facetAt fac i).b : ℝ) * 1048576 ≤ (ww : ℝ) * (clipVal (facetAt fac i).b ww : ℝ) := by exact_mod_cast hcv
    have hle := wlo_le _ (facetAt fac i) z hcz
    have hs0 := inBox_s_nonneg hb
    unfold sat vS at hf
    have hwpos : (0 : ℝ) < ww := by exact_mod_cast hwp
    have key : 16777216 * z.s ≤ (clipVal (facetAt fac i).b ww : ℝ) := by
      rw [← hw] at hle
      have : 16777216 * z.s * ww ≤ ((facetAt fac i).b : ℝ) * 1048576 := by
        have := mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num [Uc]) hs0 : (0 : ℝ) ≤ Uc * z.s)
        simp only [Uc] at this hf
        nlinarith
      nlinarith
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hb
    refine ⟨a0, a1, a2, a3, a4, ?_⟩
    simp only
    cases h2 : Nat.ble (clipVal (facetAt fac i).b ww) b.sh
    · simpa using a5
    · simpa using key
lemma split_sound (d : Nat) (k : Nat) (sg : Bool) (b : Box) (z : Pt) (hb : inBox k sg b z) :
    inBox k sg (splitBox d b).1 z ∨ inBox k sg (splitBox d b).2 z := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hb
  have hI : ∀ {l h : Nat} {y : ℝ}, inI l h y → inI l ((l + h) / 2) y ∨ inI ((l + h) / 2) h y := by
    intro l h y hy
    by_cases hm : 16777216 * (y + 1) ≤ (((l + h) / 2 : Nat) : ℝ)
    · exact Or.inl ⟨hy.1, hm⟩
    · exact Or.inr ⟨(not_le.1 hm).le, hy.2⟩
  have hS : ∀ {l h : Nat} {y : ℝ}, inS l h y → inS l ((l + h) / 2) y ∨ inS ((l + h) / 2) h y := by
    intro l h y hy
    by_cases hm : 16777216 * y ≤ (((l + h) / 2 : Nat) : ℝ)
    · exact Or.inl ⟨hy.1, hm⟩
    · exact Or.inr ⟨(not_le.1 hm).le, hy.2⟩
  rcases d with _ | _ | _ | d
  · rcases hI a0 with h | h
    · exact Or.inl ⟨h, a1, a2, a3, a4⟩
    · exact Or.inr ⟨h, a1, a2, a3, a4⟩
  · rcases hI a1 with h | h
    · exact Or.inl ⟨a0, h, a2, a3, a4⟩
    · exact Or.inr ⟨a0, h, a2, a3, a4⟩
  · rcases hI a2 with h | h
    · exact Or.inl ⟨a0, a1, h, a3, a4⟩
    · exact Or.inr ⟨a0, a1, h, a3, a4⟩
  · rcases hS a4 with h | h
    · exact Or.inl ⟨a0, a1, a2, a3, h⟩
    · exact Or.inr ⟨a0, a1, a2, a3, h⟩
lemma boxEq_eq {a b : Box} (h : boxEq a b = true) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  simp only [boxEq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  subst h0 h1 h2 h3 h4 h5 h6 h7
  rfl
lemma good_empty (des : Des) (fac : List Facet) (k : Nat) (sg : Bool) : Good des fac k sg emptyBox := by
  intro z hz
  have h := hz.2.2.2.2
  simp [emptyBox, inS] at h
  linarith [h.1, h.2]
theorem check_sound (des : Des) (fac F : List Facet) (k : Nat) (sg : Bool) (refs : List Box)
    (hsub : ∀ f ∈ fac, f ∈ F) (hrefs : ∀ b ∈ refs, Good des F k sg b) :
    ∀ (t : Tree) (b : Box), check des fac k sg refs t b = true → Good des F k sg b
  | .split d t1 t2, b, h => by
    simp only [check, Bool.and_eq_true] at h
    intro z hz hs
    rcases split_sound d k sg b z hz with h1 | h1
    · exact check_sound des fac F k sg refs hsub hrefs t1 _ h.1 z h1 hs
    · exact check_sound des fac F k sg refs hsub hrefs t2 _ h.2 z h1 hs
  | .clip i t, b, h => by
    intro z hz hs
    have hs' : ∀ f ∈ fac, sat f z := fun f hf => hs f (hsub f hf)
    simp only [check] at h
    cases hc : clipBox fac k sg i b with
    | none => simp [hc] at h
    | some b' =>
      simp only [hc] at h
      exact check_sound des fac F k sg refs hsub hrefs t b' h z (clip_sound fac k sg i b b' z hz hs' hc) hs
  | .leafA, b, h => by
    intro z hz hs
    simp only [check, testA, Bool.and_eq_true] at h
    exact ⟨inBox_s_lt hz h.1, testA0_sound des _ z (inBox_ctr hz) h.2⟩
  | .leafB m, b, h => by
    intro z hz hs
    have hs' : ∀ f ∈ fac, sat f z := fun f hf => hs f (hsub f hf)
    simp only [check, testB, Bool.and_eq_true] at h
    exact ⟨inBox_s_lt hz h.1, testB0_sound des fac m _ z (inBox_ctr hz) hs' h.2⟩
  | .out i, b, h => by
    intro z hz hs
    have hs' : ∀ f ∈ fac, sat f z := fun f hf => hs f (hsub f hf)
    exact (testOut_sound fac k sg i b z hz hs' h).elim
  | .ref j, b, h => by
    simp only [check] at h
    rw [← boxEq_eq h]
    rw [List.getD_eq_getElem?_getD]
    cases hh : refs[j]? with
    | none => exact good_empty des F k sg
    | some b' => exact hrefs b' (List.mem_of_getElem? hh)
def checkItems (des : Des) (fac : List Facet) (k : Nat) (sg : Bool) : List (Tree × Box) → Bool
  | [] => true
  | it :: rest => check des fac k sg [] it.1 it.2 && checkItems des fac k sg rest
theorem checkItems_sound (des : Des) (fac F : List Facet) (k : Nat) (sg : Bool) (hsub : ∀ f ∈ fac, f ∈ F) :
    ∀ (items : List (Tree × Box)), checkItems des fac k sg items = true → ∀ it ∈ items, Good des F k sg it.2
  | [], _, it, hit => by simp at hit
  | it' :: rest, h, it, hit => by
    simp only [checkItems, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hit with rfl | hit
    · exact check_sound des fac F k sg [] hsub (by simp) _ _ h.1
    · exact checkItems_sound des fac F k sg hsub rest h.2 it hit
def pickL {α : Type} : List α → Nat → List Nat → List α
  | [], _, _ => []
  | _, _, [] => []
  | x :: xs, pos, i :: is => bif Nat.beq pos i then x :: pickL xs (pos + 1) is else pickL xs (pos + 1) (i :: is)
theorem pickL_sub {α : Type} : ∀ (l : List α) (pos : Nat) (idx : List Nat), ∀ y ∈ pickL l pos idx, y ∈ l
  | [], _, _, y, hy => by simp [pickL] at hy
  | x :: xs, pos, [], y, hy => by simp [pickL] at hy
  | x :: xs, pos, i :: is, y, hy => by
    simp only [pickL] at hy
    cases h : Nat.beq pos i
    · simp only [h, cond_false] at hy
      exact List.mem_cons_of_mem _ (pickL_sub xs _ _ y hy)
    · simp only [h, cond_true] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (pickL_sub xs _ _ y hy)
lemma good_mono {des : Des} {fac fac' : List Facet} {k : Nat} {sg : Bool} {b : Box}
    (h : Good des fac k sg b) (hsub : ∀ f ∈ fac, f ∈ fac') : Good des fac' k sg b :=
  fun z hz hs => h z hz (fun f hf => hs f (hsub f hf))
end
def desK4 : Des :=
  ⟨⟨0, 25510000000⟩,
   ⟨0, 16820800000⟩,
   ⟨0, 1184400000⟩,
   ⟨0, 230904800000⟩,
   ⟨589200000, 0⟩,
   ⟨0, 6482400000⟩,
   ⟨0, 6963600000⟩,
   ⟨1204927900000, 0⟩,
   ⟨223857200000, 0⟩,
   ⟨140849000000, 0⟩,
   ⟨0, 463061200000⟩,
   ⟨15019100000, 0⟩,
   ⟨0, 4087600000⟩,
   ⟨1574000000, 0⟩,
   ⟨0, 2439600000⟩,
   ⟨0, 74000000⟩,
   238537614600,
   10419895800,
   134799733335753198973335075435098153368185722112702862405518051246080000000000000000000000⟩
end Goldbach.Linnik4.MCore

namespace Goldbach.Linnik4.MCore.ShortTree
def a := Tree.leafA
def b := Tree.leafB []
def c := Tree.clip
def k := Tree.out
def u := Tree.split 0
def v := Tree.split 1
def w := Tree.split 2
def x := Tree.split 3
def f (i0 m0 : Nat) := Tree.leafB [(i0,m0)]
def g (i0 m0 i1 m1 : Nat) := Tree.leafB [(i0,m0),(i1,m1)]
def h (i0 m0 i1 m1 i2 m2 : Nat) := Tree.leafB [(i0,m0),(i1,m1),(i2,m2)]
def j (i0 m0 i1 m1 i2 m2 i3 m3 : Nat) := Tree.leafB [(i0,m0),(i1,m1),(i2,m2),(i3,m3)]
end Goldbach.Linnik4.MCore.ShortTree
