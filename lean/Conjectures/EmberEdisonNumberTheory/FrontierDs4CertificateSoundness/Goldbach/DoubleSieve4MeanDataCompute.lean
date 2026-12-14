import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4SignAuxCompute

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4MeanDataCompute (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

noncomputable section

structure DQ where
  p : Nat
  n : Nat
  d : Nat

def qmk (p n d : Nat) : DQ := DQ.mk (Nat.sub p n) (Nat.sub n p) d

def qadd (a b : DQ) : DQ :=
  @Bool.rec (fun _ => DQ)
    (@Bool.rec (fun _ => DQ)
      (qmk (Nat.add (Nat.mul a.p b.d) (Nat.mul b.p a.d)) (Nat.add (Nat.mul a.n b.d) (Nat.mul b.n a.d))
        (Nat.mul a.d b.d))
      a (Nat.beq b.d (nat_lit 0)))
    b (Nat.beq a.d (nat_lit 0))

def qneg (a : DQ) : DQ := DQ.mk a.n a.p a.d

def qsub (a b : DQ) : DQ := qadd a (qneg b)

def qmul (a b : DQ) : DQ :=
  DQ.mk (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n)) (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p))
    (Nat.mul a.d b.d)

def qinv (a : DQ) : DQ :=
  @Bool.rec (fun _ => DQ) (DQ.mk (nat_lit 0) a.d (Nat.sub a.n a.p)) (DQ.mk a.d (nat_lit 0) (Nat.sub a.p a.n))
    (Nat.ble a.n a.p)

def qdiv (a b : DQ) : DQ := qmul a (qinv b)

def qabs (a : DQ) : DQ := DQ.mk (Nat.add (Nat.sub a.p a.n) (Nat.sub a.n a.p)) (nat_lit 0) a.d

def qfloor (D : Nat) (a : DQ) : Nat × Nat :=
  (Nat.div (Nat.mul (Nat.sub a.p a.n) D) a.d,
    Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.sub a.n a.p) D) a.d) (nat_lit 1)) a.d)

def qprodMap (g : Nat → DQ) (l : List Nat) : DQ :=
  @List.rec Nat (fun _ => DQ) (DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (fun x _ ih => qmul (g x) ih) l

def qsumMap (g : Nat → DQ) (l : List Nat) : DQ :=
  @List.rec Nat (fun _ => DQ) (DQ.mk (nat_lit 0) (nat_lit 0) (nat_lit 1)) (fun x _ ih => qadd (g x) ih) l

def qerr : DQ := DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 1000000)

def ds4Lane : Nat := (nat_lit 4835703278458516698824704)

def ds4Nth2 (l : List (List Nat)) : Nat → List Nat :=
  @List.rec (List Nat) (fun _ => Nat → List Nat) (fun _ => [])
    (fun x _ ih i => @Nat.rec (fun _ => List Nat) x (fun j _ => ih j) i) l

def gridF (G : List (List Nat)) (i : Nat) : Nat :=
  Nat.mod
    (Nat.shiftRight
      (ds4Nth (ds4Nth2 G (Nat.div (Nat.sub i (nat_lit 10624)) (nat_lit 4096)))
        (Nat.mod (Nat.div (Nat.sub i (nat_lit 10624)) (nat_lit 256)) (nat_lit 16)))
      (Nat.mul (nat_lit 82) (Nat.mod (Nat.sub i (nat_lit 10624)) (nat_lit 256))))
    ds4Lane

def qgv (G : List (List Nat)) (i : Nat) : DQ :=
  DQ.mk (Nat.mul (nat_lit 82048) (gridF G i)) (nat_lit 0) (Nat.mul (nat_lit 1000000000000000000000000) i)

def qlogLo (m : Nat) : DQ :=
  DQ.mk (Nat.add (Nat.mul (nat_lit 6) (Nat.mul (Nat.add (Nat.mul (nat_lit 2) m) (nat_lit 1)) (Nat.add (Nat.mul (nat_lit 2) m) (nat_lit 1))))
      (nat_lit 2)) (nat_lit 0)
    (Nat.mul (nat_lit 3) (Nat.mul (Nat.add (Nat.mul (nat_lit 2) m) (nat_lit 1))
      (Nat.mul (Nat.add (Nat.mul (nat_lit 2) m) (nat_lit 1)) (Nat.add (Nat.mul (nat_lit 2) m) (nat_lit 1)))))

def ds4W2 (m : Nat) : Nat := Nat.mul (nat_lit 4) (Nat.mul m (Nat.add m (nat_lit 1)))

def qlogHi (m : Nat) : DQ :=
  DQ.mk
    (Nat.add (Nat.add (Nat.mul (nat_lit 30) (Nat.mul (Nat.add (ds4W2 m) (nat_lit 1)) (ds4W2 m)))
      (Nat.mul (nat_lit 10) (ds4W2 m))) (nat_lit 6)) (nat_lit 0)
    (Nat.mul (nat_lit 15) (Nat.mul (Nat.mul (Nat.add (Nat.mul (nat_lit 2) m) (nat_lit 1)) (Nat.add (ds4W2 m) (nat_lit 1))) (ds4W2 m)))

def qxHi (m : Nat) : DQ :=
  DQ.mk (Nat.add (Nat.mul (nat_lit 5) (ds4W2 m)) (nat_lit 3)) (nat_lit 0)
    (Nat.mul (nat_lit 15) (Nat.mul (Nat.add (ds4W2 m) (nat_lit 1)) (ds4W2 m)))

def ds4LenN (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) (nat_lit 0) (fun _ _ ih => Nat.add ih (nat_lit 1)) l

def nodeN (S : Nat) (ms : List Nat) : Nat :=
  Nat.mul (Nat.sub (Nat.sub (Nat.mul (nat_lit 2) S) (Nat.mul (nat_lit 2) (ds4SumN ms))) (ds4LenN ms))
    (Nat.div (nat_lit 82048) (Nat.mul (nat_lit 2) S))

def uncFp (G : List (List Nat)) (i : Nat) : DQ :=
  qadd (qmul (qabs (qsub (qgv G (Nat.sub i (nat_lit 10624))) (qgv G i))) (DQ.mk (nat_lit 82048) (nat_lit 0) i))
    (DQ.mk (nat_lit 164096) (nat_lit 0) (Nat.mul (nat_lit 1000000) i))

def uncSx (S : Nat) (ms : List Nat) : DQ :=
  qmul (qprodMap qlogHi ms) (qsumMap (fun m => qdiv (qxHi m) (qmul (DQ.mk S (nat_lit 0) (nat_lit 1)) (qlogHi m))) ms)

def uncRem (S : Nat) (ms : List Nat) : DQ :=
  DQ.mk (Nat.mul (nat_lit 150) (ds4LenN ms)) (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 24) (Nat.mul S S)) (ds4ProdN ms))

def uncutQ (G : List (List Nat)) (S : Nat) (ms : List Nat) : DQ × DQ :=
  (qsub (qsub (qmul (qsub (qgv G (nodeN S ms)) qerr) (qprodMap qlogLo ms))
      (qmul (uncFp G (nodeN S ms)) (uncSx S ms))) (uncRem S ms),
    qadd (qadd (qmul (qadd (qgv G (nodeN S ms)) qerr) (qprodMap qlogHi ms))
      (qmul (uncFp G (nodeN S ms)) (uncSx S ms))) (uncRem S ms))

def volCN (k m : Nat) : DQ :=
  @Bool.rec (fun _ => DQ)
    (@Bool.rec (fun _ => DQ)
      (@Bool.rec (fun _ => DQ) (DQ.mk (nat_lit 23) (nat_lit 0) (nat_lit 24))
        (@Bool.rec (fun _ => DQ) (DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 2)) (DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 24)) (Nat.beq m (nat_lit 1)))
        (Nat.ble m (nat_lit 2)))
      (@Bool.rec (fun _ => DQ) (DQ.mk (nat_lit 5) (nat_lit 0) (nat_lit 6)) (DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 6)) (Nat.beq m (nat_lit 1)))
      (Nat.beq k (nat_lit 3)))
    (DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 2)) (Nat.beq k (nat_lit 2))

def momCN (k m : Nat) : DQ :=
  @Bool.rec (fun _ => DQ)
    (@Bool.rec (fun _ => DQ)
      (@Bool.rec (fun _ => DQ) (DQ.mk (nat_lit 28) (nat_lit 0) (nat_lit 15))
        (@Bool.rec (fun _ => DQ) (DQ.mk (nat_lit 23) (nat_lit 0) (nat_lit 30)) (DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 30)) (Nat.beq m (nat_lit 1)))
        (Nat.ble m (nat_lit 2)))
      (@Bool.rec (fun _ => DQ) (DQ.mk (nat_lit 9) (nat_lit 0) (nat_lit 8)) (DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 8)) (Nat.beq m (nat_lit 1)))
      (Nat.beq k (nat_lit 3)))
    (DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 3)) (Nat.beq k (nat_lit 2))

def cutVol (S k m : Nat) : DQ := qmul (volCN k m) (DQ.mk (nat_lit 1) (nat_lit 0) (Nat.pow S k))

def cutMom (S k m : Nat) : DQ :=
  qmul (qsub (qmul (momCN k m) (DQ.mk (nat_lit 1) (nat_lit 0) k)) (qmul (volCN k m) (DQ.mk (nat_lit 1) (nat_lit 0) (nat_lit 2))))
    (DQ.mk (nat_lit 1) (nat_lit 0) (Nat.pow S (Nat.add k (nat_lit 1))))

def cutP (S : Nat) (ms : List Nat) : DQ :=
  qprodMap (fun a => DQ.mk (Nat.mul (nat_lit 2) S) (nat_lit 0) (Nat.add (Nat.mul (nat_lit 2) a) (nat_lit 1))) ms

def cutSc (S : Nat) (ms : List Nat) : DQ :=
  qsumMap (fun a => DQ.mk (Nat.mul (nat_lit 2) S) (nat_lit 0) (Nat.add (Nat.mul (nat_lit 2) a) (nat_lit 1))) ms

def cutFps (G : List (List Nat)) (i : Nat) : DQ :=
  qmul (qsub (qgv G (Nat.sub i (nat_lit 10624))) (qgv G i)) (DQ.mk (nat_lit 82048) (nat_lit 0) i)

def cutEfp (i : Nat) : DQ := DQ.mk (nat_lit 164096) (nat_lit 0) (Nat.mul (nat_lit 1000000) i)

def cutPmax (S : Nat) (ms : List Nat) : DQ := qprodMap (fun a => DQ.mk S (nat_lit 0) a) ms
def cutSa (S : Nat) (ms : List Nat) : DQ := qsumMap (fun a => DQ.mk S (nat_lit 0) a) ms
def cutSa2 (S : Nat) (ms : List Nat) : DQ := qsumMap (fun a => DQ.mk (Nat.mul S S) (nat_lit 0) (Nat.mul a a)) ms

def cutMain (G : List (List Nat)) (S : Nat) (ms : List Nat) (m : Nat) : DQ :=
  qsub (qmul (qmul (qgv G (nodeN S ms)) (cutP S ms)) (cutVol S (ds4LenN ms) m))
    (qmul (qmul (cutP S ms) (cutMom S (ds4LenN ms) m))
      (qadd (qmul (DQ.mk (ds4LenN ms) (nat_lit 0) (nat_lit 1)) (cutFps G (nodeN S ms)))
        (qmul (qgv G (nodeN S ms)) (cutSc S ms))))

def cutErr (S : Nat) (ms : List Nat) (m : Nat) : DQ :=
  qadd (qmul qerr (qabs (qsub (qmul (cutP S ms) (cutVol S (ds4LenN ms) m))
      (qmul (qmul (cutP S ms) (cutMom S (ds4LenN ms) m)) (cutSc S ms)))))
    (qmul (qmul (qmul (cutEfp (nodeN S ms)) (DQ.mk (ds4LenN ms) (nat_lit 0) (nat_lit 1))) (cutP S ms))
      (qabs (cutMom S (ds4LenN ms) m)))

def cutRem (S : Nat) (ms : List Nat) (m : Nat) : DQ :=
  qmul (qmul (qmul (cutPmax S ms) (DQ.mk (nat_lit 1) (nat_lit 0) (Nat.mul (nat_lit 8) (Nat.mul S S)))) (cutVol S (ds4LenN ms) m))
    (qadd (qadd (DQ.mk (Nat.mul (Nat.mul (ds4LenN ms) (ds4LenN ms)) (nat_lit 150)) (nat_lit 0) (nat_lit 1))
        (qmul (DQ.mk (Nat.mul (Nat.mul (nat_lit 2) (ds4LenN ms)) (nat_lit 20)) (nat_lit 0) (nat_lit 1)) (cutSa S ms)))
      (qmul (DQ.mk (nat_lit 8) (nat_lit 0) (nat_lit 1)) (qadd (qmul (cutSa S ms) (cutSa S ms)) (cutSa2 S ms))))

def cutQ (G : List (List Nat)) (S : Nat) (ms : List Nat) (m : Nat) : DQ × DQ :=
  (qsub (qsub (cutMain G S ms m) (cutErr S ms m)) (cutRem S ms m),
    qadd (qadd (cutMain G S ms m) (cutErr S ms m)) (cutRem S ms m))

def zip4 (b : List Nat) : List Nat → List Nat :=
  @List.rec Nat (fun _ => List Nat → List Nat) (fun _ => [])
    (fun c _ ih js => @List.rec Nat (fun _ => List Nat) [] (fun j js' _ => Nat.add (Nat.mul (nat_lit 4) c) j :: ih js') js) b

def offsN (k : Nat) : List (List Nat) :=
  @Nat.rec (fun _ => List (List Nat)) [[]]
    (fun _ ih => List.append (List.map (List.cons (nat_lit 0)) ih) (List.append (List.map (List.cons (nat_lit 1)) ih)
      (List.append (List.map (List.cons (nat_lit 2)) ih) (List.map (List.cons (nat_lit 3)) ih)))) k

def subQ (G : List (List Nat)) (b js : List Nat) : DQ × DQ :=
  @Bool.rec (fun _ => DQ × DQ)
    (@Bool.rec (fun _ => DQ × DQ)
      (cutQ G (nat_lit 2564) (zip4 b js) (Nat.sub (nat_lit 1448) (ds4SumN (zip4 b js))))
      (uncutQ G (nat_lit 2564) (zip4 b js))
      (Nat.ble (ds4LenN b) (Nat.sub (nat_lit 1448) (ds4SumN (zip4 b js)))))
    (DQ.mk (nat_lit 0) (nat_lit 0) (nat_lit 1), DQ.mk (nat_lit 0) (nat_lit 0) (nat_lit 1))
    (Nat.beq (Nat.sub (nat_lit 1448) (ds4SumN (zip4 b js))) (nat_lit 0))

def ds4D : Nat := (nat_lit 1000000000000000000000000000000)

def addPN (x y : Nat × Nat) : Nat × Nat := (Nat.add x.1 y.1, Nat.add x.2 y.2)

def cutSum (G : List (List Nat)) (c : DQ) (b : List Nat) (l : List (List Nat)) : Nat × Nat :=
  @List.rec (List Nat) (fun _ => Nat × Nat) ((nat_lit 0), (nat_lit 0))
    (fun js _ ih => addPN (qfloor ds4D (qmul c (@Bool.rec (fun _ => DQ) (subQ G b js).2 (subQ G b js).1
      (Nat.ble c.n c.p)))) ih) l

def boxTermN (G : List (List Nat)) (c : DQ) (b : List Nat) : Nat × Nat :=
  @Bool.rec (fun _ => Nat × Nat)
    (cutSum G c b (offsN (ds4LenN b)))
    (qfloor ds4D (qmul c (@Bool.rec (fun _ => DQ) (uncutQ G (nat_lit 641) b).2 (uncutQ G (nat_lit 641) b).1
      (Nat.ble c.n c.p))))
    (Nat.ble (Nat.add (ds4SumN b) (ds4LenN b)) (nat_lit 362))

def fieldOf (T1 : Nat) (T2 T3 T4 : List Nat) : List Nat → Nat
  | [a] => ds4F1 T1 a
  | [a, b] => ds4F2 (ds4Nth T2 (Nat.sub a (nat_lit 83))) b
  | [a, b, c] => ds4F3 (ds4Nth T3 (Nat.sub a (nat_lit 83))) (Nat.mul (nat_lit 113) (Nat.sub b (nat_lit 83))) c
  | [a, b, c, d] => ds4F4 (ds4Nth T4 (Nat.sub a (nat_lit 83)))
      (Nat.add (Nat.mul (nat_lit 450) (Nat.sub b (nat_lit 83))) (Nat.mul (nat_lit 30) (Nat.sub c (nat_lit 83)))) d
  | _ => (nat_lit 275377906944)

def clampF (fd : Nat) : Nat := ds4MinN (Nat.sub fd (nat_lit 274877906944)) (nat_lit 1000000000)

def coefN (neg : Bool) (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : DQ :=
  @Bool.rec (fun _ => DQ)
    (DQ.mk (Nat.sub (clampF (fieldOf T1 T2 T3 T4 b)) (nat_lit 500000000))
      (Nat.sub (nat_lit 500000000) (clampF (fieldOf T1 T2 T3 T4 b))) (Nat.mul (nat_lit 100000000) (ds4SymN b)))
    (DQ.mk (Nat.sub (nat_lit 500000000) (clampF (fieldOf T1 T2 T3 T4 b)))
      (Nat.sub (clampF (fieldOf T1 T2 T3 T4 b)) (nat_lit 500000000)) (Nat.mul (nat_lit 100000000) (ds4SymN b)))
    neg

def boxLB (neg : Bool) (G : List (List Nat)) (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat × Nat :=
  boxTermN G (coefN neg T1 T2 T3 T4 b) b

def boxP (neg : Bool) (G : List (List Nat)) (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  (boxLB neg G T1 T2 T3 T4 b).1

def boxN (neg : Bool) (G : List (List Nat)) (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  (boxLB neg G T1 T2 T3 T4 b).2

def mSum (g : List Nat → Nat) (r : Nat) (pre : List Nat) (lo hi : Nat) : Nat :=
  ds4LoopSum (fun c => ds4BoxSum g r c (nat_lit 0) (Nat.sub (Nat.sub (nat_lit 361) (ds4SumN pre)) c) (ds4Snoc pre c)) lo hi

def gridInit (G : List (List Nat)) (i : Nat) : Bool := Nat.beq (gridF G i) (nat_lit 1000000000000000000000000)

def gridStep (G : List (List Nat)) (i : Nat) : Bool :=
  Nat.beq (gridF G i)
    (Nat.add (gridF G (Nat.sub i (nat_lit 1)))
      (Nat.div
        (Nat.add (Nat.mul (Nat.sub i (nat_lit 10624)) (gridF G (Nat.sub (Nat.sub i (nat_lit 10624)) (nat_lit 1))))
          (Nat.mul (Nat.sub (Nat.sub i (nat_lit 10624)) (nat_lit 1)) (gridF G (Nat.sub i (nat_lit 10624)))))
        (Nat.mul (Nat.mul (nat_lit 2) (Nat.sub i (nat_lit 10624))) (Nat.sub (Nat.sub i (nat_lit 10624)) (nat_lit 1)))))

end

end Goldbach.DS4Mean
