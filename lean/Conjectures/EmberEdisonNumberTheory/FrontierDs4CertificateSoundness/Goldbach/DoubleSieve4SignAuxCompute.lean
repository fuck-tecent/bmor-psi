
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4SignAuxCompute (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS4Sign

noncomputable section

def ds4Dig (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul (nat_lit 39) i)) (nat_lit 549755813888)

def ds4Nth (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => (nat_lit 0))
    (fun x _ ih i => @Nat.rec (fun _ => Nat) x (fun j _ => ih j) i) l

def ds4F1 (T1 a : Nat) : Nat := ds4Dig T1 (Nat.sub a (nat_lit 83))
def ds4F2 (R b : Nat) : Nat := ds4Dig R (Nat.sub b (nat_lit 83))
def ds4F3 (R k3 c : Nat) : Nat := ds4Dig R (Nat.sub (Nat.add k3 c) (nat_lit 83))
def ds4F4 (R k4 d : Nat) : Nat := ds4Dig R (Nat.sub (Nat.add k4 d) (nat_lit 83))

def ds4Bnd (plus : Bool) (s nf bs j dd acc : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat)
      (Nat.add acc (@Bool.rec (fun _ => Nat)
          (@Bool.rec (fun _ => Nat) dd (nat_lit 275377906944) (Nat.ble dd (nat_lit 275377906944)))
          (@Bool.rec (fun _ => Nat) (nat_lit 275377906944) dd (Nat.ble dd (nat_lit 275377906944)))
          plus))
      (Nat.add acc (nat_lit 275377906944))
      (Nat.ble (Nat.add (Nat.add (nat_lit 362) nf) s) (Nat.add (Nat.add (nat_lit 641) bs) j)))
    (Nat.add acc dd)
    (Nat.ble (Nat.add (nat_lit 641) bs) (Nat.add (nat_lit 362) s))

def ds4Go4 (R : Nat) (plus : Bool) (s nf k4 bs : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun d _ ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds4Bnd plus s nf (Nat.add bs d) (nat_lit 4) (ds4F4 R k4 d) acc))
          (Nat.blt (Nat.add bs d) (nat_lit 362)))
        (ih (Nat.add acc (ds4F4 R k4 d)))
        (Nat.ble (Nat.add bs d) (nat_lit 358))) l

def ds4Go3 (R3 R4 : Nat) (plus : Bool) (s nf k3 k4b bs : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun c l' ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds4Bnd plus s nf (Nat.add bs c) (nat_lit 3) (ds4F3 R3 k3 c) acc))
          (Nat.blt (Nat.add bs c) (nat_lit 362)))
        (ih (ds4Go4 R4 plus s nf (Nat.add k4b (Nat.mul (nat_lit 30) (Nat.sub c (nat_lit 83)))) (Nat.add bs c) l'
          (Nat.add acc (ds4F3 R3 k3 c))))
        (Nat.ble (Nat.add bs c) (nat_lit 359))) l

def ds4Go2 (R2 : Nat) (T3 T4 : List Nat) (plus : Bool) (s nf a : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun b l' ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds4Bnd plus s nf (Nat.add a b) (nat_lit 2) (ds4F2 R2 b) acc))
          (Nat.blt (Nat.add a b) (nat_lit 362)))
        (ih (ds4Go3 (ds4Nth T3 (Nat.sub a (nat_lit 83))) (ds4Nth T4 (Nat.sub a (nat_lit 83))) plus s nf
          (Nat.mul (nat_lit 113) (Nat.sub b (nat_lit 83))) (Nat.mul (nat_lit 450) (Nat.sub b (nat_lit 83))) (Nat.add a b) l'
          (Nat.add acc (ds4F2 R2 b))))
        (Nat.ble (Nat.add a b) (nat_lit 360))) l

def ds4Go1 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun a l' ih acc =>
      @Bool.rec (fun _ => Nat) acc
        (ih (ds4Go2 (ds4Nth T2 (Nat.sub a (nat_lit 83))) T3 T4 plus s nf a l' (Nat.add acc (ds4F1 T1 a))))
        (Nat.blt a (nat_lit 362))) l

def ds4AccN (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf : Nat) (cells : List Nat) : Nat :=
  ds4Go1 T1 T2 T3 T4 plus s nf cells (nat_lit 100000000)

def ds4TestN (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool)
      (Nat.ble (Nat.mod (ds4AccN T1 T2 T3 T4 false s nf cells) (nat_lit 274877906944))
        (Nat.mul (nat_lit 500000000) (Nat.shiftRight (ds4AccN T1 T2 T3 T4 false s nf cells) (nat_lit 38))))
      true
      (@Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) (Nat.beq len (nat_lit 5)) true (Nat.beq len (nat_lit 2))) (Nat.beq nf len)))
    (Nat.ble (Nat.mul (nat_lit 500000000) (Nat.shiftRight (ds4AccN T1 T2 T3 T4 true s nf cells) (nat_lit 38)))
      (Nat.mod (ds4AccN T1 T2 T3 T4 true s nf cells) (nat_lit 274877906944)))
    plus

def ds4Loop (f : Nat → Bool) (lo hi : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun k ih => @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false ih (f k)) true (Nat.blt k lo)) hi

def ds4LoopSum (f : Nat → Nat) (lo hi : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) (nat_lit 0)
    (fun k ih => @Bool.rec (fun _ => Nat) (Nat.add (f k) ih) (nat_lit 0) (Nat.blt k lo)) hi

def ds4Snoc (l : List Nat) (c : Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [c] (fun x _ ih => x :: ih) l

def ds4MinN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a (Nat.ble a b)
def ds4MaxN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) a b (Nat.ble a b)

def ds4Leaf (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) true (ds4TestN T1 T2 T3 T4 plus s nf len cells)
    (@Bool.rec (fun _ => Bool) false (Nat.blt (nat_lit 641) (Nat.add s nf)) (Nat.ble (nat_lit 2) len))

def ds4LoM (lo m : Nat) : Nat := @Bool.rec (fun _ => Nat) (ds4MaxN lo (nat_lit 181)) lo (Nat.beq m (nat_lit 1))

def ds4ExtHi (s nf m : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (nat_lit 0) (Nat.add (Nat.div (Nat.sub (nat_lit 640) s) (Nat.add m (nat_lit 1))) (nat_lit 1))
    (Nat.blt (Nat.add nf m) (nat_lit 7))

def ds4FinLo (lo s nf m : Nat) : Nat :=
  ds4MaxN (ds4MaxN (ds4LoM lo m) (ds4ExtHi s nf m))
    (Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.sub (Nat.sub (nat_lit 642) nf) m) s) m) (nat_lit 1)) m)

def ds4Kids (ih : Nat → Nat → Nat → Nat → List Nat → Bool) (lo s nf len : Nat) (cells : List Nat)
    (clo chi m : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds4Loop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len (nat_lit 1)) (ds4Snoc cells c))
      (ds4MaxN (ds4FinLo lo s nf m) clo) (ds4MinN (Nat.add (Nat.div (Nat.sub (nat_lit 640) s) m) (nat_lit 1)) chi))
    (ds4Loop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len (nat_lit 1)) (ds4Snoc cells c))
      (ds4MaxN (ds4LoM lo m) clo) (ds4MinN (ds4ExtHi s nf m) chi))

def ds4MHi (lo s nf : Nat) : Nat := ds4MinN (Nat.sub (nat_lit 8) nf) (Nat.add (Nat.div (Nat.sub (nat_lit 640) s) lo) (nat_lit 1))

def ds4Walk (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (fuel : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → List Nat → Bool)
    (fun _ s nf len cells => ds4Leaf T1 T2 T3 T4 plus s nf len cells)
    (fun _ ih lo s nf len cells =>
      @Bool.rec (fun _ => Bool) false
        (ds4Loop (ds4Kids ih lo s nf len cells (nat_lit 0) (nat_lit 641)) (nat_lit 1) (ds4MHi lo s nf))
        (ds4Leaf T1 T2 T3 T4 plus s nf len cells)) fuel

def ds4MTop (c : Nat) : Nat := @Bool.rec (fun _ => Nat) (nat_lit 2) (nat_lit 8) (Nat.blt (nat_lit 180) c)

def ds4Pre2 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 lo hi s nf : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds4Loop (ds4Kids (ds4Walk T1 T2 T3 T4 plus (nat_lit 4)) c2 s nf (nat_lit 2) [c1, c2] lo hi) (nat_lit 1) (ds4MHi c2 s nf))
    (@Bool.rec (fun _ => Bool) true (ds4Leaf T1 T2 T3 T4 plus s nf (nat_lit 2) [c1, c2]) (Nat.ble lo c2))

def ds4Chunk (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 lo hi : Nat) : Bool :=
  ds4Loop (fun m1 =>
    ds4Loop (fun m2 =>
      @Bool.rec (fun _ => Bool) true
        (ds4Pre2 T1 T2 T3 T4 plus c1 c2 lo hi (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) (Nat.add m1 m2))
        (Nat.blt (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) (nat_lit 641)))
      (nat_lit 1) (ds4MinN (Nat.sub (nat_lit 8) m1) (ds4MTop c2)))
    (nat_lit 1) (ds4MTop c1)

def ds4Chunk1 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 lo hi : Nat) : Bool :=
  ds4Loop (fun c2 => ds4Chunk T1 T2 T3 T4 plus c1 c2 c2 (nat_lit 641)) lo (ds4MinN hi (Nat.sub (nat_lit 641) c1))

def ds4Chunk0 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (lo hi : Nat) : Bool :=
  ds4Loop (fun c1 => ds4Chunk1 T1 T2 T3 T4 plus c1 c1 (nat_lit 641)) lo (ds4MinN hi (nat_lit 321))

def ds4WordWF (T n : Nat) : Bool :=
  ds4Loop (fun i => @Bool.rec (fun _ => Bool) false (Nat.ble (ds4Dig T i) (nat_lit 275877906944))
    (Nat.ble (nat_lit 274877906944) (ds4Dig T i))) (nat_lit 0) n

def ds4TabWF (T1 : Nat) (T2 T3 T4 : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (@Bool.rec (fun _ => Bool) false
      (@Bool.rec (fun _ => Bool) false
        (ds4Loop (fun r => ds4WordWF (ds4Nth T4 r) (nat_lit 4500)) (nat_lit 0) (nat_lit 8))
        (ds4Loop (fun r => ds4WordWF (ds4Nth T3 r) (nat_lit 6441)) (nat_lit 0) (nat_lit 38)))
      (ds4Loop (fun r => ds4WordWF (ds4Nth T2 r) (nat_lit 196)) (nat_lit 0) (nat_lit 98)))
    (ds4WordWF T1 (nat_lit 279))

def ds4Cnt (x : Nat) (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) (nat_lit 0)
    (fun y _ ih => @Bool.rec (fun _ => Nat) ih (Nat.add ih (nat_lit 1)) (Nat.beq y x)) l

def ds4SymN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) (nat_lit 1) (fun x l' ih => Nat.mul (Nat.add (ds4Cnt x l') (nat_lit 1)) ih) l

def ds4ProdN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) (nat_lit 1) (fun x _ ih => Nat.mul x ih) l

def ds4SumN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) (nat_lit 0) (fun x _ ih => Nat.add x ih) l

def ds4MapSucc (l : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [] (fun x _ ih => Nat.add x (nat_lit 1) :: ih) l

def ds4EsV (c : List Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  @List.rec Nat (fun _ => Nat × Nat × Nat × Nat × Nat × Nat) ((nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0))
    (fun a _ ih => ((nat_lit 1), Nat.add ih.2.1 (Nat.mul a ih.1), Nat.add ih.2.2.1 (Nat.mul a ih.2.1),
      Nat.add ih.2.2.2.1 (Nat.mul a ih.2.2.1), Nat.add ih.2.2.2.2.1 (Nat.mul a ih.2.2.2.1),
      Nat.add ih.2.2.2.2.2 (Nat.mul a ih.2.2.2.2.1))) c

def ds4IHN (σ : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat) (nat_lit 0) (nat_lit 11) (@Bool.rec (fun _ => Bool) (Nat.beq σ (nat_lit 3)) true (Nat.beq σ (nat_lit 2))))
    (nat_lit 1) (@Bool.rec (fun _ => Bool) (Nat.beq σ (nat_lit 4)) true (Nat.beq σ (nat_lit 1)))

def ds4CeilDiv (x D : Nat) : Nat := Nat.div (Nat.sub (Nat.add x D) (nat_lit 1)) D

def ds4RVal (T1 : Nat) (T2 T3 T4 : List Nat) (k : Nat) (b : List Nat) : Nat :=
  Nat.sub (Nat.mod (ds4AccN T1 T2 T3 T4 false (ds4SumN b) k b) (nat_lit 274877906944))
    (Nat.mul (nat_lit 500000000) (Nat.shiftRight (ds4AccN T1 T2 T3 T4 false (ds4SumN b) k b) (nat_lit 38)))

def ds4RTermG (k w wd r pb pc sy num : Nat) : Nat :=
  ds4CeilDiv (Nat.mul (Nat.mul (nat_lit 641) (Nat.pow (nat_lit 10) (nat_lit 22))) (Nat.mul r (Nat.mul w num)))
    (Nat.mul wd (Nat.mul k (Nat.mul pb (Nat.mul pc sy))))

def ds4RTerm5 (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  ds4RTermG (nat_lit 5) (ds4IHN (Nat.sub (nat_lit 641) (ds4SumN b))) (nat_lit 24) (ds4RVal T1 T2 T3 T4 (nat_lit 5) b)
    (ds4ProdN b) (ds4ProdN (ds4MapSucc b)) (ds4SymN b)
    (Nat.sub (Nat.add (Nat.mul (nat_lit 5) (ds4EsV (ds4MapSucc b)).2.2.2.2.2)
        (Nat.mul (Nat.sub (nat_lit 641) (ds4SumN b)) (ds4EsV (ds4MapSucc b)).2.2.2.1))
      (Nat.mul (Nat.sub (nat_lit 641) (ds4SumN b)) (ds4EsV (ds4MapSucc b)).2.2.2.2.1))

def ds4RTerm2 (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  ds4RTermG (nat_lit 2) (@Bool.rec (fun _ => Nat) (nat_lit 0) (nat_lit 1) (Nat.beq (Nat.sub (nat_lit 641) (ds4SumN b)) (nat_lit 1)))
    (nat_lit 1) (ds4RVal T1 T2 T3 T4 (nat_lit 2) b)
    (ds4ProdN b) (ds4ProdN (ds4MapSucc b)) (ds4SymN b)
    (Nat.sub (Nat.add (Nat.mul (nat_lit 2) (ds4EsV (ds4MapSucc b)).2.2.1)
        (Nat.mul (Nat.sub (nat_lit 641) (ds4SumN b)) (ds4EsV (ds4MapSucc b)).1))
      (Nat.mul (Nat.sub (nat_lit 641) (ds4SumN b)) (ds4EsV (ds4MapSucc b)).2.1))

def ds4BoxSum (g : List Nat → Nat) (k : Nat) : Nat → Nat → Nat → List Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → List Nat → Nat)
    (fun _ smin _ pre => @Bool.rec (fun _ => Nat) (nat_lit 0) (g pre) (Nat.beq smin (nat_lit 0)))
    (fun k ih lo smin smax pre =>
      ds4LoopSum (fun b => ih b (Nat.sub smin b) (Nat.sub smax b) (ds4Snoc pre b))
        lo (Nat.add (Nat.div smax (Nat.add k (nat_lit 1))) (nat_lit 1))) k

def ds4RChunk (T1 : Nat) (T2 T3 T4 : List Nat) (b1 lo hi : Nat) : Nat :=
  ds4LoopSum (fun b2 => ds4BoxSum (ds4RTerm5 T1 T2 T3 T4) (nat_lit 3) b2 (Nat.sub (Nat.sub (nat_lit 637) b1) b2)
      (Nat.sub (Nat.sub (nat_lit 640) b1) b2) [b1, b2])
    lo (ds4MinN hi (Nat.add (Nat.div (Nat.sub (nat_lit 640) b1) (nat_lit 4)) (nat_lit 1)))

def ds4RChunk0 (T1 : Nat) (T2 T3 T4 : List Nat) (lo hi : Nat) : Nat :=
  ds4LoopSum (fun b1 => ds4RChunk T1 T2 T3 T4 b1 b1 (nat_lit 641)) lo (ds4MinN hi (nat_lit 129))

def ds4RChunk2 (T1 : Nat) (T2 T3 T4 : List Nat) : Nat :=
  ds4BoxSum (ds4RTerm2 T1 T2 T3 T4) (nat_lit 2) (nat_lit 83) (nat_lit 640) (nat_lit 640) []

end

end Goldbach.DS4Sign
