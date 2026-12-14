import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4SignAuxCompute

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4SignAuxSplitCompute (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS4Sign

noncomputable section

def ds4WalkSlice (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (clo chi lo s nf len : Nat)
    (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds4Loop (ds4Kids (ds4Walk T1 T2 T3 T4 plus (nat_lit 3)) lo s nf len cells clo chi) (nat_lit 1) (ds4MHi lo s nf))
    (ds4Leaf T1 T2 T3 T4 plus s nf len cells)

def ds4Pre2Slice (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 c3 clo chi s nf : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds4Loop (ds4Kids (ds4WalkSlice T1 T2 T3 T4 plus clo chi) c2 s nf (nat_lit 2) [c1, c2]
      c3 (Nat.add c3 (nat_lit 1))) (nat_lit 1) (ds4MHi c2 s nf))
    (@Bool.rec (fun _ => Bool) true (ds4Leaf T1 T2 T3 T4 plus s nf (nat_lit 2) [c1, c2]) (Nat.ble c3 c2))

def ds4Chunk3 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 c3 clo chi : Nat) : Bool :=
  ds4Loop (fun m1 =>
    ds4Loop (fun m2 =>
      @Bool.rec (fun _ => Bool) true
        (ds4Pre2Slice T1 T2 T3 T4 plus c1 c2 c3 clo chi
          (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) (Nat.add m1 m2))
        (Nat.blt (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) (nat_lit 641)))
      (nat_lit 1) (ds4MinN (Nat.sub (nat_lit 8) m1) (ds4MTop c2)))
    (nat_lit 1) (ds4MTop c1)

def ds4RChunk3 (T1 : Nat) (T2 T3 T4 : List Nat) (b1 b2 lo hi : Nat) : Nat :=
  let smin := Nat.sub (Nat.sub (nat_lit 637) b1) b2
  let smax := Nat.sub (Nat.sub (nat_lit 640) b1) b2
  ds4LoopSum (fun b3 => ds4BoxSum (ds4RTerm5 T1 T2 T3 T4) (nat_lit 2) b3 (Nat.sub smin b3)
      (Nat.sub smax b3) [b1, b2, b3]) lo
    (ds4MinN hi (Nat.add (Nat.div smax (nat_lit 3)) (nat_lit 1)))

end

end Goldbach.DS4Sign
