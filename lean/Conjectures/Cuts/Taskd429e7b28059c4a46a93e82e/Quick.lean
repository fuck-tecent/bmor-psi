import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LogThreshold

/-!
Threshold assembly from the same certified edge tile as the scalar checks.
Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.MThr.
-/
namespace PrimeAP.Threshold
open Pilot Pilot.Thr

def two (M O T1 T2 T3 : Nat) (k : Int × Int × Int × Int) : Nat :=
  polyW M O T1 T2 T3 (k.1 + bias) k.2.1 k.2.2.1 k.2.2.2

def pairCub (C : Cst) (P0 P1 P2 P3 : Nat) (p : Page) (L : Leaf) : Nat × Nat :=
  let k := cf C p L
  natStrict (lowMask (96 * L.len)) fun M =>
  let f := two M (P0 &&& M) (P1 &&& M) (P2 &&& M) (P3 &&& M)
  (f k.1,f k.2)

def both (C : Cst) (P0 P1 P2 P3 : Nat) :
    Nat → Nat → List (Page × Leaf) → ((Nat × Nat) × Nat) × List (Page × Leaf)
  | _, _, [] => (((0,0),0), [])
  | 0, _, x :: xs => ((pairCub C P0 P1 P2 P3 x.1 x.2, x.2.len), xs)
  | d+1, n, x :: xs =>
    if n ≤ 1 then ((pairCub C P0 P1 P2 P3 x.1 x.2, x.2.len), xs) else
    let r := both C P0 P1 P2 P3 d (n/2) (x::xs)
    let u := both C P0 P1 P2 P3 d (n-n/2) r.2
    let shift := 96 * r.1.2
    (((r.1.1.1 + (u.1.1.1 <<< shift), r.1.1.2 + (u.1.1.2 <<< shift)), r.1.2 + u.1.2), u.2)

def assemble (c : Cst) (st : Nat) (ps : List Page) : Nat :=
  withP fun P0 P1 P2 P3 =>
    let q := pairs ps
    let a := (both c P0 P1 P2 P3 24 q.length q).1.1
    a.1 + (a.2 <<< (96*st))

end PrimeAP.Threshold

/-!
The word passed to the checker is a numeral. First use weak head reduction
to propose this numeral. The independent walk and group checks certify
the register data and all required lanes. They never assume that assembly
is correct.
-/
namespace PrimeAP.Threshold

def Candidate (_ : Nat) := Nat
def candidate {n : Nat} : Candidate n := n
def proposal (raw n : Nat) (_ : n = raw) : Type := Candidate n

end PrimeAP.Threshold
