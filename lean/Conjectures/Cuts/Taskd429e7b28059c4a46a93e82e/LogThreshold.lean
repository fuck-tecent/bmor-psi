import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MThr

section
/-!
Compressed input to the threshold checks of wanyank,
Task6e0f1bf5168b5b9e6f14218d.MThr and Nd69.

A row uses 48 bits for the number of nodes, the divisor gap, the logarithm
bin and the sign of the Moebius value. Each slice starts with a register
snapshot. The original walk checks the resulting pages independently.
-/

namespace PrimeAP.Threshold
open Pilot Pilot.Thr

def logsOf : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => (v &&& 16777215) :: logsOf k (v >>> 24)

def lengths (N s n : Nat) : List Nat :=
  if n = 0 then [] else if n = 1 then [1] else
  if s = 0 then [1, n-1] else if s+n = N+1 then [n-1, 1] else [n]

def page (N R jb a b s n : Nat) (u : Reg) : Page :=
  let j := (jb : Int) - 3 * (R : Int)
  let lo := if 0 ≤ u.mass then u.mass*j else u.mass*(j+1)
  let hi := if 0 ≤ u.mass then u.mass*(j+1) else u.mass*j
  ⟨a, b, u.il, u.iu, lo + u.ll, hi + u.lu, u.nz, leavesOf N s (lengths N s n)⟩

def pages (N R jb : Nat) : Nat → Nat → Nat → Nat → Reg → List Page
  | 0, _, _, _, _ => []
  | k+1, v, a, s, st =>
    let n := v &&& 4095
    let b := a + ((v >>> 12) &&& 255)
    let j := (v >>> 20) &&& 134217727
    let m : Int := if ((v >>> 47) &&& 1) = 0 then 1 else -1
    let u := update st m j a
    page N R jb a b s n u :: pages N R jb k (v >>> 48) b (s+n) u

end PrimeAP.Threshold
end

section
/-!
Compact threshold slices for long schedules.
The checks are those of wanyank, Task6e0f1bf5168b5b9e6f14218d.MThr.
Logarithm bins for active divisors are read from the same words as the pages.
-/

namespace PrimeAP.Threshold
open Pilot Pilot.Thr

structure Block where
  g : Nat
  start : Nat
  stop : Nat
  first : Nat
  count : Nat
  data : Nat
  skip : Nat
  init : Reg

def blank : Block := ⟨0,0,0,0,0,0,0,regEmpty⟩

def log25 : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => (v &&& 33554431) :: log25 k (v >>> 25)

def pageLogs : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => ((v >>> 22) &&& 33554431) :: pageLogs k (v >>> 48)

def logsIn (b : Block) : List Nat := (pageLogs b.count b.data).drop b.skip

def splitRuns : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n =>
    if n = 0 then [] else if n ≤ 4095 then [n] else 4095 :: splitRuns k (n-4095)

def runs (N s n : Nat) : List Nat :=
  if s = 0 then 1 :: splitRuns 17 (n-1) else
  if s+n = N+1 then splitRuns 17 (n-1) ++ [1] else splitRuns 17 n

def read (N R jb : Nat) : Nat → Nat → Nat → Nat → Reg → List Page
  | 0, _, _, _, _ => []
  | k+1, v, a, s, st =>
    let n := v &&& 65535
    let b := a + ((v >>> 16) &&& 63)
    let j := (v >>> 22) &&& 33554431
    let m : Int := if ((v >>> 47) &&& 1) = 0 then 1 else -1
    let u := update st m j a
    let p := {page N R jb a b s n u with leaves := leavesOf N s (runs N s n)}
    p :: read N R jb k (v >>> 48) b (s+n) u

def readBlock (N R jb : Nat) (b : Block) : List Page :=
  read N R jb b.count b.data b.first b.start b.init

def low (st v : Nat) := v &&& lowMask (96*st)
def high (st v : Nat) := v >>> (96*st)

def pack (c : Cst) (st : Nat) (b : Block) (ps : List Page) :=
  let f := fun t => asm t c b.start b.start (b.stop-b.start) ps
  f false + (f true <<< (96*st))

def glue (st a gb : Nat) (ws : List (Nat × Nat)) :=
  let f := fun (sel : Nat → Nat) => cat a gb st (ws.map fun p => (sel p.1,p.2))
  f (low st) + (f (high st) <<< (96*st))

end PrimeAP.Threshold
end
