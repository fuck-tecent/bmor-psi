import Conjectures.Goldbach.FctNear.Core
namespace FctNearCheck

def hash (m : ℕ) : List ℕ → ℕ
 | [] => 0
 | x::xs => (1 <<< (x % m)) ||| hash m xs

def stride : ℕ := 8209
def foldBits : ℕ → ℕ → ℕ → ℕ
 | 0, _, n => n
 | k+1, j, n =>
   let half := (j+1)/2
   foldBits k half (n ||| (n >>> (stride*half)))

def newSums := (pool 5).filter (fun z => decide (cutoff < z))

def highRow (x j : ℕ) : ℕ :=
  let m := stride*j
  let h := hash m (pool 5)
  let s := hash m newSums
  foldBits 5 j (h &&& ((s ||| (s <<< m)) >>> (x % m)))

def highMask (x : ℕ) : ℕ :=
  ((1 <<< stride) - 1) &&& highRow x 7 &&& highRow x 13 &&& highRow x 17 &&&
    highRow x 19 &&& highRow x 23 &&& highRow x 29

def highCheck (x : ℕ) : Bool :=
  (x % 2 == 0) || (highMask x == 0) ||
  (pool 5).all (fun y => !((highMask x).testBit (y % stride)) || !cg 90 x y)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem high_ok : (pool 5).all highCheck = true := by decide +kernel
