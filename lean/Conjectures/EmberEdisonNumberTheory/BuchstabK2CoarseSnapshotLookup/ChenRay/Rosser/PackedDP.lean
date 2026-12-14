import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Pack.Ops
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Rosser.Thresholds

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.PackedDP (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser.Packed

def ones (W n : ℕ) : ℕ := (2 ^ (W * n) - 1) / (2 ^ W - 1)

def maskGE (W a x : ℕ) : ℕ := x - x % 2 ^ (W * a)

def shiftT (W n t x : ℕ) : ℕ := 2 ^ (W * t) * x % 2 ^ (W * n)

def ind (W n a b : ℕ) : ℕ := maskGE W a (ones W n % 2 ^ (W * b))

structure StepData where
  j : ℕ
  N : ℕ
  E : List ℕ
  IP : ℕ

def numer (W n s : ℕ) (d : StepData) (Yt Yf : ℕ) (ε : Bool) : ℕ :=
  let o := ones W n
  let terms := (List.range d.N).foldl (fun acc r =>
    let src := if stAfter ε r then Yt else Yf
    acc + d.E.getD r 0 * maskGE W (thr d.j ε r) (shiftT W n (r * d.j) src)
      + (if thr d.j ε r < thr d.j ε (r + 1) then
          (d.E.getD (r + 1) 0 * 2 ^ s) * ind W n (thr d.j ε r) (thr d.j ε (r + 1)) else 0)) 0
  let clamp := if !ε && 2 ≤ d.N then d.E.getD 1 0 * (Yt % 2 ^ W) * (o % 2 ^ (W * d.j)) else 0
  terms + clamp

def ceilSlots (W n q x : ℕ) : ℕ :=
  let L := (2 ^ q - 1) * ones W n
  let M := x + L
  (M - (M &&& L)) / 2 ^ q

def stepP (W n s : ℕ) (d : StepData) (Y : ℕ × ℕ) : ℕ × ℕ :=
  (ceilSlots W n s (d.IP * ceilSlots W n s (numer W n s d Y.1 Y.2 true)),
   ceilSlots W n s (d.IP * ceilSlots W n s (numer W n s d Y.1 Y.2 false)))

def fitsB (W n b x : ℕ) : Bool := (x &&& (2 ^ W - 2 ^ b) * ones W n) == 0

def okStep (W n s b : ℕ) (d : StepData) : Bool :=
  decide (1 ≤ d.N) &&
  (decide (d.E.getD d.N 0 = 0) || (decide (n ≤ thr d.j true d.N) && decide (n ≤ thr d.j false d.N))) &&
  decide (d.E.sum * 2 ^ b + d.E.sum * 2 ^ s + 2 ^ s ≤ 2 ^ W) &&
  decide (d.IP * ((d.E.sum * 2 ^ b + d.E.sum * 2 ^ s) / 2 ^ s + 1) + 2 ^ s ≤ 2 ^ W)

def run (W n s b : ℕ) : List StepData → ℕ × ℕ → Option (ℕ × ℕ)
  | [], Y => some Y
  | d :: ds, Y =>
    let Y' := stepP W n s d Y
    if okStep W n s b d && fitsB W n b Y'.1 && fitsB W n b Y'.2 then run W n s b ds Y' else none

def slot (W x k : ℕ) : ℕ := x / 2 ^ (W * k) % 2 ^ W

end ChenRay.Rosser.Packed
