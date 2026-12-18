import Conjectures.Goldbach.FctQuartic.Tile
namespace Quartic.Forms
noncomputable section
open Tile
def arg (g : Bool) (q c s : Nat) : Nat :=
  let b := ((c.mul (s.pow 2)).pow 2).mod q
  Bool.rec b (q.sub b) g
def poly (a b : Nat) :=
  let x := a.pow 2
  (((((x.mul 7).add (b.mul 35)).mul x).add ((b.pow 2).mul 21)).mul x).add (b.pow 3)
def squares (q : Nat) := unionBits q fun t => Nat.shiftLeft 1 ((t.pow 2).mod q)
def word (g neg : Bool) (c q s : Nat) :=
  let b := arg g q c s
  let f : Nat := Bool.rec c (q.sub (c.mod q)) neg
  unionBits q fun a =>
    let j := ((poly a b).mul f).mod q
    let p := (squares q).shiftRight j
    let ok : Nat := Bool.rec 1 ((a.add s).mod 2) (q.beq 16)
    ((p.land ok).shiftLeft a)
def force (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (f 0) (fun i _ => f i.succ) n
def width (g : Bool) : Nat := Bool.rec 1157722 1048576 g
def mask (g neg : Bool) (c s q : Nat) :=
  force (fun r => copies q (((width g).div q).add 1) ((word g neg c q r).land (low q))) (s.mod q)
def mods (g neg : Bool) (c : Nat) : List Nat :=
  if g then
    if neg then
      if c == 7 then [16] else
      [16,3,11,19,59,41,47,79,89,5,43,73,37,83,97,61,23,53,31,71,67,29,17,13]
    else if c == 1 then [16] else
      [16,13,17,11,31,61,79,97,43,5,73,37,47,23,83,89,53,41,71,19,59,67,29,3]
  else if c == 1 then
    [16,59,41,83,89,11,71,47,5,67,73,101,43,37,31,23,53,19,61,97,79,13,17,29,3]
  else [16,13,17,23,59,83,61,79,47,97,43,5,73,67,11,37,31,53,19,71,41,89,29,3]
def sift (f : Nat → Nat) : List Nat → Nat → Nat :=
  List.rec (fun m => m) (fun q _ next m => Bool.rec (next (m.land (f q))) 0 (m.beq 0))
def value (g neg : Bool) (c s a : Nat) : Int :=
  let b := ((c:Int)*s^2)^2
  let x := (a:Int)
  let z := if g then -b else b
  (if neg then -(c:Int) else (c:Int))*(7*x^6+35*x^4*z+21*x^2*z^2+z^3)
def reject (g neg : Bool) (c s a : Nat) : Bool :=
  let d := (value g neg c s a).toNat
  a == 0 || d == 0 || a.gcd s != 1 ||
    let r := bisect 2 d 75 0
    (r^2 < d && d < (r+1)^2)
def row (g neg : Bool) (c s : Nat) :=
  allBits (reject g neg c s) 21 0 (sift (mask g neg c s) (mods g neg c) (low (width g)))
def check (g neg : Bool) (c i n : Nat) := (List.range' i n).all (row g neg c)
end
end Quartic.Forms
