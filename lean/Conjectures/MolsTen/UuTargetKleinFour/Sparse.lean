import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula
import Conjectures.MolsTen.UuTargetKleinFour.Cuts

namespace KTen.RunnerS
open KTen.Cl
open KTen.Front

def tileTable : Nat := 0xcd98cd54cd10895489104510cea8ce64ce208a648a204620dea9de65de219a659a215621cfb8cf74cf308b748b304730dfb9df75df319b759b315731efbaef76ef32ab76ab326732cd98cea8dea9cfb8dfb9efbacd54ce64de65cf74df75ef76cd10ce20de21cf30df31ef3289548a649a658b749b75ab7689108a209a218b309b31ab32451046205621473057316732
def quadCell (a v q : Nat) : Nat :=
  Nat.land (Nat.shiftRight tileTable (4*(144*a+4*v+q))) 15

def colorAt (c e : Nat) : Nat := Nat.land (Nat.shiftRight c (3*e)) 7

def chart (f t c : Packed) (a : Ax) (h v : Nat) : List Pair :=
  let B := coord f (a+1)
  let D := coord f (a+2)
  let U := tmask (coord t a)
  let C := coord c a
  (List.range 4).filterMap fun q =>
    let qr := quadCell (dir a) v q
    let qs := quadCell (dir a) v (Nat.mod (q+2) 4)
    let x := box B D h qr
    let y := box B D h qs
    bif Nat.beq (colorAt C x) h && Nat.beq (colorAt C y) (Nat.mod (h+3) 4) &&
        !U.testBit (3*x) && !U.testBit (3*y) then some (x,y) else none

def scan : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, r => bif Nat.beq r 0 then [] else
    let p := first r
    loc p :: scan n (Nat.xor r p)

def rowBits (u h : Nat) : Nat := Nat.land (Nat.shiftRight u (36*h)) 0xfffffffff
def sext (u i : Nat) : Nat := Nat.land (Nat.shiftRight u (6*i)) 63

def menu (f t c rel : Packed) (h : Nat) : List Tri :=
  let X := rowBits rel.1 h
  let Y := rowBits rel.2.1 h
  let Z := rowBits rel.2.2 h
  (scan 36 X).flatMap fun p =>
    let i := Nat.div p 6
    let j := Nat.mod p 6
    ((scan 6 (sext Y j)).filter fun k => Z.testBit (6*i+k)).flatMap (fun k =>
      let q := 6*j+k
      let r := 6*i+k
      (chart f t c 0 h p).flatMap fun a =>
        (chart f t c 1 h q).flatMap fun b =>
          (chart f t c 2 h r).map fun d => (a,b,d))

def follows (x y : Tri) : Bool :=
  !(Nat.beq x.1.1 y.1.2) && (!(Nat.beq x.2.1.1 y.2.1.2) && !(Nat.beq x.2.2.1 y.2.2.2))

def walk (f t c rel : Packed) (g : Hs → Bool) : Bool :=
  let W := menu f t c rel
  (W 0).any fun a =>
    (W 1).any fun b =>
      follows a b &&
      ((W 2).any fun d =>
        follows b d &&
        ((W 3).any fun e =>
          follows d e && (follows e a && g (a,b,d,e))))

def close (f t c rel : Packed) : Bool :=
  !(walk f t c rel (Cl.down t c))

end KTen.RunnerS
