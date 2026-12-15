import Mathlib.Data.Nat.Init

namespace DigitCover.Ribbon
def base : ℕ := 2^192
def drum : ℕ := 2^80
def rim : ℕ := 2^36

def spool : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + base * spool n (fun i => f (i+1))

def tiles (n : ℕ) := (base^n-1)/(base-1)
def bits (n : ℕ) := tiles n * (drum * (2^64-1))
def wash (n x : ℕ) := (x &&& bits n) >>> 80


def feed (n c r i p v a : ℕ) :=
  let u := drum*(a+(rim+100)*tiles n)
  let w := c*tiles n
  let diag := 100*drum*base^i
  if p<c then u+r*(c-p)*v-(r*(c-p)*w+diag)
  else u+r*(p-c)*w-(r*(p-c)*v+diag)

def lines : ℕ → (ℕ → ℕ) → List ℕ
  | 0, _ => []
  | n+1, f => f 0 :: lines n (fun i => f (i+1))
def bias (c : ℕ) := c+rim+100
def inspect (c r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, v =>
    let p := v % base
    decide (r*(p*p+c*c) ≤ drum*rim+2*r*c*p) && inspect c r n (v/base)


def testSpan (c r n v : ℕ) :=
  let h := if r*2^64 ≤ drum*rim then 2^32
    else if r*2^60 ≤ drum*rim then 2^30
    else if r*2^56 ≤ drum*rim then 2^28 else 0
  let t := tiles n
  let z := 2^70
  if 0<h ∧ c < z then
    ((v+(z+h-c)*t) &&& (z*t) == z*t) &&
    ((v+(2*z-1-c-h)*t) &&& (z*t) == z*t)
  else inspect c r n v
def runRows (n c r v : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, a :: l =>
    wash n (feed n c r i (a % base) v (a/base)) :: runRows n c r v (i+1) l

def stride (b n : ℕ) := (base^(b*n)-1)/(base^b-1)
def packAt (b : ℕ) : List ℕ → ℕ
| [] => 0
| x :: xs => x+base^b*packAt b xs

def adjust (U r C c V v : ℕ) :=
  if C<c then
    if V<v then U-r*(c-C)*(v-V) else U+r*(c-C)*(V-v)
  else if V<v then U+r*(C-c)*(v-V) else U-r*(C-c)*(V-v)

def shrink (b n c r v A : ℕ) :=
  let z := stride b n
  let rows := A >>> (192*b)
  let col := rows &&& (z*(base-1))
  let rest := (rows-col) >>> 192
  let diag := stride (b+1) n
  let t := tiles n
  let mask := t*z
  let u := drum*(rest+(rim+100)*mask-100*diag)
  let newA := adjust u r col (c*z) v (c*t)
  (newA >>> 80) &&& (mask*(2^64-1))

def sweep (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1,c,a =>
    let x := a % base
    let v := (a >>> 192) % base^n
    let r := drum / (x-c)+1
    decide (c < x) && testSpan c r n v &&
      sweep b n (bias c) (shrink b n c r v a)
def audit (n c : ℕ) (l : List ℕ) := sweep n n c (packAt n l)

structure Tier where
  ρ : ℕ
  σ : ℕ
  a : ℕ
  g : ℕ
  v : ℕ
  d : ℕ
  cost : ℕ
  rates : ℕ
  even : ℕ
  odd : ℕ

structure Mesh where
  b : ℕ
  m : ℕ
  C : ℕ
  gains : ℕ
  lo : Tier
  hi : Tier
  up : ℕ
  dn : ℕ
  signs : ℕ
  data : ℕ

def unit : ℕ := 2^32
def pad : ℕ := 2^44

def part (k i v : ℕ) := (v >>> (k*i)) % (2^k)
def ray (t x : ℕ) := if x % 2 = 0 then t else 0

def Tier.chord (w : Tier) (x : ℕ) := if x % 2 = 0 then w.even else w.odd
def Tier.span (w : Tier) (l x : ℕ) :=
  ((w.chord x) >>> (80 * (x/2))) % (2^(80*l))

def Tier.overlap (w : Tier) (l m x y : ℕ) :=
  let a := w.span l x
  let c := w.span l (m-1-y)
  part 80 (l-1) (a*c) * w.cost / (unit*m*w.d)

def Mesh.flat (p : Mesh) (x y : ℕ) :=
  p.lo.overlap ((p.m+1)/2) p.m x y + p.hi.overlap (p.m/2) p.m x y

def Mesh.panel (p : Mesh) (x y i j : ℕ) :=
  let a := x/2+i/2
  let c := (p.m-1-x)/2 + (p.m-1-i)/2
  let d := y/2+j/2
  let e := (p.m-1-y)/2 + (p.m-1-j)/2
  part 32 (a+d) p.up + part 32 (c+e) p.up +
    part 32 (a+e) p.dn + part 32 (c+d) p.dn

def Mesh.bill (p : Mesh) (x y i j : ℕ) :=
  if x<p.m ∧ y<p.m ∧ i<p.m ∧ j<p.m ∧ x+y=i+j ∧ x % 2=i % 2 then
    p.panel x y i j + (if x=i then p.flat x y else 0)
  else 0

def Mesh.n (p : Mesh) := (p.b+1)/2
def Mesh.tap (p : Mesh) (s u : ℕ) := (s*p.n+u) % p.b
def Mesh.opp (p : Mesh) (s x : ℕ) := (s+p.b-x) % p.b
end DigitCover.Ribbon

namespace DigitCover.Ribbon
namespace Beam

def pattern (s : ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => pattern s k * (1 + 2^(s*3^k))
def up (w q x : ℕ) : ℕ → ℕ
| 0 => x
| i+1 =>
  let k := 4-i
  let z := up w q x i
  let m := (2^(w*2^k) -1)* pattern (q*3^(k+1)) i
  let a := z &&& m
  a + ((z-a) <<< (q*3^k-w*2^k))

def down (q : ℕ) (f : Bool) (x : ℕ) : ℕ → ℕ
| 0 => x
| i+1 =>
  let z := down q f x i
  let w := 192
  let m := (2^(w*2^i)-1)* pattern (q*3^(i+1)) (4-i)
  let a := z &&& m
  if f then (a <<< (w*2^i)) + ((z-a) >>> (q*3^i))
  else a + ((z-a) >>> (q*3^i-w*2^i))
def same (x : ℕ) := pattern 192 5*x


def lane (x d : ℕ) := (x >>> d) &&& same 2047
def signedLane (x s d : ℕ) :=
  let a := lane x (11*d)
  let m := (s >>> d) &&& pattern 192 5
  a + m*2048 - 2*(a &&& (m*2047))

def paint (x : ℕ) (four : Bool) :=
  lane x 0 + lane x 11 * 2^26 + lane x 22 * 2^52 +
    (if four then lane x 33 else same 1024)*2^78

def tone (x s : ℕ) (four : Bool) :=
  (if four then signedLane x s 3 else same 1024) +
  signedLane x s 2 * 2^26 + signedLane x s 1 * 2^52 + signedLane x s 0 * 2^78

def mixed (x y : ℕ) :=
  let m := pattern 384 5
  let C := ((x*y) >>> 78) &&& (m*(2^26-1))
  let T := (((x+y)*(same (1+2^26+2^52+2^78))) >>> 78) &&& (m*(2^26-1))
  C + m*2^25 - 1024*T

def crop (n i z : ℕ) := (z >>> (192*i)) % 2^(192*n)
def close (f : Bool) (z w d : ℕ) :=
  let a := down 384 f z 5
  let c := down 384 f w 5
  let g := down 384 f d 5
  if f then g + base^32*(c+base^32*a) else a + base^32*(c+base^32*g)
def front (n z w d : ℕ) := crop n 0 (close false z w d)
def back (n z w d : ℕ) := crop (n-1) (96-n) (close true z w d)
def glue (n z u j w v i : ℕ) := front n z u j + base^n*back n w v i
def pick (b n k z : ℕ) := crop n k (z+base^b*z)
def stripes (n : ℕ) := (base^(2*n)-1)/(base^2-1)
end Beam

structure Rig where
  p : Mesh
  four : Bool
  fees : ℕ
  left : ℕ
  right : ℕ

namespace Rig
open Beam

def width (r : Rig) := if r.four then 44 else 33

def word (r : Rig) (x t : ℕ) :=
  up r.width 192 (part (r.width*32) t (part (r.width*r.p.n) x r.p.data)) 5

def cross (r : Rig) (x y t : ℕ) :=
  mixed (paint (r.word x t) r.four)
    (tone (r.word ((r.p.m-1+r.p.b-y) % r.p.b) t)
      (up 4 192 (part 128 t r.p.signs) 5) r.four)

def band (r : Rig) (x y : ℕ) :=
  let p := r.p
  if x<p.m ∧ y<p.m then
    let a := x/2
    let d := y/2
    let e := (p.m-1-x)/2
    let f := (p.m-1-y)/2
    let L := min a f
    let U := min e d
    let w := L+U+1
    let z := stripes w * (part 32 (2*(a+d)) p.up + part 32 (2*(e+f)) p.up) +
      crop (2*w-1) (2*(a+f-L)) r.left +
      crop (2*w-1) (2*(p.m-1-(e+d)-L)) r.right
    z / base^(2*L) + base^(p.b-2*L)*(z % base^(2*L)) + p.flat x y
  else 0

def raw (r : Rig) (x y z h a w k g : ℕ) :=
  let p := r.p
  tiles p.b*(pad+28*unit)+r.fees - (r.band x y + 4096*glue p.n z h a w k g)

def rowBase (r : Rig) (s u : ℕ) :=
  let p := r.p
  let x := p.tap s u
  let y := p.opp s x
  let z := r.cross x y 0
  let h := r.cross x y 1
  let a := r.cross x y 2
  let g := r.cross y x 2
  let w := r.cross y x 0
  let k := r.cross y x 1
  (pick p.b p.n ((p.b-u) % p.b) (r.raw x y z h a w k g),
    pick p.b p.n u (r.raw y x w k g z h a))

def row (r : Rig) (s u : ℕ) :=
  let a := r.rowBase s u
  a.1 + a.2 - 1600*base^u

def minus (r : Rig) (s u : ℕ) :=
  let a := r.rowBase s u
  a.1 + (2*pad)*tiles r.p.n + (if u=0 then unit else 0) - (a.2+1600*base^u)

def pass (r : Rig) (s : ℕ) :=
  audit r.p.n (2*pad) (lines r.p.n (r.row s)) &&
  audit r.p.n (2*pad) (lines r.p.n (r.minus s))

def tasks (r : Rig) (i k : ℕ) : Bool :=
  match k with
  | 0 => true
  | j+1 => r.pass ((r.p.m-1+i+j) % r.p.b) && tasks r i j

end Rig
end DigitCover.Ribbon
