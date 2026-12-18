import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic

namespace Affine013.Cert
open Finset

/-- Nonnegative coordinates of a ray.  T=S+D, P=X+Z+W. -/
structure Ray where
  x : ℕ
  z : ℕ
  w : ℕ
  q : ℕ
  s : ℕ
  d : ℕ

structure Quote where
  r : Ray
  code : ℕ

abbrev L := Quote → ℕ
abbrev Q := Quote → Quote → ℤ

def X (i : Fin 3) : L :=
  fun v => if i.val = 0 then v.r.x else if i.val = 1 then v.r.z else v.r.w

def P : L := fun v => v.r.x + v.r.z + v.r.w
def Y : L := fun v => v.r.q
def S : L := fun v => v.r.s
def D : L := fun v => v.r.d
def T : L := fun v => v.r.s + v.r.d

def digit (k : ℕ) : L := fun v => ((v.code >>> (16*k)) % 65536) * 19660800

def bill (c : ℤ) (f g : L) : Q :=
  fun i j => c * ((f i * g j + f j * g i : ℕ) : ℤ)

def joinQ (a b : Q) : Q := fun i j => max (a i j) (b i j)

def add3 (f : Fin 3 → Q) : Q := f 0 + f 1 + f 2
def join3 (f : Fin 3 → Q) : Q := joinQ (joinQ (f 0) (f 1)) (f 2)
def join4 (f : Bool → Bool → Q) : Q :=
  joinQ (joinQ (f false false) (f true false)) (joinQ (f false true) (f true true))

/-- The two summands in each product are each taken from a single ray.
Polarization in 'bill' does the rest. Upper and lower bounds here are literal
integer arithmetic. In particular the price proposals need not be trusted. -/
def rawCost (i : Fin 3) : L := fun v =>
  min ((X i v + T v - X (i+1) v)/2) (min (X i v) (T v))

def rawRow (i : Fin 3) : Q :=
  bill 3 (rawCost i) (X (i+1)) +
  bill 3 (fun v => X i v - rawCost i v) (fun v => T v - rawCost i v)

def rawScore : Q :=
  bill 1 T T + bill 1 T Y + bill (-2) T P + add3 rawRow

def cash (dist i : Fin 3) : L := fun v => if i=dist then 3 * P v else 0

def linPrice (dist i : Fin 3) : L := digit (4*i.val + if i=dist then 1 else 0)

def quoteLo (j : ℕ) (dist i : Fin 3) : L := fun v =>
  min (linPrice dist i v) (max (linPrice dist i v - cash dist i v) (digit (4*i.val+j) v))

def linRow (dist i : Fin 3) : Q :=
  let r := linPrice dist i
  let u := quoteLo 2 dist i
  let v := quoteLo 3 dist i
  let c := cash dist i
  bill 24 r (X (i+1)) +
  bill 3 (fun p => 8 * X i p - u p) (fun p => 8 * S p - u p) +
  bill 3 (fun p => 8 * X i p - v p) (fun p => 8 * D p - v p) +
  bill 24 (fun p => c p + u p - r p) D +
  bill 24 (fun p => c p + v p - r p) S

def linScore (dist : Fin 3) : Q :=
  bill 36 P (X dist) + bill 18 P Y + bill (-24) P P +
  bill (-176) P T + bill 64 T T + add3 (linRow dist)

def eta (B : ℕ) : L := fun p =>
  max (digit 0 p) (2*B*max (X 0 p) (max (X 1 p) (X 2 p)))

def gamma (B : ℕ) (i : Fin 3) : L := fun p => eta B p - 2*B*X i p
def gammaU (B : ℕ) (i : Fin 3) : L := fun p => min (digit (1+5*i.val) p) (gamma B i p)
def gammaV (B : ℕ) (i : Fin 3) : L := fun p => gamma B i p - gammaU B i p

def mask (onMask : Bool) (f g : L) : L := fun p => if onMask then 8*f p - g p else 0

def branchPrice (B : ℕ) (i : Fin 3) (a b : Bool) : L := fun p =>
  max (digit (2+5*i.val + (if a then 1 else 0) + (if b then 2 else 0)) p)
    (max (mask a D (gammaU B i) p) (mask b S (gammaV B i) p))

def leftOver (K : ℕ) (x h r : L) : L := fun p => K*x p + h p - r p

def branch (K B : ℕ) (i : Fin 3) (a b : Bool) : Q :=
  let u := gammaU B i
  let v := gammaV B i
  let h := mask a D u
  let j := mask b S v
  let r := branchPrice B i a b
  bill 24 r (X (i+1)) +
  bill ((24/K : ℕ) : ℤ) (leftOver K (X i) h r) (leftOver K S h r) +
  bill ((24/K : ℕ) : ℤ) (leftOver K (X i) j r) (leftOver K D j r) +
  bill (-3) h u + bill (-3) j v

def recRow (B : ℕ) (i : Fin 3) : Q :=
  bill 3 (fun v => 8*X (i+1) v - gamma B i v) (fun v => 8*T v - gamma B i v)

def dualRow (K B : ℕ) (i : Fin 3) : Q :=
  if K=0 then recRow B i else join4 (branch K B i)

def dualScore (K B : ℕ) : Q :=
  bill (8*(K:ℤ)) T T + bill (-16*(K:ℤ)) T P + bill 24 Y (eta B) +
  bill (24*(B:ℤ)) Y Y + bill (-32*(B:ℤ)) Y P + bill (-128) Y T +
  add3 (dualRow K B)

inductive Mode where
  | one | lin | raw | rawAll | parAll | recOnly | half | split | quarter | eighth
  deriving DecidableEq

def Mode.cost : Mode → Q
  | .one => linScore 0
  | .lin => join3 linScore
  | .raw => rawScore
  | .rawAll => dualScore 8 0
  | .parAll => dualScore 8 2
  | .recOnly => dualScore 0 2
  | .half => dualScore 4 2
  | .split => dualScore 8 1
  | .quarter => dualScore 2 2
  | .eighth => dualScore 1 2

def colTest (m : Mode) (v : Quote) : Bool :=
  match m with
  | .lin => decide (8*Y v ≤ 3*P v)
  | _ => true

def rowTest (m : Mode) (v : Quote) (L : List Quote) : Bool :=
  L.all (fun u => decide (m.cost v u ≤ 0))

def tableTest (m : Mode) : List Quote → Bool
  | [] => true
  | v :: l => (colTest m v && rowTest m v (v::l)) && tableTest m l

abbrev Five := Fin 5
abbrev Layer := Five → Ray
abbrev Rate := Five → ℕ

structure Slice where
  lo : Layer
  hi : Layer

def avg (a b : Ray) : Ray :=
  ⟨(a.x+b.x)/2,(a.z+b.z)/2,(a.w+b.w)/2,(a.q+b.q)/2,(a.s+b.s)/2,(a.d+b.d)/2⟩

def exactAvg (a b : Ray) : Bool :=
  decide ((a.x+b.x) % 2=0 ∧ (a.z+b.z) % 2=0 ∧ (a.w+b.w) % 2=0 ∧
    (a.q+b.q) % 2=0 ∧ (a.s+b.s) % 2=0 ∧ (a.d+b.d) % 2=0)

def Slice.mid (A : Slice) : Layer := fun i => avg (A.lo i) (A.hi i)
def Slice.lower (A : Slice) : Slice := ⟨A.lo,A.mid⟩
def Slice.upper (A : Slice) : Slice := ⟨A.mid,A.hi⟩

def rebalance (A : Layer) (i j : Five) : Layer :=
  fun k => if k=i then avg (A i) (A j) else A k

def Slice.sub (A : Slice) (i j : Five) : Slice :=
  ⟨rebalance A.lo i j, rebalance A.hi i j⟩

def Slice.quotes (A : Slice) (l h : Rate) : Bool × Five → Quote :=
  fun z => if z.1 then ⟨A.hi z.2,h z.2⟩ else ⟨A.lo z.2,l z.2⟩

def qlist (A : Layer) (l : Rate) : List Quote :=
  [⟨A 0,l 0⟩,⟨A 1,l 1⟩,⟨A 2,l 2⟩,⟨A 3,l 3⟩,⟨A 4,l 4⟩]

def quoteList (A : Slice) (l h : Rate) : List Quote := qlist A.lo l ++ qlist A.hi h

inductive Tree where
  | leaf (mode : Mode) (l h : Rate)
  | bis (i j : Five) (l r : Tree)
  | half (l r : Tree)

def layerTest (A : Slice) : Bool :=
  ([0,1,2,3,4] : List Five).all fun i => exactAvg (A.lo i) (A.hi i)

def cellTest (small : Bool) (A : Slice) : Tree → Bool
  | .leaf m l h =>
      decide ((m = .one) ↔ small = true) && tableTest m (quoteList A l h)
  | .bis i j l r =>
      (((decide (i ≠ j) && exactAvg (A.lo i) (A.lo j)) && exactAvg (A.hi i) (A.hi j)) &&
        cellTest small (A.sub j i) l) && cellTest small (A.sub i j) r
  | .half l r =>
      (layerTest A && cellTest small A.lower l) && cellTest small A.upper r

inductive Path where
  | xxyy | xyxy | xyyx | yxxy | yxyx | yyxx

def Path.left : Path → Five → Fin 3
  | .xxyy => ![0,1,2,2,2]
  | .xyxy => ![0,1,1,2,2]
  | .xyyx => ![0,1,1,1,2]
  | .yxxy => ![0,0,1,2,2]
  | .yxyx => ![0,0,1,1,2]
  | .yyxx => ![0,0,0,1,2]

def Path.right : Path → Five → Fin 3
  | .xxyy => ![0,0,0,1,2]
  | .xyxy => ![0,0,1,1,2]
  | .xyyx => ![0,0,1,2,2]
  | .yxxy => ![0,1,1,1,2]
  | .yxyx => ![0,1,1,2,2]
  | .yyxx => ![0,1,2,2,2]

def units : ℕ := 80530636800

def xs (small side : Bool) : Fin 3 → ℕ × ℕ × ℕ :=
  let M := units
  if small then
    if side then ![(0,0,M),(39*(M/64),25*(M/64),0),(0,M,0)]
    else ![(0,0,M),(39*(M/64),0,25*(M/64)),(39*(M/64),25*(M/64),0)]
  else if side then ![(M,0,0),(M/2,0,M/2),(M/3,M/3,M/3)]
    else ![(M,0,0),(M/2,M/2,0),(M/3,M/3,M/3)]

def ts (small side up : Bool) : Fin 3 → ℕ × ℕ × ℕ :=
  let M := units
  let q := if small then M/10 else if up then 11*(M/25) else M/10
  let l := if small then 0 else q/3
  let t := if small then M else M-q/2
  if side then ![(q,l,0),(q,t/2,t/2),(q,l/2,l/2)]
  else ![(q,l,0),(q,t,0),(q,t/2,t/2)]

def mergeRay (a b : ℕ × ℕ × ℕ) : Ray := ⟨a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2⟩

def rootLayer (small side diag up : Bool) (p : Path) : Layer :=
  fun i => mergeRay (xs small side (p.left i)) (ts small diag up (p.right i))

def rootSlice (small side diag : Bool) (p : Path) : Slice :=
  ⟨rootLayer small side diag false p,rootLayer small side diag true p⟩

def leaf5 (m : Mode) (a b c d e f g h i j : ℕ) : Tree := .leaf m ![a,b,c,d,e] ![f,g,h,i,j]
def single5 (a b c d e : ℕ) : Tree := .leaf .one ![a,b,c,d,e] ![a,b,c,d,e]

/-- The integer checker may be certified before importing any real analysis. -/
def Seen (small : Bool) (A : Slice) : Prop :=
  ∃ tree : Tree, cellTest small A tree = true

theorem seen_half (small : Bool) (A : Slice) (ok : layerTest A = true)
    (lo : Seen small A.lower) (hi : Seen small A.upper) : Seen small A := by
  obtain ⟨l,hl⟩ := lo
  obtain ⟨h,hh⟩ := hi
  refine ⟨.half l h, ?_⟩
  rw [cellTest, ok, hl, hh]
  decide

theorem seen_bis (small : Bool) (A : Slice) (i j : Five)
    (ok : ((decide (i ≠ j) && exactAvg (A.lo i) (A.lo j)) &&
      exactAvg (A.hi i) (A.hi j)) = true)
    (left : Seen small (A.sub j i)) (right : Seen small (A.sub i j)) :
    Seen small A := by
  obtain ⟨l,hl⟩ := left
  obtain ⟨h,hh⟩ := right
  refine ⟨.bis i j l h, ?_⟩
  rw [cellTest, ok, hl, hh]
  decide

def AllSeen : Prop :=
  ∀ (small side diag : Bool), (small = true → diag = false) →
    ∀ p : Path, Seen small (rootSlice small side diag p)

end Affine013.Cert
