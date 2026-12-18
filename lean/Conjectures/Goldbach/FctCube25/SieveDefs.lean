import Conjectures.Erdos.Oai14Beal.EdwardsPart02

/- Bit masks for fifth powers of binary forms.
   The bit replication and branching routines come from OAI's Pair sieve.
   The polynomial here is the integral degree-twelve Edwards form. -/
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Edwards

namespace CubeTwentyFive.Sieve

def bias : ℕ := 5500
def width : ℕ := 11001

def mods : List ℕ := [11,25,31,41,61,71,101,131]

def coeff (v : Form ℕ) (n : ℕ) : Form ℕ :=
  ⟨v.a0,
   12 * v.a1 * n^1,
   66 * v.a2 * n^2,
   220 * v.a3 * n^3,
   495 * v.a4 * n^4,
   792 * v.a5 * n^5,
   132 * v.a6 * n^6,
   792 * v.a7 * n^7,
   495 * v.a8 * n^8,
   220 * v.a9 * n^9,
   66 * v.a10 * n^10,
   12 * v.a11 * n^11,
   v.a12 * n^12⟩

def value (w : Form ℕ) (m : ℕ) : ℕ :=
  ((((((((((((w.a0 * m + w.a1) * m + w.a2) * m + w.a3) * m + w.a4) * m + w.a5) * m + w.a6) * m + w.a7) * m + w.a8) * m + w.a9) * m + w.a10) * m + w.a11) * m + w.a12)

def residues (q : ℕ) : ℕ :=
  Pair.unionBits q fun i => Nat.shiftLeft 1 ((i.pow 5).mod q)

def cell (v : Form ℤ) (q n t : ℕ) : ℕ :=
  let w := coeff (v.map (fun a => (a % (q : ℤ)).toNat)) n
  let m := t.add (q.sub (bias.mod q))
  let r := (value w m).mod q
  Nat.shiftLeft (((residues q).shiftRight r).land 1) t

def grid (v : Form ℤ) (q : ℕ) : ℕ :=
  Pair.unionBits q fun n =>
    Nat.shiftLeft (Pair.unionBits q (cell v q n)) (q.mul n)

def word (v : Form ℤ) (q n : ℕ) : ℕ :=
  ((grid v q).shiftRight (q.mul (n.mod q))).land (Pair.low q)

def strip (v : Form ℤ) (n q : ℕ) : ℕ :=
  Pair.copies q (width/q + 1) (word v q n)

def mask (v : Form ℤ) (n : ℕ) : ℕ :=
  Pair.sift (strip v n) mods (Pair.low width)

def reject (v : Form ℤ) (n t : ℕ) : Bool :=
  let m : Diff := ⟨t,bias⟩
  m.mag.gcd n != 1 ||
  let zy := Search.eval (v.map Int.cast) m n
  let d := zy.1.mag
  d.ble 1 || d.gcd zy.2.mag != 1 ||
  let b := Pair.bisect 5 d 36 0
  (b^5 < d && d < (b+1)^5)

end CubeTwentyFive.Sieve
