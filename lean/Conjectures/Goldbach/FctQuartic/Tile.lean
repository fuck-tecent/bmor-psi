namespace Quartic.Tile
noncomputable section
def low (n : Nat) : Nat := (Nat.shiftLeft 1 n).sub 1
def copies (q n word : Nat) : Nat := ((low (q*n)).div (low q)).mul word
def unionBits (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun a s => Nat.lor (f a) s) n
def sqr (q : Nat) := unionBits q fun t => Nat.shiftLeft 1 (((t.pow 2).mod q).mul q)

def tab (q : Nat) :=
  let s := sqr q
  let pat := s.lor (s.shiftLeft (q.mul q))
  unionBits q fun t =>
    let r := (((t.mul 315).pow 7).mul 32).mod q
    (pat.shiftRight (r.mul q)).shiftLeft t
def stripe (q b : Nat) :=
  let i := ((((b.mul 2520).add 1).pow 7).mod q)
  let w := ((tab q).shiftRight (i.mul q)).land (low q)
  copies q ((1180 / q)+1) w
def pack (q : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun b _ => (stripe q b).land (low 1180))
    (fun _ f b n =>
      Bool.rec
        (let m := n.div 2
         (f b m).lor ((f (b.add m) (n.sub m)).shiftLeft (m.mul 1180)))
        ((stripe q b).land (low 1180))
        (n.ble 1))
def extend (v n : Nat) := v.lor (v.shiftLeft n)
def wide (q : Nat) : Nat :=
  let v := pack q 8 0 q
  Nat.rec (motive := fun _ => Nat) v (fun i s =>
    Bool.rec (extend s ((q.mul 1180).shiftLeft i)) s ((q.add 209).ble (q.shiftLeft i))) 8
def qs : List (Nat × Nat) := [(29,7), (43,40), (71,55), (113,80), (127,25), (163,74), (157,1), (151,93), (149,114), (139,124), (137,127), (131,89), (109,9), (107,89), (103,86), (101,59), (97,93), (89,13), (83,39), (79,78), (73,54), (67,10), (61,55), (59,3), (53,35), (47,10), (41,22), (37,2), (31,25), (23,13), (19,7), (17,2), (13,9), (11,8)]
def l7 : List (Nat × Nat) := [(0,0), (0,2), (0,6), (1,0), (1,4), (1,5), (2,2), (2,3), (2,5), (3,0), (3,1), (3,3), (4,1), (4,5), (4,6), (5,3), (5,4), (5,6), (6,1), (6,2), (6,4)]
def l9 : List (Nat × Nat) := [(0,0), (0,3), (0,6), (0,7), (1,2), (1,5), (1,8), (2,1), (2,2), (2,4), (2,7), (3,0), (3,3), (3,4), (3,6), (4,2), (4,5), (4,8), (5,1), (5,4), (5,7), (5,8), (6,0), (6,1), (6,3), (6,6), (7,2), (7,5), (7,8), (8,1), (8,4), (8,5), (8,7)]
def l5 : List (Nat × Nat) := [(0,0), (0,3), (0,4), (1,0), (1,1), (1,2), (2,1), (2,2), (2,4), (3,2), (3,3), (4,1), (4,3), (4,4)]

def off (q d u r : Nat) := (((u.mul d).add (q.mul 1015)).sub r).mod q
def filt (r t u v : Nat) (z : Nat × Nat) :=
  (wide z.1).shiftRight (((off z.1 z.2 u r).mul 1180).add (off z.1 z.2 v t))
def start := copies 1180 209 (low 1015)
def bits (r t u v : Nat) :=
  List.rec (motive := fun _ => Nat) start (fun z _ w => w.land (filt r t u v z)) qs
def bisect (i d : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun a => a) (fun b next a =>
    let m := a.add (Nat.shiftLeft 1 b)
    next (Bool.rec a m ((m.pow i).ble d)))
def allBits (p : Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec
    (fun start m => m.beq 0 || (m.beq 1 && p start))
    (fun b next start m =>
      let width := Nat.shiftLeft 1 b
      m.beq 0 || (next start (m.land (low width)) && next (start.add width) (m.shiftRight width)))
def xval (r u i : Nat) : Int := 1+8*((u:Int)+315*i-315*r)
def zval (t v j : Nat) : Int := (v:Int)+315*j-315*t
def reject (r t u v k : Nat) : Bool :=
  let a := xval r u (k / 1180)
  let b := zval t v (k % 1180)
  let n := (a^7+32*b^7).toNat
  let w := bisect 2 n 72 0
  b == 0 || n.ble 1 || a.natAbs.gcd b.natAbs != 1 || (w^2 < n && n < (w+1)^2)
def row (r t u v : Nat) := allBits (reject r t u v) 18 0 (bits r t u v)
def crt (a b c : Nat) := (((a.mul 225).add (b.mul 280)).add (c.mul 126)).mod 315
def check (r t : Nat) (a : Nat × Nat) :=
  l9.all fun b => l5.all fun c =>
    row r t (crt a.1 b.1 c.1) (crt a.2 b.2 c.2)
end
end Quartic.Tile
