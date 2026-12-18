import Conjectures.MolsTen.UuTargetKleinFour.Model

namespace KTen

def unpack (w : Nat) (p : Place) : Un := Fin.ofNat 6 (Nat.land (Nat.shiftRight w (3*p.val)) 7)
def cell3 (w x : Nat) : Nat := Nat.land (Nat.shiftRight w (Nat.mul 3 x)) 7
def remap (w : Nat) (x : Un) : Un := Fin.ofNat 6 (cell3 w x.val)
def predMap (k : Nat) : Nat :=
  if k = 0 then 0x23445 else if k = 1 then 0x23541 else if k = 2 then 0x23a42 else 0x254c1
def VoidEdge (k : Nat) (x y : Un) : Prop := y = x ∨ y = remap (predMap k) x
structure IsoOk (r c : Nat) (g : Packed) : Prop where
  shape : g.1 < 4
  rows : Function.Bijective (remap g.2.1)
  cols : Function.Bijective (remap g.2.2)
  image : ∀ x y, VoidEdge g.1 (remap g.2.1 x) (remap g.2.2 y) ↔
    ∃ p, x = unpack r p ∧ y = unpack c p

end KTen
