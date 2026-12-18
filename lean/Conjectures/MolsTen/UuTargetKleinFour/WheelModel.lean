import Conjectures.MolsTen.UuTargetKleinFour.PlaneDefs

namespace KTen.Front

def pm (k i : Nat) : Nat := get (wheel k).2.1 (36*i) 0xfffffffff
def links (k e : Nat) : Nat := (wheel k).2.2.2.getD e 0
def hits (k e : Nat) : Nat := get (wheel k).2.2.1 (82*e) (2^82-1)
def quart (i j l n : Nat) : List Nat := [i,j,l,n]
def Quad (k i j l n : Nat) : Prop :=
  i < j ∧ j < l ∧ l < n ∧ n < 82 ∧
  pm k i ≠ 0 ∧ pm k j ≠ 0 ∧ pm k l ≠ 0 ∧ pm k n ≠ 0 ∧
  pm k i &&& pm k j = 0 ∧ pm k i &&& pm k l = 0 ∧ pm k i &&& pm k n = 0 ∧
  pm k j &&& pm k l = 0 ∧ pm k j &&& pm k n = 0 ∧ pm k l &&& pm k n = 0
def EdgePaint (k : Nat) (d : Edge → Nat) : Prop :=
  (∀ e, d e ≤ 4) ∧ (∀ e, d e = 4 ↔ VoidEdge k e.1 e.2) ∧
  (∀ e g, d e < 4 → d e = d g → e.1 = g.1 ∨ e.2 = g.2 → e = g)
def Covers (k : Nat) (d : Edge → Nat) (r : Mark → Nat) : Prop :=
  Function.Injective r ∧
  (∀ m, r m < 82) ∧
  (∀ m x y, d (x,y) = m.val ↔ (pm k (r m)).testBit (ix x.val y.val) = true)

end KTen.Front
