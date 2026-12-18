import Conjectures.MolsTen.UuTargetKleinFour.WheelModel

namespace KTen.Front

def tiles (rev : Nat) := arrangements.getD rev []
def dir (a : Ax) : Nat := if a = 2 then 1 else 0
def index (e : Edge) := ix e.1.val e.2.val
def box (r c h : Nat) (i : Nat) := subEdge (openSet r h) (openSet c h) i
def MarkHit (f : Packed) (m : MMap) (a : Ax) (h : Mark) (d : Fin 2) (q : Nat) : Prop :=
  ∃ i w : Nat, i < 16 ∧ (tiles (dir a))[i]? = some w ∧
    box (coord f (a+1)) (coord f (a+2)) h.val i = index (m a h d) ∧ w.testBit q = true
def Meet (f : Packed) (m : MMap) (a : Ax) (h : Mark) (v : Nat) : Prop :=
  ∃ k : Nat, k < 2 ∧
    ((MarkHit f m a h 0 (v+36*k) ∧ MarkHit f m a h 1 (v+36*k+72)) ∨
     (MarkHit f m a h 1 (v+36*k) ∧ MarkHit f m a h 0 (v+36*k+72)))

end KTen.Front
