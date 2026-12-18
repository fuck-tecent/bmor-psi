import Conjectures.MolsTen.UuTargetKleinFour.Cuts

namespace KTen.Front

def key (g : Packed) (e : Edge) : Edge := (remap g.2.1 e.1, remap g.2.2 e.2)
def wire (g : Packed) (t : Nat) (h : Mark) :=
  links g.1 (canonical g.2.1 g.2.2 (slot t h.val))
def chosen (g : Packed) (t i : Nat) (h : Mark) := codeAt (wire g t h) i

structure Witness (g : Packed) (t i : Nat) (c : Edge → Nat) : Prop where
  shape : g.1 < 4
  count : i < 224
  bound : ∀ m, chosen g t i m < 82
  inject : Function.Injective (chosen g t i)
  colorBound : ∀ e, c e ≤ 4
  paints : ∀ m e, c e = m.val ↔ (pm g.1 (chosen g t i m)).testBit (index (key g e)) = true

theorem index_lt (e : Edge) : index e < 36 := by
  change 6 * e.1.val + e.2.val < 36
  omega

theorem index_inj : Function.Injective index := by
  intro e u h
  change 6 * e.1.val + e.2.val = 6 * u.1.val + u.2.val at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem read_slot (t : Packed) (a : Ax) (h : Mark) :
    slot (coord t a) h.val = index (readT t a h) := by
  have aux : ∀ z : Fin 64, Nat.mod z.val 36 =
      6 * (Fin.ofNat 6 (z.val / 6)).val + (Fin.ofNat 6 z.val).val := by decide
  let z := Nat.land (Nat.shiftRight (coord t a) (6 * h.val)) 63
  have lt : z < 64 := Nat.lt_succ_of_le Nat.and_le_right
  exact aux ⟨z,lt⟩

theorem canon_index (g : Packed) (e : Edge) :
    canonical g.2.1 g.2.2 (index e) = index (key g e) := by
  have aux : ∀ e : Edge, Fin.ofNat 6 (index e / 6) = e.1 ∧ Fin.ofNat 6 (index e) = e.2 := by decide
  unfold canonical
  rw [(aux e).1,(aux e).2]
  rfl

end KTen.Front
