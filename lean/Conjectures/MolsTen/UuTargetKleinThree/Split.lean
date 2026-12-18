import Conjectures.MolsTen.UuTargetKleinThree.Model
import Conjectures.MolsTen.UuTargetKleinFour.Split

namespace KThree
open KTen

open Classical in
noncomputable def fakeCol (m : MMap) (a : Ax) (e : Edge) : Nat :=
  if h : ∃ hd : Mark × Fin 2, m a hd.1 hd.2 = e then
    (KTen.shade (Classical.choose h).1 (Classical.choose h).2).val
  else 0

theorem toKTenMiddle {f : FMap} {t : TMap} {c : ColMap} {m : MMap}
    (hm : Middle3 f t c m) : KTen.Middle f t (fakeCol m) m := by
  classical
  refine ⟨?_, hm.left, hm.right, hm.leftNe, hm.rightNe, hm.apart, hm.inject, hm.disj⟩
  intro a h d
  have hex : ∃ hd : Mark × Fin 2, m a hd.1 hd.2 = m a h d := ⟨(h, d), rfl⟩
  unfold fakeCol
  rw [dite_eq_left hex]
  have heq : Classical.choose hex = (h, d) :=
    hm.inject a (Classical.choose_spec hex)
  rw [heq]

theorem split3_sound (f : Packed) (t : TMap) (c : ColMap) (m : MMap)
    (hf : Legal (decode f)) (hm : Middle3 (decode f) t c m) (h : Mark) :
    ∃ x y z : Nat, x < 6 ∧ y < 6 ∧ z < 6 ∧
      KTen.Front.Meet f m 0 h (6*x+y) ∧
      KTen.Front.Meet f m 1 h (6*y+z) ∧
      KTen.Front.Meet f m 2 h (6*x+z) :=
  KTen.Front.split_sound f t (fakeCol m) m hf (toKTenMiddle hm) h

end KThree
