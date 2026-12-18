import Conjectures.MolsTen.UuTargetKleinThree.Support
import Conjectures.MolsTen.UuTargetKleinThree.Join00
import Conjectures.MolsTen.UuTargetKleinThree.Join01
import Conjectures.MolsTen.UuTargetKleinThree.Join02
import Conjectures.MolsTen.UuTargetKleinThree.Join03
import Conjectures.MolsTen.UuTargetKleinThree.Join04
import Conjectures.MolsTen.UuTargetKleinThree.Join05
import Conjectures.MolsTen.UuTargetKleinThree.Join06
import Conjectures.MolsTen.UuTargetKleinThree.Join07

namespace KThree.SupportBatch3

theorem full : Region 0 237 := (union (union (union band_0 band_1) (union band_2 band_3)) (union (union band_4 band_5) (union band_6 band_7)))

end KThree.SupportBatch3

theorem Conjectures.MolsTen.UuTargetKleinThree : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let kleinVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let klein3 : Fin 16 → Point := ![(2,2),(1,4),(4,1),(0,5),(5,1),(0,6),(6,0),(2,3),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(3,3),(9,1)]
  exact (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (klein3 x) = kleinVal x a)) := by
  exact KThree.SupportBatch3.finish KThree.SupportBatch3.full
