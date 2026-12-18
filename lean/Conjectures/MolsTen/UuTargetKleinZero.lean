import Conjectures.MolsTen.UuTargetKleinZero.Support
import Conjectures.MolsTen.UuTargetKleinZero.Join00
import Conjectures.MolsTen.UuTargetKleinZero.Join01
import Conjectures.MolsTen.UuTargetKleinZero.Join02
import Conjectures.MolsTen.UuTargetKleinZero.Join03
import Conjectures.MolsTen.UuTargetKleinZero.Join04
import Conjectures.MolsTen.UuTargetKleinZero.Join05
import Conjectures.MolsTen.UuTargetKleinZero.Join06
import Conjectures.MolsTen.UuTargetKleinZero.Join07

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero.Batch

theorem full : Region 0 131 := (union (union (union band_0 band_1) (union band_2 band_3)) (union (union band_4 band_5) (union band_6 band_7)))

end KZero.Batch

theorem Conjectures.MolsTen.UuTargetKleinZero : (by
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
  let klein0 : Fin 16 → Point := ![(4,0),(5,1),(1,4),(0,5),(1,6),(0,7),(6,1),(7,0),(0,8),(1,9),(2,3),(3,2),(2,2),(3,3),(8,0),(9,1)]
  exact (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (klein0 x) = kleinVal x a)) := by
  exact KZero.Batch.finish KZero.Batch.full
