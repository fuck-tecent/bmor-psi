import Mathlib

open Finset

namespace WaringResidues

theorem mod8 (a : ZMod 8) : ∃ x : Fin 4 → ZMod 8, ∑ i, x i ^ 2 = a := by
  let w : ZMod 8 → Fin 4 → ZMod 8 := ![
    ![0, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, 1, 1],
    ![0, 1, 1, 1],
    ![1, 1, 1, 1],
    ![0, 0, 1, 2],
    ![0, 1, 1, 2],
    ![1, 1, 1, 2]]
  have check : ∀ t : ZMod 8, ∑ i, w t i ^ 2 = t := by decide
  exact ⟨w a, check a⟩

theorem mod27 (a : ZMod 27) : ∃ x : Fin 4 → ZMod 27, ∑ i, x i ^ 3 = a := by
  let w : ZMod 27 → Fin 4 → ZMod 27 := ![
    ![0, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, 1, 1],
    ![0, 1, 1, 1],
    ![1, 1, 1, 1],
    ![2, 2, 2, 2],
    ![0, 2, 2, 5],
    ![2, 2, 2, 4],
    ![0, 0, 0, 2],
    ![0, 0, 1, 2],
    ![0, 1, 1, 2],
    ![1, 1, 1, 2],
    ![0, 1, 1, 4],
    ![1, 1, 1, 4],
    ![2, 2, 2, 5],
    ![0, 2, 5, 5],
    ![0, 0, 2, 2],
    ![0, 1, 2, 2],
    ![1, 1, 2, 2],
    ![0, 1, 2, 4],
    ![0, 0, 4, 4],
    ![0, 1, 4, 4],
    ![1, 1, 4, 4],
    ![2, 2, 5, 5],
    ![0, 2, 2, 2],
    ![1, 2, 2, 2],
    ![0, 2, 2, 4]]
  have check : ∀ t : ZMod 27, ∑ i, w t i ^ 3 = t := by decide
  exact ⟨w a, check a⟩

end WaringResidues
