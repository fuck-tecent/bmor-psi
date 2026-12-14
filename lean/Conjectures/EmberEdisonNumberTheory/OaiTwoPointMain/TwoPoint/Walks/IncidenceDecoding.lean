import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.Walks.ColumnDecoder
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.Walks.ReducedIncidenceWalk

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.Walks.IncidenceDecoding

-/

namespace OAI

namespace TwoPointCorrelations

variable {ι V W : Type*}

theorem incidenceVertices_length (i : ι) (steps : List (V × ι)) :
    (incidenceVertices i steps).length = 2 * steps.length + 1 := by
  induction steps generalizing i with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      simp only [incidenceVertices, List.length_cons, ih]
      omega

theorem evenEntries_incidenceVertices (f : ι ⊕ V → W) (i : ι) (steps : List (V × ι)) :
    evenEntries ((incidenceVertices i steps).map f) =
      (i :: steps.map Prod.snd).map (fun j => f (.inl j)) := by
  induction steps generalizing i with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      simpa only [incidenceVertices, List.map_cons, evenEntries] using
        congrArg (fun l => f (.inl i) :: l) (ih j)

theorem evenEntries_incidenceVertices_length (i : ι) (steps : List (V × ι)) :
    (evenEntries (incidenceVertices i steps)).length = steps.length + 1 := by
  have h := evenEntries_incidenceVertices (fun x : ι ⊕ V => x) i steps
  simpa using congrArg List.length h

end TwoPointCorrelations

end OAI
