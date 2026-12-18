import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Graph
import Mathlib.Data.List.FinRange

namespace Independent180

def enumerate (s : Finset (Fin 81)) : List (Fin 81) :=
  (List.finRange 81).filter (fun v => decide (v ∈ s))

@[simp] theorem mem_enumerate (s : Finset (Fin 81)) (v : Fin 81) :
    v ∈ enumerate s ↔ v ∈ s := by
  simp [enumerate]

end Independent180
