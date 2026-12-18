import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Certificate
import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.LeafBridge

namespace Independent180
open Finset SimpleGraph

theorem connected_domination_lower (D : Finset (Fin 81)) (hQ : Q ⊆ D)
    (hdom : ∀ v : Fin 81, ∃ w ∈ D, witnessGraph.Adj v w)
    (hconn : (witnessGraph.induce (D : Set (Fin 81))).Connected) : 37 ≤ D.card := by
  by_contra hn
  have hbound : D.card ≤ 36 := by omega
  exact certificate_unsatisfiable (assignment D) (initial_valid D hbound hQ hdom hconn)

theorem leaf_sup_upper : by
    classical
    exact sSup {m : ℕ | ∃ H : SimpleGraph (Fin 81), H ≤ witnessGraph ∧ H.IsTree ∧
      (univ.filter (fun v : Fin 81 => H.degree v = 1)).card = m} ≤ 44 :=
  leaf_sup_upper_of connected_domination_lower

end Independent180
