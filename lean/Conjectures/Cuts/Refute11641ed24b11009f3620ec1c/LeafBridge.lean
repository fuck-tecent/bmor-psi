import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Internals

namespace Independent180
open Finset SimpleGraph

def DominationBound : Prop := ∀ D : Finset (Fin 81), Q ⊆ D →
    (∀ v : Fin 81, ∃ w ∈ D, witnessGraph.Adj v w) →
    (witnessGraph.induce (D : Set (Fin 81))).Connected → 37 ≤ D.card

theorem spanning_leaves_bound_of (lower : DominationBound)
    (H : SimpleGraph (Fin 81)) [DecidableRel H.Adj] (hHG : H ≤ witnessGraph)
    (hH : H.IsTree) : (univ.filter (fun v : Fin 81 => H.degree v = 1)).card ≤ 44 := by
  classical
  have hD := lower (internals H) (Q_internals H hHG hH.connected)
    (internals_total_domination H hHG hH.connected) (internals_connected H hHG hH.connected)
  have hp := internals_leaves_partition H
  omega

theorem leaf_sup_upper_of (lower : DominationBound) : by
    classical
    exact sSup {m : ℕ | ∃ H : SimpleGraph (Fin 81), H ≤ witnessGraph ∧ H.IsTree ∧
      (univ.filter (fun v : Fin 81 => H.degree v = 1)).card = m} ≤ 44 := by
  classical
  apply csSup_le'
  rintro m ⟨H, hHG, hH, rfl⟩
  exact spanning_leaves_bound_of lower H hHG hH

end Independent180
