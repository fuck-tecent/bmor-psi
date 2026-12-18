import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.LeafBridge
import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Bipartite
import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Distances

namespace Independent180

theorem refute_of_domination_bound (lower : DominationBound) : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 
      let L := sSup {m : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
        (Finset.univ.filter (fun v : V => T.degree v = 1)).card = m}
      let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
      let E := fun v : V => (Finset.univ.filter (fun w : V => Even (G.dist v w))).card
      ∀ v : V, 1 + G.indepNum + E v ≤ L + b) := by
  intro h
  have hc := h (Fin 81) witnessGraph witness_connected 0
  dsimp only at hc
  have hL := leaf_sup_upper_of lower
  have hb := bipartite_upper
  have hh := right_lower
  omega

end Independent180
