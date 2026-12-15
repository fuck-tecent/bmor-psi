import Conjectures.Cuts.Refuteb00060f70a9973a6abaef17e.Supply567
import Conjectures.Cuts.Refuteb00060f70a9973a6abaef17e.Stats567

/- Peilin Liu, A superquadratic Ramsey lower bound for the single-edge
   subdivision of K4 (13 December 2026).
   https://github.com/peilinliu66-dev/number-theory-notes/blob/4806cba98f15e64781335a06422da12e14761411/Erdos-567-H5.md
   The third graph is isomorphic to that subdivision.  Only its
   nonlinearity is needed for the negation of the conjunction. -/

theorem Conjectures.Cuts.Refuteb00060f70a9973a6abaef17e : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let graphRamsey {α β : Type} [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β) : ℕ := sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ };
let linear {V : Type} [Fintype V] (G : SimpleGraph V) := ∃ c : ℝ, 0 < c ∧
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)), (∀ v, ∃ w, H.Adj v w) → (graphRamsey G H : ℝ) ≤ c * H.edgeSet.ncard;
let cube := SimpleGraph.fromRel (fun u v : Fin 3 → Bool =>
  (Finset.univ.filter (fun i => u i ≠ v i)).card = 1);
let H : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3;
linear cube ∧ linear (SimpleGraph.fromRel (fun u v : Bool × Fin 3 => u.1 ≠ v.1)) ∧ linear H
)) := by
  apply PL567.refutation
  apply PL567.Lift.supply
  intro S K V _ _ _ _ _ G q D₀ U β size he hs hk hv g deg hq
  exact PL567.Lift.failure β size he hs hk hv g deg hq

