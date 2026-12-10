import Conjectures.Erdos.P1016.DegreeReduction

theorem Conjectures.Erdos.P1016 : ((
letI := Classical.propDecidable;
let Pancyclic (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ n → ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length = k;
let logStar (n : ℕ) : ℕ := sInf {k : ℕ | (Nat.log2^[k]) n ≤ 1};
∃ C : ℝ, ∀ (n h : ℕ),
  (∀ h' : ℕ, (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n + h' ∧ Pancyclic n G) → h ≤ h') →
  (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n + h ∧ Pancyclic n G) →
  Real.logb 2 (n : ℝ) + (logStar n : ℝ) - C ≤ (h : ℝ)
)) :=
  PancyclicPaper.lower_bound_of_connected_forest_at_scales PancyclicPaper.connected_forest_bounds
