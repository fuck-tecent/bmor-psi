import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Graph
import Mathlib.Combinatorics.SimpleGraph.Metric

/- 从根点的层数和前驱边直接证明真实图距离，独立于任何上游证明代码。 -/

namespace Independent180
open Finset SimpleGraph

theorem root_walk (v : Fin 81) : ∃ p : witnessGraph.Walk 0 v, p.length = depth v := by
  generalize hn : depth v = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = 0
    · subst v
      refine ⟨.nil, ?_⟩
      simpa only [Walk.length_nil, depth_zero] using hn
    have hp := parent_depth v hv
    obtain ⟨p, hlen⟩ := ih (depth (parent v)) (by omega) (parent v) rfl
    refine ⟨p.concat (parent_edge v hv), ?_⟩
    rw [Walk.length_concat, hlen]
    omega

theorem witness_connected : witnessGraph.Connected := by
  refine ⟨?_⟩
  intro u v
  obtain ⟨p, _⟩ := root_walk u
  obtain ⟨q, _⟩ := root_walk v
  exact p.reachable.symm.trans q.reachable

theorem depth_walk {u v : Fin 81} (p : witnessGraph.Walk u v) :
    depth v ≤ depth u + p.length := by
  induction p with
  | nil => simp
  | @cons u t v edge p ih =>
    have h := edge_depth t u edge.symm
    rw [Walk.length_cons]
    omega

theorem distance_depth (v : Fin 81) : witnessGraph.dist 0 v = depth v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := root_walk v
    simpa only [hp] using witnessGraph.dist_le p
  · obtain ⟨p, hp⟩ := witness_connected.exists_walk_length_eq_dist 0 v
    have h := depth_walk p
    simpa only [hp, depth_zero, Nat.zero_add] using h

theorem even_distance_count :
    (univ.filter (fun v : Fin 81 => Even (witnessGraph.dist 0 v))).card = 62 := by
  simp_rw [distance_depth]
  exact even_depth_count

theorem independent_lower : 50 ≤ witnessGraph.indepNum := by
  have hind : witnessGraph.IsIndepSet (I : Set (Fin 81)) := by
    intro u hu v hv _
    exact I_independent u hu v hv
  have bound := hind.card_le_indepNum
  rwa [card_I] at bound

theorem right_lower :
    113 ≤ 1 + witnessGraph.indepNum +
      (univ.filter (fun v : Fin 81 => Even (witnessGraph.dist 0 v))).card := by
  rw [even_distance_count]
  have h := independent_lower
  omega

end Independent180
