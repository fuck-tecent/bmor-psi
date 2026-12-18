import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Graph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

namespace Independent180
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- A middle vertex of a path has two different neighbours. -/
theorem middle_degree_ne_one {u v w z : V} (huv : H.Adj u v) (hvw : H.Adj v w)
    (p : H.Walk w z) (hp : (p.cons hvw |>.cons huv).IsPath) : H.degree v ≠ 1 := by
  intro hd
  obtain ⟨a, ha, uniq⟩ := (H.degree_eq_one_iff_existsUnique_adj).mp hd
  have hu : u = a := uniq u huv.symm
  have hw : w = a := uniq w hvw
  have hn := (SimpleGraph.Walk.cons_isPath_iff huv (p.cons hvw)).mp hp
  have hm : w ∈ (p.cons hvw).support := by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    exact Or.inr p.start_mem_support
  have he : u = w := hu.trans hw.symm
  exact hn.2 (he ▸ hm)

/-- Paths between nonleaves stay in the nonleaves. -/
theorem path_nonleaves {u v : V} (p : H.Walk u v) (hp : p.IsPath)
    (hu : H.degree u ≠ 1) (hv : H.degree v ≠ 1) :
    ∀ x ∈ p.support, H.degree x ≠ 1 := by
  induction p with
  | nil => simpa using hu
  | @cons u t v hut p ih =>
    have ht : H.degree t ≠ 1 := by
      cases p with
      | nil => exact hv
      | @cons t w v htw rest => exact middle_degree_ne_one H hut htw rest hp
    have hrest := ih hp.of_cons ht hv
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact hrest x hx

/-- The first step toward a nonleaf is a nonleaf. -/
theorem first_nonleaf {u t v : V} (hut : H.Adj u t) (p : H.Walk t v)
    (hp : (p.cons hut).IsPath) (hv : H.degree v ≠ 1) : H.degree t ≠ 1 := by
  cases p with
  | nil => exact hv
  | @cons t w v htw rest => exact middle_degree_ne_one H hut htw rest hp

/-- A leaf cannot have a leaf neighbour in a connected graph with a third vertex. -/
theorem leaf_neighbor_nonleaf {l q x : V} (hc : H.Connected) (hl : H.degree l = 1)
    (hlq : H.Adj l q) (hxq : x ≠ q) (hxl : x ≠ l) : H.degree q ≠ 1 := by
  obtain ⟨p, hp⟩ := (hc.preconnected l x).exists_isPath
  cases p with
  | nil => exact (hxl rfl).elim
  | @cons l t x hlt rest =>
    obtain ⟨a, ha, uniq⟩ := H.degree_eq_one_iff_existsUnique_adj.mp hl
    have htq : t = q := (uniq t hlt).trans (uniq q hlq).symm
    subst t
    cases rest with
    | nil => exact (hxq rfl).elim
    | @cons q w x hqw tail => exact middle_degree_ne_one H hlq hqw tail hp

end Independent180
