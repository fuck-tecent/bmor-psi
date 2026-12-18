import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Trees

namespace Independent180
open Finset SimpleGraph

noncomputable def internals (H : SimpleGraph (Fin 81)) [DecidableRel H.Adj] : Finset (Fin 81) := by
  classical
  exact univ.filter (fun v => H.degree v ≠ 1)

private def privateLeaf (q : Fin 81) : Fin 81 :=
  match q.val with
  | 1 => 0 | 3 => 68 | 18 => 69 | 19 => 70 | 20 => 71 | 29 => 72 | 30 => 73
  | 31 => 74 | 46 => 75 | 47 => 76 | 48 => 77 | 57 => 78 | 58 => 79 | 59 => 80
  | _ => 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem privateLeaf_row : ∀ q ∈ Q, row (privateLeaf q) = {q} := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem third_vertex : ∀ q l : Fin 81, ∃ x : Fin 81, x ≠ q ∧ x ≠ l := by decide

variable (H : SimpleGraph (Fin 81)) [DecidableRel H.Adj] (hHG : H ≤ witnessGraph) (hc : H.Connected)

include hHG hc in
lemma Q_internals : Q ⊆ internals H := by
  classical
  intro q hq
  let l := privateLeaf q
  have hrow : row l = {q} := privateLeaf_row q hq
  have hsub : H.neighborFinset l ⊆ {q} := by
    intro t ht
    have hg := hHG (H.mem_neighborFinset l t |>.mp ht)
    change t ∈ row l at hg
    simpa [hrow] using hg
  have hle : H.degree l ≤ 1 := by
    simpa using Finset.card_le_card hsub
  have hpos : 0 < H.degree l := hc.preconnected.degree_pos_of_nontrivial l
  have hl : H.degree l = 1 := by omega
  obtain ⟨t, ht, hu⟩ := H.degree_eq_one_iff_existsUnique_adj.mp hl
  have he : t = q := by
    have hg := hHG ht
    change t ∈ row l at hg
    simpa [hrow] using hg
  have hlq : H.Adj l q := he ▸ ht
  obtain ⟨x, hxq, hxl⟩ := third_vertex q l
  have hn := leaf_neighbor_nonleaf H hc hl hlq hxq hxl
  simpa [internals] using hn

include hHG hc in
lemma internals_connected : (witnessGraph.induce (internals H : Set (Fin 81))).Connected := by
  classical
  have hq := Q_internals H hHG hc
  have h1 : (1 : Fin 81) ∈ internals H := hq (by decide)
  let : Nonempty {v : Fin 81 // v ∈ (internals H : Set (Fin 81))} := ⟨⟨1, h1⟩⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨p, hp⟩ := (hc.preconnected u.val v.val).exists_isPath
  have hu : H.degree u.val ≠ 1 := by simpa [internals] using u.property
  have hv : H.degree v.val ≠ 1 := by simpa [internals] using v.property
  have hs := path_nonleaves H p hp hu hv
  let pg := p.map (SimpleGraph.Hom.ofLE hHG)
  have hpg : ∀ x ∈ pg.support, x ∈ (internals H : Set (Fin 81)) := by
    intro x hx
    have hx' : x ∈ p.support := by simpa [pg, SimpleGraph.Walk.support_map] using hx
    simpa [internals] using hs x hx'
  exact ⟨pg.induce (internals H : Set (Fin 81)) hpg⟩

include hHG hc in
lemma internals_total_domination : ∀ v : Fin 81,
    ∃ w ∈ internals H, witnessGraph.Adj v w := by
  classical
  have hq := Q_internals H hHG hc
  intro v
  obtain ⟨q, hqQ, hqv⟩ : ∃ q : Fin 81, q ∈ Q ∧ v ≠ q := by
    by_cases h : v = 1
    · exact ⟨3, by decide, by subst v; decide⟩
    · exact ⟨1, by decide, h⟩
  have hqn : H.degree q ≠ 1 := by simpa [internals] using hq hqQ
  obtain ⟨p, hp⟩ := (hc.preconnected v q).exists_isPath
  cases p with
  | nil => exact (hqv rfl).elim
  | @cons v t q hvt rest =>
    have ht := first_nonleaf H hvt rest hp hqn
    refine ⟨t, ?_, hHG hvt⟩
    simpa [internals] using ht

lemma internals_leaves_partition :
    (internals H).card + (univ.filter (fun v : Fin 81 => H.degree v = 1)).card = 81 := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := univ) (fun v : Fin 81 => H.degree v = 1)
  simpa [internals, Nat.add_comm] using h

end Independent180
