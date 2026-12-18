import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/- A rooted nine-vertex gadget and six leaves, found by direct enumeration.
The public Written on the Wall II register notes a prior unreviewed
counterexample by Yuval Dobzinski (Nov 28, 2026); our proof below is independent.
The six leaves are forced, and the eight constraints away from the root
in the gadget require another five vertices. -/
open SimpleGraph
namespace Wall395a
abbrev V := Fin 15
def nb (i : V) : Finset V :=
  if i = 0 then {1, 2, 9, 10, 11, 12, 13, 14} else
  if i = 1 then {0, 3} else
  if i = 2 then {0, 4} else
  if i = 3 then {1, 5, 6} else
  if i = 4 then {2, 7, 8} else
  if i = 5 then {3, 7, 8} else
  if i = 6 then {3, 7, 8} else
  if i = 7 then {4, 5, 6} else
  if i = 8 then {4, 5, 6} else
  {0}

def G : SimpleGraph V where
  Adj i j := j ∈ nb i
  symm := by
    have h : ∀ i j : V, j ∈ nb i → i ∈ nb j := by decide
    exact ⟨fun i j hij => h i j hij⟩
  loopless := by
    have h : ∀ i : V, i ∉ nb i := by decide
    exact ⟨h⟩

instance decG : DecidableRel G.Adj := fun i j =>
  inferInstanceAs (Decidable (j ∈ nb i))

theorem conn : G.Connected := by
  rw [G.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have a0 : G.Reachable 0 0 := .refl _
  have a1 : G.Reachable 0 1 := a0.trans (Adj.reachable (by decide : G.Adj 0 1))
  have a2 : G.Reachable 0 2 := a0.trans (Adj.reachable (by decide : G.Adj 0 2))
  have a3 : G.Reachable 0 3 := a1.trans (Adj.reachable (by decide : G.Adj 1 3))
  have a4 : G.Reachable 0 4 := a2.trans (Adj.reachable (by decide : G.Adj 2 4))
  have a5 : G.Reachable 0 5 := a3.trans (Adj.reachable (by decide : G.Adj 3 5))
  have a6 : G.Reachable 0 6 := a3.trans (Adj.reachable (by decide : G.Adj 3 6))
  have a7 : G.Reachable 0 7 := a4.trans (Adj.reachable (by decide : G.Adj 4 7))
  have a8 : G.Reachable 0 8 := a4.trans (Adj.reachable (by decide : G.Adj 4 8))
  have a9 : G.Reachable 0 9 := a0.trans (Adj.reachable (by decide : G.Adj 0 9))
  have a10 : G.Reachable 0 10 := a0.trans (Adj.reachable (by decide : G.Adj 0 10))
  have a11 : G.Reachable 0 11 := a0.trans (Adj.reachable (by decide : G.Adj 0 11))
  have a12 : G.Reachable 0 12 := a0.trans (Adj.reachable (by decide : G.Adj 0 12))
  have a13 : G.Reachable 0 13 := a0.trans (Adj.reachable (by decide : G.Adj 0 13))
  have a14 : G.Reachable 0 14 := a0.trans (Adj.reachable (by decide : G.Adj 0 14))
  intro v
  fin_cases v
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10
  · exact a11
  · exact a12
  · exact a13
  · exact a14

theorem deg (v : V) : G.degree v = (nb v).card := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem mind : G.minDegree = 1 := by
  apply le_antisymm
  · have h := G.minDegree_le_degree 9
    rw [deg] at h
    exact h.trans (by decide)
  · apply G.le_minDegree_of_forall_le_degree
    simp_rw [deg]
    decide

noncomputable def mat (S : Finset V) := sSup {k : ℕ | ∃ M : G.Subgraph,
  M.IsMatching ∧ M.verts ⊆ (S : Set V) ∧ M.edgeSet.ncard = k}

theorem match_card {α : Type} {H : SimpleGraph α} {M : H.Subgraph}
    [Fintype M.verts] (h : M.IsMatching) :
    M.verts.toFinset.card = 2 * (@SimpleGraph.edgeFinset _ M.coe (by classical exact inferInstance)).card := by
  classical
  rw [Subgraph.isMatching_iff_forall_degree] at h
  rw [← M.coe.sum_degrees_eq_twice_card_edges]
  simp [h, Finset.card_univ]

theorem match_bound (S : Finset V) (hs : S.card ≤ 9) : mat S ≤ 4 := by
  classical
  apply csSup_le'
  rintro k ⟨M, hm, sub, rfl⟩
  have hv : Fintype.card M.verts ≤ 9 := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard sub).trans (by simpa using hs)
  have he : M.edgeSet.ncard ≤ M.coe.edgeFinset.card := by
    rw [← M.image_coe_edgeSet_coe, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
    exact Set.ncard_image_le
  have hdd := match_card hm
  have hh : Fintype.card M.verts = 2 * M.coe.edgeFinset.card := by
    simpa only [Set.toFinset_card, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using hdd
  omega

theorem match_zero (S : Finset V)
    (hs : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) : mat S ≤ 0 := by
  apply csSup_le'
  rintro k ⟨M, hm, sub, rfl⟩
  have he : M.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i, j⟩ h
    have ha : M.Adj i j := h
    exact hs i (sub ha.fst_mem) j (sub ha.snd_mem) (M.adj_sub ha)
  simp [he]

noncomputable def dom := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
  ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}

set_option maxHeartbeats 800000 in
theorem arith : ∀ a b c d e f g h i : Bool,
    2 ≤ 2*b.toNat + (a.toNat+d.toNat) →
    2 ≤ 2*c.toNat + (a.toNat+e.toNat) →
    2 ≤ 2*d.toNat + (b.toNat+(f.toNat+g.toNat)) →
    2 ≤ 2*e.toNat + (c.toNat+(h.toNat+i.toNat)) →
    2 ≤ 2*f.toNat + (d.toNat+(h.toNat+i.toNat)) →
    2 ≤ 2*g.toNat + (d.toNat+(h.toNat+i.toNat)) →
    2 ≤ 2*h.toNat + (e.toNat+(f.toNat+g.toNat)) →
    2 ≤ 2*i.toNat + (e.toNat+(f.toNat+g.toNat)) →
    5 ≤ a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat+h.toNat+i.toNat := by
  decide

set_option maxHeartbeats 800000 in
theorem dom_bound : 11 ≤ dom := by
  apply le_csInf
  · exact ⟨_, Finset.univ, rfl, fun v hv => (hv (Finset.mem_univ v)).elim⟩
  rintro k ⟨D, rfl, hd⟩
  let b := fun v : V => decide (v ∈ D)
  let x := fun v : V => (b v).toNat
  have hx (v : V) : x v = 0 ∨ x v = 1 := by
    unfold x
    cases b v <;> simp
  have h (v : V) : 2 ≤ 2 * x v + ∑ j ∈ nb v, x j := by
    by_cases hv : v ∈ D
    · simp [x, b, hv]
    · have hf : D.filter (G.Adj v) = (nb v).filter (fun w => w ∈ D) := by
        ext w
        simp only [Finset.mem_filter]
        exact and_comm
      have h' := hd v hv
      rw [hf, Finset.card_filter] at h'
      apply le_trans _ (Nat.le_add_left _ _)
      simpa [x, b, Bool.toNat] using h'
  have c1 := h 1
  simp (config := {decide := true}) only [show nb 1 = {0, 3} by decide, Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, not_false_eq_true] at c1
  have c2 := h 2
  simp (config := {decide := true}) only [show nb 2 = {0, 4} by decide, Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, not_false_eq_true] at c2
  have c3 := h 3
  simp (config := {decide := true}) only [show nb 3 = {1, 5, 6} by decide, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at c3
  have c4 := h 4
  simp (config := {decide := true}) only [show nb 4 = {2, 7, 8} by decide, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at c4
  have c5 := h 5
  simp (config := {decide := true}) only [show nb 5 = {3, 7, 8} by decide, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at c5
  have c6 := h 6
  simp (config := {decide := true}) only [show nb 6 = {3, 7, 8} by decide, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at c6
  have c7 := h 7
  simp (config := {decide := true}) only [show nb 7 = {4, 5, 6} by decide, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at c7
  have c8 := h 8
  simp (config := {decide := true}) only [show nb 8 = {4, 5, 6} by decide, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at c8
  have c9 := h 9
  simp (config := {decide := true}) only [show nb 9 = {0} by decide, Finset.sum_singleton] at c9
  have c10 := h 10
  simp (config := {decide := true}) only [show nb 10 = {0} by decide, Finset.sum_singleton] at c10
  have c11 := h 11
  simp (config := {decide := true}) only [show nb 11 = {0} by decide, Finset.sum_singleton] at c11
  have c12 := h 12
  simp (config := {decide := true}) only [show nb 12 = {0} by decide, Finset.sum_singleton] at c12
  have c13 := h 13
  simp (config := {decide := true}) only [show nb 13 = {0} by decide, Finset.sum_singleton] at c13
  have c14 := h 14
  simp (config := {decide := true}) only [show nb 14 = {0} by decide, Finset.sum_singleton] at c14
  have hc : D.card = ∑ j : V, x j := by
    simp [x, b, Bool.toNat]
  rw [show (Finset.univ : Finset V) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} by decide] at hc
  simp (config := {decide := true}) only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hc
  have h5 := arith (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) c1 c2 c3 c4 c5 c6 c7 c8
  change 5 ≤ x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 at h5
  have hx0 : x 0 ≤ 1 := by unfold x; cases b 0 <;> decide
  clear h hx hd c1 c2 c3 c4 c5 c6 c7 c8
  omega

end Wall395a
open Wall395a

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Refute326506b302ee4f7d1fd19b58 : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V → 
      let γ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
      let μ := fun S : Finset V => sSup {k : ℕ | ∃ M : G.Subgraph,
        M.IsMatching ∧ M.verts ⊆ (S : Set V) ∧ M.edgeSet.ncard = k}
      let N := fun S : Finset V => Finset.univ.filter (fun v => ∃ u ∈ S, G.Adj v u)
      let A := Finset.univ.filter (fun v => G.degree v = G.minDegree)
      let B := Finset.univ.filter (fun v => G.degree v = 2)
      let m := Finset.univ.sup (fun v : V =>
        (Finset.univ.filter (fun w => G.degree w = G.degree v)).card)
      γ ≤ m + μ (Finset.univ \ A) + μ (N B)) := by

  intro h
  have h' := h V G conn (by decide)
  let S := Finset.univ \ (Finset.univ.filter fun v : V => G.degree v = G.minDegree)
  let T := Finset.univ.filter (fun v : V => ∃ u ∈ (Finset.univ.filter (fun w : V => G.degree w = 2)), G.Adj v u)
  let m := Finset.univ.sup (fun v : V => (Finset.univ.filter (fun w => G.degree w = G.degree v)).card)
  change dom ≤ m + mat S + mat T at h'
  have hs : S.card ≤ 9 := by
    unfold S
    simp_rw [mind, deg]
    decide
  have ht : ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j := by
    have e : T = {0,3,4} := by
      unfold T
      simp_rw [deg]
      decide
    rw [e]
    decide
  have hm : m ≤ 6 := by
    unfold m
    simp_rw [deg]
    decide
  have h1 := match_bound S hs
  have h2 := match_zero T ht
  exact (Nat.not_succ_le_self 10) (dom_bound.trans (h'.trans (Nat.add_le_add (Nat.add_le_add hm h1) h2)))
