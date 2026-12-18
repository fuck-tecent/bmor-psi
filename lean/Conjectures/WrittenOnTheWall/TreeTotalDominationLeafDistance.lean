import Mathlib
open SimpleGraph

namespace WallTree

variable {V : Type} {G : SimpleGraph V}

private theorem centers [Fintype V] (ht : G.IsTree) : G.center.ncard ≤ 2 := by
  classical
  have hc : G.IsClique G.center := by
    intro x hx y hy hxy
    by_contra hn
    obtain ⟨p, hp⟩ := ht.connected.exists_isPath x y
    let z := p.snd
    have hxz : G.Adj x z := p.adj_snd (Walk.not_nil_of_ne hxy)
    have hzy : z ≠ y := fun e => hn (e ▸ hxz)
    obtain ⟨w, hw⟩ := exists_edist_eq_eccent_of_finite (G := G) z
    have avoid (u : V) (hu : u ∈ G.center) (hz : z ≠ u) :
        ∃ a : G.Walk w u, z ∉ a.support := by
      obtain ⟨a, ha⟩ := ht.connected.exists_walk_length_eq_edist w u
      refine ⟨a, fun hm => ?_⟩
      have hlt := (a.takeUntil z hm).edist_le.trans_lt
        (ENat.natCast_lt_natCast.mpr (Walk.length_takeUntil_lt_length hm hz))
      rw [ha, edist_comm (u := w) (v := z), edist_comm (u := w) (v := u), hw] at hlt
      exact hlt.not_ge (edist_le_eccent.trans
        ((show G.eccent u = G.radius from hu).le.trans radius_le_eccent))
    obtain ⟨a, ha⟩ := avoid x hx hxz.ne.symm
    obtain ⟨b, hb⟩ := avoid y hy hzy
    let q := a.reverse.append b
    have he : p = q.bypass := (ht.existsUnique_path x y).unique hp q.bypass_isPath
    have hm : z ∈ p.support := p.getVert_mem_support 1
    rw [he] at hm
    have hh := q.support_bypass_subset_support hm
    simp [q, Walk.mem_support_append_iff, ha, hb] at hh
  rw [Set.ncard_eq_toFinset_card']
  by_contra! h
  exact ht.isAcyclic.cliqueFree (n := G.center.toFinset.card) (by omega) G.center.toFinset
    ⟨by simpa using hc, rfl⟩

private theorem dropTwo [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ht : G.IsTree) (s t : Finset V) (hne : t.Nonempty) (hst : t ⊆ s)
    (core : ∀ x ∈ t, 2 ≤ G.degree x ∧ G.neighborSet x ⊆ (s : Set V)) :
    t.card + 2 ≤ s.card := by
  classical
  let H := G.induce (s : Set V)
  have hdeg (x : (s : Set V)) (hx : x.val ∈ t) : 2 ≤ H.degree x := by
    have h := core x.val hx
    have he := degree_induce_of_neighborSet_subset (v := x) h.2
    apply h.1.trans_eq
    refine he.symm.trans ?_
    congr 1
    all_goals exact Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := hne
  let y : (s : Set V) := ⟨x, hst hx⟩
  have : Nontrivial (s : Set V) :=
    Fintype.one_lt_card_iff_nontrivial.mp (lt_trans (by decide : 1 < 2)
      ((hdeg y hx).trans_lt (H.degree_lt_card_verts y)))
  have htop : (⊤ : SimpleGraph (s : Set V)).Connected := connected_top
  obtain ⟨F, hle, _, hf⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top
    (ht.isAcyclic.induce (s : Set V))
  obtain ⟨u, v, huv, hu, hv⟩ := hf.exists_ne_and_degree_eq_one
  have leaf (a : (s : Set V)) (ha : F.degree a = 1) : a.val ∈ s \ t := by
    refine Finset.mem_sdiff.mpr ⟨a.property, fun ht' => ?_⟩
    have hl := (hdeg a ht').trans (degree_le_of_le (v := a) hle)
    omega
  have hd : 1 < (s \ t).card :=
    Finset.one_lt_card.mpr ⟨u.val, leaf u hu, v.val, leaf v hv, fun e => huv (Subtype.ext e)⟩
  have he := Finset.card_sdiff_add_card_eq_card hst
  omega

private theorem doubleCount [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
    (ht : G.IsTree) (S D : Finset V) (hs : ∀ v ∈ S, 2 ≤ G.degree v)
    (hd : ∀ v : V, ∃ w ∈ D, G.Adj v w) : S.card + 2 ≤ 2 * D.card := by
  have cover : Finset.univ ⊆ D.biUnion (fun w => G.neighborFinset w) := by
    intro v _
    obtain ⟨w, hw, h⟩ := hd v
    exact Finset.mem_biUnion.mpr ⟨w, hw, (G.mem_neighborFinset w v).mpr h.symm⟩
  have hn := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  simp only [Finset.card_univ, card_neighborFinset_eq_degree] at hn
  have hp (x : V) : 1 + (if x ∈ S then 1 else 0) + (if x ∈ D then G.degree x else 0) ≤
      G.degree x + (if x ∈ D then 2 else 0) := by
    have := ht.connected.preconnected.degree_pos_of_nontrivial x
    by_cases hx : x ∈ S
    · have := hs x hx
      simp only [hx, ↓reduceIte]
      split <;> omega
    · simp only [hx, ↓reduceIte]
      split <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    sum_degrees_eq_twice_card_edges] at hsum
  have := ht.card_edgeFinset
  omega

private theorem layers (S : Finset V) (r : V → ℕ) (t : ℕ) (ht : S.card + 2 ≤ 2*t)
    (hl : ∀ j, (S.filter (fun v => j < r v)).Nonempty →
      (S.filter (fun v => j < r v)).card + 2*j ≤ S.card) :
    2 * (∑ x ∈ S, r x) ≤ t * S.card := by
  let a (j : ℕ) := (S.filter (fun v => j < r v)).card
  have ha (j : ℕ) : a j = 0 ∨ a j + 2*j ≤ S.card := by
    by_cases h : a j = 0
    · exact Or.inl h
    exact Or.inr (hl j (Finset.card_pos.mp (Nat.pos_of_ne_zero h)))
  have hr (x : V) (hx : x ∈ S) : r x ≤ t := by
    by_contra! he
    have := hl t ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩
    omega
  have he : ∑ j ∈ Finset.range t, a j = ∑ x ∈ S, r x := by
    calc
      _ = ∑ j ∈ Finset.range t, ∑ x ∈ S, if j < r x then 1 else 0 := by
        simp only [a, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : (Finset.range t).filter (fun j => j < r x) = Finset.range (r x) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          have := hr x hx
          omega
        rw [← Finset.sum_filter, hx', Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hp (j : ℕ) (hj : j ∈ Finset.range t) : a j + a (t-1-j) ≤ S.card := by
    rw [Finset.mem_range] at hj
    rcases ha j with h | h <;> rcases ha (t-1-j) with h' | h' <;> omega
  have hz := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect, he, Finset.sum_const,
    Finset.card_range, smul_eq_mul] at hz
  omega

end WallTree


theorem Conjectures.WrittenOnTheWall.TreeTotalDominationLeafDistance : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card V → 
      let τ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, ∃ w ∈ D, G.Adj v w}
      let r := fun v : V => sInf {k : ℕ | ∃ u : V, G.degree u = 1 ∧ G.dist v u = k}
      let S := Finset.univ.filter (fun v => 0 < r v)
      G.center.ncard * (∑ v ∈ S, r v) ≤ τ * S.card) := by
  intro V instV eqV G adj ht hsize
  classical
  intro τ r S
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos (v : V) := ht.connected.preconnected.degree_pos_of_nontrivial v
  have deg (x : V) (hx : x ∈ S) : 2 ≤ G.degree x := by
    have h0 : 0 < r x := (Finset.mem_filter.mp hx).2
    have := hpos x
    by_contra! h
    have h1 : G.degree x = 1 := by omega
    have hl : r x ≤ 0 := Nat.sInf_le ⟨x, h1, dist_self⟩
    omega
  have hτ : S.card + 2 ≤ 2*τ := by
    have hex : ∃ k : ℕ, ∃ D : Finset V, D.card = k ∧ ∀ v : V, ∃ w ∈ D, G.Adj v w := by
      refine ⟨_, Finset.univ, rfl, fun v => ?_⟩
      obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (hpos v)
      exact ⟨w, Finset.mem_univ w, hw⟩
    obtain ⟨D, hcard, hD⟩ : ∃ D : Finset V, D.card = τ ∧ ∀ v : V, ∃ w ∈ D, G.Adj v w :=
      Nat.sInf_mem (show {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, ∃ w ∈ D, G.Adj v w}.Nonempty from hex)
    rw [← hcard]
    exact WallTree.doubleCount ht S D deg hD
  have lip (x y : V) (hxy : G.Adj x y) : r x ≤ 1 + r y := by
    obtain ⟨w, hw⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hu, hd⟩ : ∃ u : V, G.degree u = 1 ∧ G.dist y u = r y :=
      Nat.sInf_mem (show {k : ℕ | ∃ u : V, G.degree u = 1 ∧ G.dist y u = k}.Nonempty
        from ⟨_, w, hw, rfl⟩)
    have hh : r x ≤ G.dist x u := Nat.sInf_le ⟨u, hu, rfl⟩
    have he := ht.connected.dist_triangle (u := x) (v := y) (w := u)
    rw [dist_eq_one_iff_adj.mpr hxy, hd] at he
    exact hh.trans he
  apply le_trans (Nat.mul_le_mul_right _ (WallTree.centers ht))
  apply WallTree.layers S r τ hτ
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.mul_zero, Nat.add_zero]
    exact Finset.card_filter_le _ _
  | succ j ih =>
    intro hn
    let s := S.filter (fun v => j < r v)
    let t := S.filter (fun v => j + 1 < r v)
    have sub : t ⊆ s := by
      intro x hx
      obtain ⟨hs, ht'⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs, Nat.lt_trans (Nat.lt_succ_self _) ht'⟩
    have drop : t.card + 2 ≤ s.card := by
      refine WallTree.dropTwo ht s t hn sub ?_
      intro x hx
      obtain ⟨hs, hx'⟩ := Finset.mem_filter.mp hx
      refine ⟨deg x hs, ?_⟩
      intro y hy
      have h := lip x y hy
      change j + 1 < r x at hx'
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
        by omega⟩
    have hprev : s.card + 2*j ≤ S.card := ih (hn.mono sub)
    change t.card + 2*(j+1) ≤ S.card
    omega
