import Mathlib


theorem Conjectures.WrittenOnTheWall.EvenDistanceOscillation : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 
      let L := sSup {m : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
        (Finset.univ.filter (fun v : V => T.degree v = 1)).card = m}
      let E := fun v : V => (Finset.univ.filter (fun w : V => Even (G.dist v w))).card
      ∀ v w : V, 1 + E v ≤ L + E w) := by
  intro V instV eqV nt G adj hG
  classical
  intro L E v w
  have bound (r : V) :
      2 * E r + 1 ≤ Fintype.card V + L ∧
      2 * (Fintype.card V - E r) + 1 ≤ Fintype.card V + L := by
    let s := Finset.univ.filter (fun x : V => Even (G.dist r x))
    let H := G.between (s : Set V) (↑(sᶜ) : Set V)
    have conn : H.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨r, fun x => ?_⟩
      suffices ∀ (n : ℕ) (u : V), G.dist u r = n → H.Reachable r u from this _ x rfl
      intro n
      induction n with
      | zero =>
        intro u hu
        have he := (hG u r).dist_eq_zero_iff.mp hu
        subst u
        exact SimpleGraph.Reachable.rfl
      | succ n ih =>
        intro u hu
        obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u r
        rw [hu] at hp
        cases p with
        | nil => simp at hp
        | @cons _ y _ h p =>
          have h1 := SimpleGraph.dist_le p
          have h2 := hG.dist_triangle (u := u) (v := y) (w := r)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at h2
          rw [SimpleGraph.Walk.length_cons] at hp
          have hy : G.dist y r = n := by omega
          have huv : H.Adj u y := by
            refine ⟨h, ?_⟩
            have hr : G.dist r u = n + 1 := SimpleGraph.dist_comm.trans hu
            have ht : G.dist r y = n := SimpleGraph.dist_comm.trans hy
            simp only [Finset.mem_coe, Finset.mem_compl, s, Finset.mem_filter,
              Finset.mem_univ, true_and, hr, ht, Nat.even_add_one]
            tauto
          exact (ih y hy).trans huv.symm.reachable
    obtain ⟨T, hTH, ht⟩ := conn.exists_isTree_le
    have hTG : T ≤ G := hTH.trans SimpleGraph.between_le
    have hb : T.IsBipartiteWith s ↑(sᶜ) := by
      refine ⟨by rw [Finset.coe_compl]; exact disjoint_compl_right, ?_⟩
      intro a b hab
      exact (hTH hab).2
    let F := Finset.univ.filter (fun x : V => T.degree x = 1)
    have hL : F.card ≤ L := by
      apply le_csSup _ (show ∃ U : SimpleGraph V, U ≤ G ∧ U.IsTree ∧
          (Finset.univ.filter (fun x : V => U.degree x = 1)).card = F.card from
          ⟨T, hTG, ht, rfl⟩)
      refine ⟨Fintype.card V, ?_⟩
      rintro a ⟨U, _, _, rfl⟩
      exact Finset.card_le_univ _
    have side (a b : Finset V) (hab : T.IsBipartiteWith a b) :
        2 * a.card + 1 ≤ Fintype.card V + L := by
      have hc : 2 * a.card ≤ T.edgeFinset.card + F.card := by
        calc
          _ = ∑ _x ∈ a, (2 : ℕ) := by simp [mul_comm]
          _ ≤ ∑ x ∈ a, (T.degree x + if T.degree x = 1 then 1 else 0) := by
            apply Finset.sum_le_sum
            intro x _
            have := ht.connected.preconnected.degree_pos_of_nontrivial x
            split <;> omega
          _ = T.edgeFinset.card + (a.filter (fun x => T.degree x = 1)).card := by
            rw [Finset.sum_add_distrib, SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hab,
              ← Finset.sum_filter]
            simp
          _ ≤ _ := Nat.add_le_add_left (Finset.card_le_card (by
            intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)) _
      have he := ht.card_edgeFinset
      omega
    refine ⟨side s _ hb, ?_⟩
    have ha := side _ _ hb.symm
    rw [Finset.card_compl] at ha
    exact ha
  have h₁ := (bound v).1
  have h₂ := (bound w).2
  omega
