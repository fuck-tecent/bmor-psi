import Conjectures.ArxivProblems.DeanGeneral.ThreeWalks

namespace DeanThreeProof
open SimpleGraph

/- Adapted from Open Math Agents #9511, MrSeizy and contributors, Apache 2.0. -/
/- ### Section 2: Chiba-Ota-Yamashita two-terminal modulo-3 paths (`k = 2`) -/

lemma card_cube_add_edges_le_pred {W W' : Type*} [Fintype W] [Fintype W'] [DecidableEq W']
    (G' : SimpleGraph W') [DecidableRel G'.Adj]
    (hlt : Fintype.card W' < Fintype.card W) :
    Fintype.card W' ^ 3 + G'.edgeFinset.card ≤ Fintype.card W ^ 3 - 1 := by
  have hsum := G'.sum_degrees_eq_twice_card_edges
  have hle_sum : ∑ v : W', G'.degree v ≤ ∑ _v : W', Fintype.card W' :=
    Finset.sum_le_sum (fun v _ ↦ le_of_lt (G'.degree_lt_card_verts v))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle_sum
  have hpow : (Fintype.card W' + 1) ^ 3 ≤ Fintype.card W ^ 3 :=
    Nat.pow_le_pow_left hlt 3
  have hstrict : Fintype.card W' ^ 3 + G'.edgeFinset.card < Fintype.card W ^ 3 := by
    nlinarith
  omega

theorem two_paths_mod3_z :
    ∀ (M : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (x y z : W),
      Fintype.card W ^ 3 + G.edgeFinset.card ≤ M →
      4 ≤ Fintype.card W →
      x ≠ y →
      IsTwoConn (addEdge G x y) →
      (∀ v : W, v ≠ x → v ≠ y → v ≠ z → 3 ≤ G.degree v) →
      ∃ (p1 p2 : G.Walk x y), p1.IsPath ∧ p2.IsPath ∧ p1.length % 3 ≠ p2.length % 3 := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro W _ _ G _ x y z hM hcard hxy h2conn hdeg
    have hM_pos : Fintype.card W ^ 3 - 1 < M := by
      have : 1 ≤ Fintype.card W ^ 3 := Nat.one_le_pow 3 _ (by omega)
      omega
    -- Step 1: Reduce to `IsTwoConn G` (cut-vertex reduction).
    by_cases h2G : IsTwoConn G
    · -- Step 2: Reduce to `¬ G.Adj x y` (edge deletion).
      by_cases hadj_xy : G.Adj x y
      · set G' := delEdge G x y
        have hlt_e := edgeFinset_delEdge_lt G hadj_xy
        have hM_lt : M - 1 < M := by omega
        have hle_G' : Fintype.card W ^ 3 + G'.edgeFinset.card ≤ M - 1 := by
          dsimp only [G']
          omega
        have h2' : IsTwoConn (addEdge G' x y) := by
          rwa [addEdge_delEdge_eq G hxy]
        have hdeg' : ∀ v : W, v ≠ x → v ≠ y → v ≠ z → 3 ≤ G'.degree v := by
          intro v hvx hvy hvz
          rw [degree_delEdge_eq G hvx hvy]
          exact hdeg v hvx hvy hvz
        obtain ⟨p1, p2, hp1, hp2, hmod⟩ :=
          ih (M - 1) hM_lt G' x y z hle_G' hcard hxy h2' hdeg'
        exact ⟨p1.mapLe (delEdge_le G x y), p2.mapLe (delEdge_le G x y),
          hp1.mapLe _, hp2.mapLe _, by simpa using hmod⟩
      · -- Step 3: Symmetrize so `G.degree x ≤ G.degree y` without loss of generality.
        suffices hsym : ∀ (x' y' : W), x' ≠ y' → ¬ G.Adj x' y' →
            G.degree x' ≤ G.degree y' →
            (∀ v : W, v ≠ x' → v ≠ y' → v ≠ z → 3 ≤ G.degree v) →
            ∃ (p1 p2 : G.Walk x' y'), p1.IsPath ∧ p2.IsPath ∧ p1.length % 3 ≠ p2.length % 3 by
          by_cases hle_deg : G.degree x ≤ G.degree y
          · exact hsym x y hxy hadj_xy hle_deg hdeg
          · obtain ⟨p1, p2, hp1, hp2, hmod⟩ := hsym y x hxy.symm (fun h ↦ hadj_xy h.symm)
              (by omega) (fun v hvy hvx hvz ↦ hdeg v hvx hvy hvz)
            exact ⟨p1.reverse, p2.reverse, hp1.reverse, hp2.reverse, by simpa using hmod⟩
        clear hadj_xy hxy hdeg h2conn
        intro x y hxy hadj_xy hdeg_le hdeg
        -- Step 4: Rule out triangles containing `x` in `G - y`.
        by_cases htri : ∃ u v : W, u ≠ y ∧ v ≠ y ∧ G.Adj x u ∧ G.Adj x v ∧ G.Adj u v
        · rcases htri with ⟨u, v, huy, hvy, hxu, hxv, huv⟩
          have hux : u ≠ x := (G.ne_of_adj hxu).symm
          have hvx : v ≠ x := (G.ne_of_adj hxv).symm
          obtain ⟨p_raw, hp_raw⟩ := (reachable_induce_iff (U := {t : W | t ≠ x}) hux hxy.symm).mp
            ((h2G.2 x) ⟨u, hux⟩ ⟨y, hxy.symm⟩)
          set p0 := p_raw.toPath
          have hp0_sub : ∀ t ∈ p0.1.support, t ≠ x :=
            fun t ht ↦ hp_raw t (Walk.support_toPath_subset_support p_raw ht)
          obtain ⟨s, hsS, q, hq_path, hq_sub, hq_tail⟩ :=
            last_mem_suffix ({u, v} : Finset W) (by simp) p0.1 p0.2
          have hq_no_x : x ∉ q.support := fun hx ↦ hp0_sub x (hq_sub x hx) rfl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
          rcases hsS with rfl | rfl
          · have hv_not_q : v ∉ q.support := by
              intro hvq
              rw [support_eq_cons_tail q, List.mem_cons] at hvq
              rcases hvq with rfl | hv_tl
              · exact G.ne_of_adj huv rfl
              · exact hq_tail v hv_tl (by simp)
            set w1 : G.Walk x y := .cons hxu q
            set w2 : G.Walk x y := .cons hxv (.cons huv.symm q)
            have hw1 : w1.IsPath := Walk.IsPath.cons hq_path hq_no_x
            have hw2 : w2.IsPath := by
              apply Walk.IsPath.cons (Walk.IsPath.cons hq_path hv_not_q)
              simp only [Walk.support_cons, List.mem_cons, not_or]
              exact ⟨hvx.symm, hq_no_x⟩
            exact ⟨w1, w2, hw1, hw2, by simp [w1, w2]; omega⟩
          · have hu_not_q : u ∉ q.support := by
              intro huq
              rw [support_eq_cons_tail q, List.mem_cons] at huq
              rcases huq with rfl | hu_tl
              · exact G.ne_of_adj huv rfl
              · exact hq_tail u hu_tl (by simp)
            set w1 : G.Walk x y := .cons hxv q
            set w2 : G.Walk x y := .cons hxu (.cons huv q)
            have hw1 : w1.IsPath := Walk.IsPath.cons hq_path hq_no_x
            have hw2 : w2.IsPath := by
              apply Walk.IsPath.cons (Walk.IsPath.cons hq_path hu_not_q)
              simp only [Walk.support_cons, List.mem_cons, not_or]
              exact ⟨hux.symm, hq_no_x⟩
            exact ⟨w1, w2, hw1, hw2, by simp [w1, w2]; omega⟩
        · -- `N_G(x)` is an independent set (since `y ∉ N_G(x)` and no triangle on `x` in `G - y`).
          set Nx := G.neighborFinset x
          have hNx_card : 2 ≤ Nx.card := by
            rw [card_neighborFinset_eq_degree]
            exact h2G.two_le_degree (by omega) x
          have hy_not_Nx : y ∉ Nx := by simp [Nx, hadj_xy]
          have hx_not_Nx : x ∉ Nx := by simp [Nx]
          have hNx_indep : ∀ u1 ∈ Nx, ∀ u2 ∈ Nx, ¬ G.Adj u1 u2 := by
            intro u1 hu1 u2 hu2 hadj12
            apply htri
            exact ⟨u1, u2, fun h ↦ hy_not_Nx (h ▸ hu1), fun h ↦ hy_not_Nx (h ▸ hu2),
              (G.mem_neighborFinset _ _).mp hu1, (G.mem_neighborFinset _ _).mp hu2, hadj12⟩
          -- Step 5: Check whether `x` lies in a `4`-cycle `x - x1 - a - x2 - x` in `G - y`.
          by_cases hc4 : ∃ x1 x2 a : W, x1 ≠ x2 ∧ a ≠ x ∧ a ≠ y ∧
              x1 ∈ Nx ∧ x2 ∈ Nx ∧ G.Adj x1 a ∧ G.Adj x2 a
          · -- Step 6: `4`-cycle `x - x1 - a - x2 - x` in `G - y`!
            rcases hc4 with ⟨x1, x2, a, hx12, hax, hay, hx1Nx, hx2Nx, hx1a, hx2a⟩
            have hxx1 : G.Adj x x1 := (G.mem_neighborFinset _ _).mp hx1Nx
            have hxx2 : G.Adj x x2 := (G.mem_neighborFinset _ _).mp hx2Nx
            have ha_not_Nx : a ∉ Nx := fun haNx ↦ hNx_indep x1 hx1Nx a haNx hx1a
            have hx1_ne_y : x1 ≠ y := fun h ↦ hy_not_Nx (h ▸ hx1Nx)
            have hx2_ne_y : x2 ≠ y := fun h ↦ hy_not_Nx (h ▸ hx2Nx)
            have hx1_ne_x : x1 ≠ x := fun h ↦ hx_not_Nx (h ▸ hx1Nx)
            have hx2_ne_x : x2 ≠ x := fun h ↦ hx_not_Nx (h ▸ hx2Nx)
            have hx1_ne_a : x1 ≠ a := G.ne_of_adj hx1a
            have hx2_ne_a : x2 ≠ a := G.ne_of_adj hx2a
            set U := Finset.univ.filter (fun v ↦ v ≠ x ∧ v ≠ a)
            have hx1U : x1 ∈ U := by simp [U, hx1_ne_x, hx1_ne_a]
            have hx2U : x2 ∈ U := by simp [U, hx2_ne_x, hx2_ne_a]
            have hyU : y ∈ U := by simp [U, hxy.symm, hay.symm]
            by_cases hreach_y : ∃ s0 ∈ ({x1, x2} : Finset W),
                ∃ p : G.Walk s0 y, ∀ w ∈ p.support, w ∈ U
            · -- Case 6a: `{x1, x2}` reaches `y` in `G - {x, a}`!
              rcases hreach_y with ⟨s0, hs0, p_raw, hp_raw⟩
              set p0 := p_raw.toPath
              have hp0U : ∀ w ∈ p0.1.support, w ∈ U :=
                fun w hw ↦ hp_raw w (Walk.support_toPath_subset_support p_raw hw)
              obtain ⟨s, hsS, q, hq_path, hq_sub, hq_tail⟩ :=
                last_mem_suffix ({x1, x2} : Finset W) hs0 p0.1 p0.2
              have hqU : ∀ w ∈ q.support, w ≠ x ∧ w ≠ a := by
                intro w hw
                have hm := hp0U w (hq_sub w hw)
                simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hm
                exact hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
              rcases hsS with rfl | rfl
              · have hx2_not_q : x2 ∉ q.support := by
                  intro hm
                  rw [support_eq_cons_tail q, List.mem_cons] at hm
                  rcases hm with h_eq | htl
                  · exact hx12 h_eq.symm
                  · exact hq_tail x2 htl (by simp)
                set w1 : G.Walk x y := .cons hxx1 q
                set w2 : G.Walk x y := .cons hxx2 (.cons hx2a (.cons hx1a.symm q))
                have hw1 : w1.IsPath := Walk.IsPath.cons hq_path (fun hm ↦ (hqU x hm).1 rfl)
                have hw2 : w2.IsPath := by
                  have h1 : (Walk.cons hx1a.symm q).IsPath :=
                    Walk.IsPath.cons hq_path (fun hm ↦ (hqU a hm).2 rfl)
                  have h2 : (Walk.cons hx2a (.cons hx1a.symm q)).IsPath := by
                    apply Walk.IsPath.cons h1
                    simp only [Walk.support_cons, List.mem_cons, not_or]
                    exact ⟨hx2_ne_a, hx2_not_q⟩
                  apply Walk.IsPath.cons h2
                  simp only [Walk.support_cons, List.mem_cons, not_or]
                  exact ⟨hx2_ne_x.symm, hax.symm, fun hm ↦ (hqU x hm).1 rfl⟩
                exact ⟨w1, w2, hw1, hw2, by simp [w1, w2]; omega⟩
              · have hx1_not_q : x1 ∉ q.support := by
                  intro hm
                  rw [support_eq_cons_tail q, List.mem_cons] at hm
                  rcases hm with h_eq | htl
                  · exact hx12 h_eq
                  · exact hq_tail x1 htl (by simp)
                set w1 : G.Walk x y := .cons hxx2 q
                set w2 : G.Walk x y := .cons hxx1 (.cons hx1a (.cons hx2a.symm q))
                have hw1 : w1.IsPath := Walk.IsPath.cons hq_path (fun hm ↦ (hqU x hm).1 rfl)
                have hw2 : w2.IsPath := by
                  have h1 : (Walk.cons hx2a.symm q).IsPath :=
                    Walk.IsPath.cons hq_path (fun hm ↦ (hqU a hm).2 rfl)
                  have h2 : (Walk.cons hx1a (.cons hx2a.symm q)).IsPath := by
                    apply Walk.IsPath.cons h1
                    simp only [Walk.support_cons, List.mem_cons, not_or]
                    exact ⟨hx1_ne_a, hx1_not_q⟩
                  apply Walk.IsPath.cons h2
                  simp only [Walk.support_cons, List.mem_cons, not_or]
                  exact ⟨hx1_ne_x.symm, hax.symm, fun hm ↦ (hqU x hm).1 rfl⟩
                exact ⟨w1, w2, hw1, hw2, by simp [w1, w2]; omega⟩
            · -- Case 6b: `{x, a}` separates `{x1, x2}` from `y`!
              have hpick : ∃ xi ∈ ({x1, x2} : Finset W), xi ≠ z := by
                by_cases h1 : x1 ≠ z
                · exact ⟨x1, by simp, h1⟩
                · push Not at h1
                  exact ⟨x2, by simp, fun h2 ↦ hx12 (h1.trans h2.symm)⟩
              rcases hpick with ⟨xi, hxi_pair, hxi_ne_z⟩
              have hxiU : xi ∈ U := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxi_pair
                rcases hxi_pair with rfl | rfl <;> assumption
              have hxxi : G.Adj x xi ∧ G.Adj xi a := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxi_pair
                rcases hxi_pair with rfl | rfl
                · exact ⟨hxx1, hx1a⟩
                · exact ⟨hxx2, hx2a⟩
              set D := compIn G U xi
              have hxiD : xi ∈ D := self_mem_compIn hxiU
              have hy_not_D : y ∉ D := by
                intro hyD
                rcases mem_compIn_iff.mp hyD with ⟨_, p, hp⟩
                exact hreach_y ⟨xi, hxi_pair, p, hp⟩
              have hx_not_D : x ∉ D := fun hm ↦ by
                have h := compIn_subset hm; simp [U] at h
              have ha_not_D : a ∉ D := fun hm ↦ by
                have h := compIn_subset hm; simp [U] at h
              set SD := D ∪ ({x, a} : Finset W)
              have hxi_deg : 3 ≤ (G.induce (SD : Set W)).degree
                  ⟨xi, Finset.mem_coe.mpr (Finset.mem_union_left _ hxiD)⟩ := by
                rw [degree_induce_compIn_union hxiD]
                · exact hdeg xi (by rintro rfl; exact hx_not_D hxiD)
                    (by rintro rfl; exact hy_not_D hxiD) hxi_ne_z
                · intro w hw
                  simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
                    true_and, not_and_or, not_not] at hw
                  simp [ hw]
              have hSD_card : 4 ≤ SD.card := by
                have hlt := (G.induce (SD : Set W)).degree_lt_card_verts
                  ⟨xi, Finset.mem_coe.mpr (Finset.mem_union_left _ hxiD)⟩
                have hc_eq : Fintype.card (SD : Set W) = SD.card := by
                  exact Fintype.card_coe SD
                omega
              have hSD_lt : SD.card < Fintype.card W := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
                refine ⟨y, Finset.mem_univ y, ?_⟩
                simp [SD, hy_not_D, hxy.symm, hay.symm]
              set GD := G.induce (SD : Set W)
              set xD : {v : W // v ∈ (SD : Set W)} := ⟨x, by simp [SD]⟩
              set aD : {v : W // v ∈ (SD : Set W)} := ⟨a, by simp [SD]⟩
              set zD : {v : W // v ∈ (SD : Set W)} :=
                if hzSD : z ∈ (SD : Set W) then ⟨z, hzSD⟩ else xD
              have hxa_ne : xD ≠ aD := fun heq ↦ hax (Subtype.mk.inj heq).symm
              have h2GD : IsTwoConn (addEdge GD xD aD) := by
                set KD := addEdge GD xD aD
                have hadj_xa : KD.Adj xD aD := addEdge_adj_self GD hxa_ne
                have hD_conn := connected_induce_compIn (G := G) hxiU
                have hcut_xD : (KD.induce {t | t ≠ xD}).Connected := by
                  apply connected_induce_of_base aD hxa_ne.symm
                  intro t ht
                  by_cases hta : t = aD
                  · subst hta; exact Reachable.refl _
                  · have htD : t.1 ∈ D := by
                      have hm : t.1 ∈ SD := t.2
                      simp only [SD, Finset.mem_union, Finset.mem_insert,
                        Finset.mem_singleton] at hm
                      rcases hm with hm | h_eq | h_eq
                      · exact hm
                      · exact (ht (Subtype.ext h_eq)).elim
                      · exact (hta (Subtype.ext h_eq)).elim
                    obtain ⟨p⟩ := hD_conn ⟨xi, hxiD⟩ ⟨t.1, htD⟩
                    let mapD : ∀ {u v : {w : W // w ∈ (D : Set W)}}
                        (wlk : (G.induce (D : Set W)).Walk u v),
                        (KD.induce {z | z ≠ xD}).Walk
                          ⟨⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_left _ u.2)⟩,
                            fun heq ↦ hx_not_D (Subtype.mk.inj heq ▸ u.2)⟩
                          ⟨⟨v.1, Finset.mem_coe.mpr (Finset.mem_union_left _ v.2)⟩,
                            fun heq ↦ hx_not_D (Subtype.mk.inj heq ▸ v.2)⟩ := by
                      intro u v wlk
                      induction wlk with
                      | nil => exact .nil
                      | @cons u1 u2 _ hadj tl ihtl =>
                        have hadj' : (KD.induce {z | z ≠ xD}).Adj
                            ⟨⟨u1.1, Finset.mem_coe.mpr (Finset.mem_union_left _ u1.2)⟩,
                              fun heq ↦ hx_not_D (Subtype.mk.inj heq ▸ u1.2)⟩
                            ⟨⟨u2.1, Finset.mem_coe.mpr (Finset.mem_union_left _ u2.2)⟩,
                              fun heq ↦ hx_not_D (Subtype.mk.inj heq ▸ u2.2)⟩ :=
                          Or.inl (induce_adj_val hadj)
                        exact .cons hadj' ihtl
                    have hxi_sub : (⟨xi, Finset.mem_coe.mpr (Finset.mem_union_left _ hxiD)⟩ :
                        {v : W // v ∈ (SD : Set W)}) ≠ xD :=
                      fun heq ↦ hx_not_D (Subtype.mk.inj heq ▸ hxiD)
                    have hadj_a_xi : (KD.induce {z | z ≠ xD}).Adj ⟨aD, hxa_ne.symm⟩ ⟨_, hxi_sub⟩ :=
                      Or.inl hxxi.2.symm
                    exact hadj_a_xi.reachable.trans ⟨mapD p⟩
                have hcut_aD : (KD.induce {t | t ≠ aD}).Connected := by
                  apply connected_induce_of_base xD hxa_ne
                  intro t ht
                  by_cases htx : t = xD
                  · subst htx; exact Reachable.refl _
                  · have htD : t.1 ∈ D := by
                      have hm : t.1 ∈ SD := t.2
                      simp only [SD, Finset.mem_union, Finset.mem_insert,
                        Finset.mem_singleton] at hm
                      rcases hm with hm | h_eq | h_eq
                      · exact hm
                      · exact (htx (Subtype.ext h_eq)).elim
                      · exact (ht (Subtype.ext h_eq)).elim
                    obtain ⟨p⟩ := hD_conn ⟨xi, hxiD⟩ ⟨t.1, htD⟩
                    let mapD : ∀ {u v : {w : W // w ∈ (D : Set W)}}
                        (wlk : (G.induce (D : Set W)).Walk u v),
                        (KD.induce {z | z ≠ aD}).Walk
                          ⟨⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_left _ u.2)⟩,
                            fun heq ↦ ha_not_D (Subtype.mk.inj heq ▸ u.2)⟩
                          ⟨⟨v.1, Finset.mem_coe.mpr (Finset.mem_union_left _ v.2)⟩,
                            fun heq ↦ ha_not_D (Subtype.mk.inj heq ▸ v.2)⟩ := by
                      intro u v wlk
                      induction wlk with
                      | nil => exact .nil
                      | @cons u1 u2 _ hadj tl ihtl =>
                        have hadj' : (KD.induce {z | z ≠ aD}).Adj
                            ⟨⟨u1.1, Finset.mem_coe.mpr (Finset.mem_union_left _ u1.2)⟩,
                              fun heq ↦ ha_not_D (Subtype.mk.inj heq ▸ u1.2)⟩
                            ⟨⟨u2.1, Finset.mem_coe.mpr (Finset.mem_union_left _ u2.2)⟩,
                              fun heq ↦ ha_not_D (Subtype.mk.inj heq ▸ u2.2)⟩ :=
                          Or.inl (induce_adj_val hadj)
                        exact .cons hadj' ihtl
                    have hxi_sub : (⟨xi, Finset.mem_coe.mpr (Finset.mem_union_left _ hxiD)⟩ :
                        {v : W // v ∈ (SD : Set W)}) ≠ aD :=
                      fun heq ↦ ha_not_D (Subtype.mk.inj heq ▸ hxiD)
                    have hadj_x_xi : (KD.induce {z | z ≠ aD}).Adj ⟨xD, hxa_ne⟩ ⟨_, hxi_sub⟩ :=
                      Or.inl hxxi.1
                    exact hadj_x_xi.reachable.trans ⟨mapD p⟩
                refine ⟨?_, fun c ↦ ?_⟩
                · have hr0 : ∀ t, KD.Reachable xD t := by
                    intro t
                    by_cases hta : t = aD
                    · subst hta; exact hadj_xa.reachable
                    · obtain ⟨p⟩ := hcut_aD ⟨xD, hxa_ne⟩ ⟨t, hta⟩
                      exact ⟨liftWalk p⟩
                  exact @Connected.mk _ KD (fun t1 t2 ↦ (hr0 t1).symm.trans (hr0 t2)) ⟨xD⟩
                · by_cases hcx : c = xD
                  · subst hcx; exact hcut_xD
                  · by_cases hca : c = aD
                    · subst hca; exact hcut_aD
                    · have hcD : c.1 ∈ D := by
                        have hm : c.1 ∈ SD := c.2
                        simp only [SD, Finset.mem_union, Finset.mem_insert,
                          Finset.mem_singleton] at hm
                        rcases hm with hm | h_eq | h_eq
                        · exact hm
                        · exact (hcx (Subtype.ext h_eq)).elim
                        · exact (hca (Subtype.ext h_eq)).elim
                      have hx_ne_c : xD ≠ c := Ne.symm hcx
                      have ha_ne_c : aD ≠ c := Ne.symm hca
                      have hadj_xa_sub : (KD.induce {t | t ≠ c}).Adj ⟨xD, hx_ne_c⟩ ⟨aD, ha_ne_c⟩ :=
                        hadj_xa
                      apply connected_induce_of_base xD hx_ne_c
                      intro t ht
                      by_cases htx : t = xD
                      · subst htx; exact Reachable.refl _
                      · by_cases hta : t = aD
                        · subst hta; exact hadj_xa_sub.reachable
                        · have htD : t.1 ∈ D := by
                            have hm : t.1 ∈ SD := t.2
                            simp only [SD, Finset.mem_union, Finset.mem_insert,
                              Finset.mem_singleton] at hm
                            rcases hm with hm | h_eq | h_eq
                            · exact hm
                            · exact (htx (Subtype.ext h_eq)).elim
                            · exact (hta (Subtype.ext h_eq)).elim
                          have htc1 : t.1 ≠ c.1 := fun heq ↦ ht (Subtype.ext heq)
                          have hyc1 : y ≠ c.1 := fun h ↦ hy_not_D (h ▸ hcD)
                          obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {v : W | v ≠ c.1})
                            htc1 hyc1).mp ((h2G.2 c.1) ⟨t.1, htc1⟩ ⟨y, hyc1⟩)
                          obtain ⟨q', hq'D, w, hwD, hadj_qw, _, r, hr⟩ :=
                            first_exit D htD hy_not_D p
                          have hw_xa : w = x ∨ w = a := by
                            by_contra hnot
                            push Not at hnot
                            have hwU : w ∈ U := by simp [U, hnot.1, hnot.2]
                            exact compIn_no_edge_out hq'D hwU hwD hadj_qw
                          have hq'_sub : (⟨q', Finset.mem_coe.mpr (Finset.mem_union_left _ hq'D)⟩ :
                              {v : W // v ∈ (SD : Set W)}) ≠ c := by
                            intro heq
                            have hqc : q' = c.1 := Subtype.mk.inj heq
                            exact hp q' (hr q' (Walk.end_mem_support r)).2 hqc
                          have liftToKD : ∀ {u v : W} (hu : u ∈ D) (hv : v ∈ D)
                              (huc : (⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ hu)⟩ :
                                {w : W // w ∈ (SD : Set W)}) ≠ c)
                              (hvc : (⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ hv)⟩ :
                                {w : W // w ∈ (SD : Set W)}) ≠ c)
                              (wlk : G.Walk u v),
                              (∀ s ∈ wlk.support, ∃ hs : s ∈ D,
                                (⟨s, Finset.mem_coe.mpr (Finset.mem_union_left _ hs)⟩ :
                                  {w : W // w ∈ (SD : Set W)}) ≠ c) →
                              (KD.induce {z | z ≠ c}).Reachable ⟨_, huc⟩ ⟨_, hvc⟩ := by
                            intro u v hu hv huc hv_c wlk
                            induction wlk with
                            | nil => intro _; exact Reachable.refl _
                            | @cons s1 s2 s3 hadj_s tl ihtl =>
                              intro hmem
                              obtain ⟨hs2D, hs2c⟩ := hmem s2 (by simp)
                              have hadj_KD : (KD.induce {z | z ≠ c}).Adj ⟨_, huc⟩ ⟨_, hs2c⟩ :=
                                Or.inl hadj_s
                              exact hadj_KD.reachable.trans
                                (ihtl hs2D hv hs2c hv_c (fun s hs ↦ hmem s (by simp [hs])))
                          have hr_KD : (KD.induce {z | z ≠ c}).Reachable ⟨t, ht⟩ ⟨_, hq'_sub⟩ := by
                            have ht_eq : (⟨t.1, Finset.mem_coe.mpr (Finset.mem_union_left _ htD)⟩ :
                                {w : W // w ∈ (SD : Set W)}) = t := Subtype.ext rfl
                            have hr0_KD := liftToKD htD hq'D (ht_eq.symm ▸ ht) hq'_sub r
                              (fun s hs ↦ ⟨(hr s hs).1, fun heq ↦ hp s (hr s hs).2 (Subtype.mk.inj heq)⟩)
                            convert hr0_KD
                          rcases hw_xa with hwx | hwa
                          · rw [hwx] at hadj_qw
                            have hadj_xq : (KD.induce {z | z ≠ c}).Adj ⟨xD, hx_ne_c⟩ ⟨_, hq'_sub⟩ :=
                              Or.inl hadj_qw.symm
                            exact hadj_xq.reachable.trans hr_KD.symm
                          · rw [hwa] at hadj_qw
                            have hadj_aq : (KD.induce {z | z ≠ c}).Adj ⟨aD, ha_ne_c⟩ ⟨_, hq'_sub⟩ :=
                              Or.inl hadj_qw.symm
                            exact hadj_xa_sub.reachable.trans (hadj_aq.reachable.trans hr_KD.symm)
              have hdegGD : ∀ v : {w : W // w ∈ (SD : Set W)},
                  v ≠ xD → v ≠ aD → v ≠ zD → 3 ≤ GD.degree v := by
                intro v hvx hva hvz
                have hvD : v.1 ∈ D := by
                  have hm : v.1 ∈ SD := v.2
                  simp only [SD, Finset.mem_union, Finset.mem_insert,
                    Finset.mem_singleton] at hm
                  rcases hm with hm | h_eq | h_eq
                  · exact hm
                  · exact (hvx (Subtype.ext h_eq)).elim
                  · exact (hva (Subtype.ext h_eq)).elim
                have hv_eq : (⟨v.1, Finset.mem_coe.mpr (Finset.mem_union_left _ hvD)⟩ :
                    {w : W // w ∈ (SD : Set W)}) = v := Subtype.ext rfl
                rw [← hv_eq, degree_induce_compIn_union hvD]
                · apply hdeg v.1 (fun h ↦ hvx (Subtype.ext h)) (fun h ↦ hy_not_D (h ▸ hvD))
                  intro hzv
                  apply hvz
                  dsimp only [zD]
                  rw [dite_eq_left (hzv ▸ v.2)]
                  exact Subtype.ext hzv
                · intro w hw
                  simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
                    true_and, not_and_or, not_not] at hw
                  simp [hw]
              have hc_GD : Fintype.card (SD : Set W) = SD.card := by
                exact Fintype.card_coe SD
              have hcardGD : 4 ≤ Fintype.card (SD : Set W) := by omega
              have hltGD : Fintype.card (SD : Set W) < Fintype.card W := by omega
              obtain ⟨q1, q2, hq1_path, hq2_path, hq_mod⟩ :=
                ih (Fintype.card W ^ 3 - 1) hM_pos GD xD aD zD
                  (card_cube_add_edges_le_pred GD hltGD) hcardGD hxa_ne h2GD hdegGD
              -- Connect `a` to `y` in `G - x` via a simple path `r_ay`; it cannot enter `D`!
              obtain ⟨r_raw, hr_raw⟩ := (reachable_induce_iff (U := {v : W | v ≠ x})
                hax hxy.symm).mp ((h2G.2 x) ⟨a, hax⟩ ⟨y, hxy.symm⟩)
              set r_ay := r_raw.toPath
              have hray_no_x : ∀ w ∈ r_ay.1.support, w ≠ x :=
                fun w hw ↦ hr_raw w (Walk.support_toPath_subset_support r_raw hw)
              have hray_no_D : ∀ w ∈ r_ay.1.support, w ∉ D := by
                intro w hw hwD
                have hw_ne_a : w ≠ a := fun h ↦ ha_not_D (h ▸ hwD)
                set sub := r_ay.1.dropUntil w hw
                obtain ⟨q', hq'D, w_out, hw_outD, hadj_out, hw_out_supp, _⟩ :=
                  first_exit D hwD hy_not_D sub
                have hw_out_ne_x : w_out ≠ x :=
                  hray_no_x w_out (Walk.support_dropUntil_subset_support r_ay.1 hw hw_out_supp)
                have hw_out_eq_a : w_out = a := by
                  by_contra hnea
                  have hwU : w_out ∈ U := by simp [U, hw_out_ne_x, hnea]
                  exact compIn_no_edge_out hq'D hwU hw_outD hadj_out
                subst w_out
                -- `a` is the start of `r_ay.1`, AND `a ∈ sub.support` where `sub` starts at `w ≠ a`!
                have hspec := Walk.take_spec r_ay.1 hw
                have hnd := r_ay.2.support_nodup
                rw [← hspec, Walk.support_append, List.nodup_append'] at hnd
                have ha_pref : a ∈ (r_ay.1.takeUntil w hw).support := Walk.start_mem_support _
                have ha_sub_tl : a ∈ sub.support.tail := by
                  rw [support_eq_cons_tail sub, List.mem_cons] at hw_out_supp
                  rcases hw_out_supp with h_eq | htl
                  · exact (hw_ne_a h_eq.symm).elim
                  · exact htl
                exact List.disjoint_left.mp hnd.2.2 ha_pref ha_sub_tl
              set lq1 : G.Walk x a := liftWalk q1
              set lq2 : G.Walk x a := liftWalk q2
              have hlq1_inter : ∀ t ∈ lq1.support, t ∈ r_ay.1.support → t = a := by
                intro t ht1 ht2
                have htSD : t ∈ SD := Finset.mem_coe.mp (support_liftWalk_subset q1 t ht1)
                simp only [SD, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at htSD
                rcases htSD with htD | htx | hta
                · exact (hray_no_D t ht2 htD).elim
                · exact (hray_no_x t ht2 htx).elim
                · exact hta
              have hlq2_inter : ∀ t ∈ lq2.support, t ∈ r_ay.1.support → t = a := by
                intro t ht1 ht2
                have htSD : t ∈ SD := Finset.mem_coe.mp (support_liftWalk_subset q2 t ht1)
                simp only [SD, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at htSD
                rcases htSD with htD | htx | hta
                · exact (hray_no_D t ht2 htD).elim
                · exact (hray_no_x t ht2 htx).elim
                · exact hta
              refine ⟨lq1.append r_ay.1, lq2.append r_ay.1,
                append_isPath (isPath_liftWalk hq1_path) r_ay.2 hlq1_inter,
                append_isPath (isPath_liftWalk hq2_path) r_ay.2 hlq2_inter, ?_⟩
              simp only [Walk.length_append, lq1, lq2, length_liftWalk]
              omega
          · -- Step 5 (No `4`-cycle on `x` in `G - y`): `|N_G(v) ∩ Nx| ≤ 1` for all `v ∉ {x, y}`!
            have hle1_Nx : ∀ v : W, v ≠ x → v ≠ y → (G.neighborFinset v ∩ Nx).card ≤ 1 := by
              intro v hvx hvy
              rw [Finset.card_le_one]
              intro u1 hu1 u2 hu2
              by_contra hne12
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu1 hu2
              exact hc4 ⟨u1, u2, v, hne12, hvx, hvy, hu1.2, hu2.2, hu1.1.symm, hu2.1.symm⟩
            set U := Finset.univ \ insert x Nx
            have hyU : y ∈ U := by simp [U, hxy.symm, hy_not_Nx]
            set A := compIn G U y
            have hyA : y ∈ A := self_mem_compIn hyU
            have hx_not_A : x ∉ A := fun hm ↦ by
              have h := compIn_subset hm; simp [U] at h
            have hdisj_A_Nx : Disjoint A Nx := by
              rw [Finset.disjoint_left]
              intro w hwA hwNx
              have h := compIn_subset hwA
              simp [U, hwNx] at h
            have hbdy_A : ∀ a ∈ A, ∀ w ∉ A, G.Adj a w → w ∈ Nx := by
              intro a haA w hwA hadj
              by_cases hwU : w ∈ U
              · exact (compIn_no_edge_out haA hwU hwA hadj).elim
              · simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
                  Finset.mem_insert] at hwU
                rcases hwU with rfl | hwNx
                · exfalso
                  have haNx : a ∈ Nx := (G.mem_neighborFinset _ _).mpr hadj.symm
                  exact Finset.disjoint_left.mp hdisj_A_Nx haA haNx
                · exact hwNx
            -- Split on `A.card`: `3 ≤ A.card`, `A.card = 2`, or `A.card = 1` (`A = {y}`).
            by_cases hA3 : 3 ≤ A.card
            · -- Subcase 5a1: `3 ≤ A.card`, apply IH to `contractOne G A Nx`.
              set B1 := contractOne G A Nx
              have hA_ge2 : 2 ≤ (compIn G U y).card := by change 2 ≤ A.card; omega
              have h2B1 : IsTwoConn B1 :=
                isTwoConn_contractOne h2G hyU hA_ge2 hx_not_A hbdy_A
              set yB : Option {v : W // v ∈ A} := some ⟨y, hyA⟩
              set zB : Option {v : W // v ∈ A} :=
                if hzA : z ∈ A then some ⟨z, hzA⟩ else none
              have h2B1_add : IsTwoConn (addEdge B1 none yB) :=
                h2B1.mono (le_addEdge B1 none yB)
              have hcardB1 : 4 ≤ Fintype.card (Option {v : W // v ∈ A}) := by
                simp [Fintype.card_option, Fintype.card_coe]
                omega
              have hltB1 : Fintype.card (Option {v : W // v ∈ A}) < Fintype.card W := by
                simp only [Fintype.card_option, Fintype.card_coe]
                have hdisj_ins : Disjoint A (insert x Nx) := by
                  rw [Finset.disjoint_insert_right]
                  exact ⟨hx_not_A, hdisj_A_Nx⟩
                have hle_univ : (A ∪ insert x Nx).card ≤ Fintype.card W :=
                  Finset.card_le_univ _
                rw [Finset.card_union_of_disjoint hdisj_ins,
                  Finset.card_insert_of_notMem hx_not_Nx] at hle_univ
                omega
              have hdegB1 : ∀ o : Option {v : W // v ∈ A},
                  o ≠ none → o ≠ yB → o ≠ zB → 3 ≤ B1.degree o := by
                intro o hon hoy hoz
                cases o with
                | none => exact (hon rfl).elim
                | some a =>
                  have ha_ne_x : a.1 ≠ x := fun h ↦ hx_not_A (h ▸ a.2)
                  have ha_ne_y : a.1 ≠ y := fun heq ↦ hoy (congrArg some (Subtype.ext heq))
                  have ha_ne_z : a.1 ≠ z := by
                    intro hza
                    apply hoz
                    dsimp only [zB]
                    rw [dite_eq_left (hza ▸ a.2)]
                    exact congrArg some (Subtype.ext hza)
                  exact (hdeg a.1 ha_ne_x ha_ne_y ha_ne_z).trans
                    (degree_le_contractOne a (hbdy_A a.1 a.2) (hle1_Nx a.1 ha_ne_x ha_ne_y))
              obtain ⟨q1, q2, hq1_path, hq2_path, hq_mod⟩ :=
                ih (Fintype.card W ^ 3 - 1) hM_pos B1 none yB zB
                  (card_cube_add_edges_le_pred B1 hltB1)
                  hcardB1 (Option.some_ne_none _).symm h2B1_add hdegB1
              obtain ⟨u1, hu1Nx, r1, hr1_path, hr1_len, hr1_tl⟩ :=
                lift_walk_contractOne hdisj_A_Nx q1 hq1_path
              obtain ⟨u2, hu2Nx, r2, hr2_path, hr2_len, hr2_tl⟩ :=
                lift_walk_contractOne hdisj_A_Nx q2 hq2_path
              have hx_not_r1 : x ∉ r1.support := by
                rw [support_eq_cons_tail r1, List.mem_cons, not_or]
                exact ⟨fun h ↦ hx_not_Nx (h ▸ hu1Nx), fun hm ↦ hx_not_A (hr1_tl x hm)⟩
              have hx_not_r2 : x ∉ r2.support := by
                rw [support_eq_cons_tail r2, List.mem_cons, not_or]
                exact ⟨fun h ↦ hx_not_Nx (h ▸ hu2Nx), fun hm ↦ hx_not_A (hr2_tl x hm)⟩
              refine ⟨.cons ((G.mem_neighborFinset _ _).mp hu1Nx) r1,
                .cons ((G.mem_neighborFinset _ _).mp hu2Nx) r2,
                Walk.IsPath.cons hr1_path hx_not_r1,
                Walk.IsPath.cons hr2_path hx_not_r2, ?_⟩
              simp only [Walk.length_cons, hr1_len, hr2_len]
              omega
            · by_cases hA2 : A.card = 2
              · -- Subcase 5a2: `A.card = 2`, say `A = {y, w}` with `w ≠ y`.
                obtain ⟨w, hwA, hwy⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) y
                have hpair_sub : ({y, w} : Finset W) ⊆ A := by
                  intro t ht
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption
                have hA_eq : A = {y, w} :=
                  (Finset.eq_of_subset_of_card_le hpair_sub
                    (by rw [hA2, Finset.card_pair hwy.symm])).symm
                have hw_ne_x : w ≠ x := fun h ↦ hx_not_A (h ▸ hwA)
                have hw_nb_sub : G.neighborFinset w ⊆ insert y (G.neighborFinset w ∩ Nx) := by
                  intro t ht
                  have hadj_wt : G.Adj w t := (G.mem_neighborFinset _ _).mp ht
                  by_cases htA : t ∈ A
                  · rw [hA_eq, Finset.mem_insert, Finset.mem_singleton] at htA
                    rcases htA with hty | htw
                    · rw [hty]; exact Finset.mem_insert_self y _
                    · exact (G.ne_of_adj hadj_wt htw.symm).elim
                  · exact Finset.mem_insert_of_mem
                      (Finset.mem_inter.mpr ⟨ht, hbdy_A w hwA t htA hadj_wt⟩)
                have hw_deg_le : G.degree w ≤ 2 := by
                  rw [← card_neighborFinset_eq_degree]
                  have hc1 := Finset.card_le_card hw_nb_sub
                  have hc2 := Finset.card_insert_le y (G.neighborFinset w ∩ Nx)
                  have hc3 := hle1_Nx w hw_ne_x hwy
                  omega
                have hw_deg_ge : 2 ≤ G.degree w := h2G.two_le_degree (by omega) w
                have hw_eq_z : w = z := by
                  by_contra hwz
                  have := hdeg w hw_ne_x hwy hwz
                  omega
                have hwy_not_inter : y ∉ G.neighborFinset w ∩ Nx :=
                  fun hm ↦ hy_not_Nx (Finset.mem_inter.mp hm).2
                have hw_card_eq : (insert y (G.neighborFinset w ∩ Nx)).card = 2 := by
                  have hc1 := Finset.card_le_card hw_nb_sub
                  rw [card_neighborFinset_eq_degree] at hc1
                  have hc2 : (insert y (G.neighborFinset w ∩ Nx)).card ≤ 2 := by
                    rw [Finset.card_insert_of_notMem hwy_not_inter]
                    have := hle1_Nx w hw_ne_x hwy
                    omega
                  omega
                have hw_nb_eq : G.neighborFinset w = insert y (G.neighborFinset w ∩ Nx) :=
                  Finset.eq_of_subset_of_card_le hw_nb_sub (by
                    rw [card_neighborFinset_eq_degree, hw_card_eq]; omega)
                have hadj_wy : G.Adj w y := by
                  have hm : y ∈ G.neighborFinset w := by rw [hw_nb_eq]; simp
                  exact (G.mem_neighborFinset _ _).mp hm
                have hw_inter_card : (G.neighborFinset w ∩ Nx).card = 1 := by
                  rw [Finset.card_insert_of_notMem hwy_not_inter] at hw_card_eq
                  omega
                obtain ⟨uw, huw_eq⟩ := Finset.card_eq_one.mp hw_inter_card
                have huw_mem : uw ∈ G.neighborFinset w ∩ Nx := by rw [huw_eq]; simp
                have hadj_w_uw : G.Adj w uw := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp huw_mem).1
                have huw_Nx : uw ∈ Nx := (Finset.mem_inter.mp huw_mem).2
                -- Check if `y` has a neighbor `uy ∈ Nx` with `uy ≠ uw`.
                by_cases hex_uy : ∃ uy ∈ Nx, G.Adj uy y ∧ uy ≠ uw
                · rcases hex_uy with ⟨uy, huy_Nx, hadj_uy_y, huy_ne_uw⟩
                  have hadj_x_uy : G.Adj x uy := (G.mem_neighborFinset _ _).mp huy_Nx
                  have hadj_x_uw : G.Adj x uw := (G.mem_neighborFinset _ _).mp huw_Nx
                  set p1 : G.Walk x y := .cons hadj_x_uy (.cons hadj_uy_y .nil)
                  set p2 : G.Walk x y := .cons hadj_x_uw (.cons hadj_w_uw.symm (.cons hadj_wy .nil))
                  have hp1 : p1.IsPath := by
                    apply Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj_uy_y]))
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false, not_or]
                    exact ⟨G.ne_of_adj hadj_x_uy, hxy⟩
                  have hp2 : p2.IsPath := by
                    have hs1 : (Walk.cons hadj_wy .nil).IsPath :=
                      Walk.IsPath.cons Walk.IsPath.nil (by simp [hwy])
                    have hs2 : (Walk.cons hadj_w_uw.symm (.cons hadj_wy .nil)).IsPath := by
                      apply Walk.IsPath.cons hs1
                      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                        List.not_mem_nil, or_false, not_or]
                      exact ⟨(G.ne_of_adj hadj_w_uw).symm, fun h ↦ hy_not_Nx (h ▸ huw_Nx)⟩
                    apply Walk.IsPath.cons hs2
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false, not_or]
                    exact ⟨G.ne_of_adj hadj_x_uw, hw_ne_x.symm, hxy⟩
                  exact ⟨p1, p2, hp1, hp2, by simp [p1, p2]⟩
                · -- Otherwise `uw` separates `A = {y, w}` from `x`, contradicting `IsTwoConn G`!
                  push Not at hex_uy
                  exfalso
                  have hy_ne_uw : y ≠ uw := fun h ↦ hy_not_Nx (h.symm ▸ huw_Nx)
                  have hx_ne_uw : x ≠ uw := fun h ↦ hx_not_Nx (h.symm ▸ huw_Nx)
                  obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : W | t ≠ uw})
                    hy_ne_uw hx_ne_uw).mp ((h2G.2 uw) ⟨y, hy_ne_uw⟩ ⟨x, hx_ne_uw⟩)
                  obtain ⟨q', hq'A, t_out, ht_outA, hadj_qt, ht_supp, _⟩ :=
                    first_exit A hyA hx_not_A p
                  have ht_Nx : t_out ∈ Nx := hbdy_A q' hq'A t_out ht_outA hadj_qt
                  have ht_ne_uw : t_out ≠ uw := hp t_out ht_supp
                  rw [hA_eq, Finset.mem_insert, Finset.mem_singleton] at hq'A
                  rcases hq'A with hqy | hqw
                  · rw [hqy] at hadj_qt
                    exact ht_ne_uw (hex_uy t_out ht_Nx hadj_qt.symm)
                  · rw [hqw] at hadj_qt
                    have hm : t_out ∈ G.neighborFinset w ∩ Nx :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj_qt, ht_Nx⟩
                    rw [huw_eq, Finset.mem_singleton] at hm
                    exact ht_ne_uw hm
              · -- Subcase 5b: `A.card = 1`, i.e., `A = {y}`, so `G.neighborFinset y = Nx`!
                have hA1 : A.card = 1 := by
                  have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨y, hyA⟩
                  omega
                obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hA1
                have hy0_y : y = y0 := Finset.mem_singleton.mp (hy0_eq ▸ hyA)
                subst hy0_y
                have hy_sub_Nx : G.neighborFinset y ⊆ Nx := by
                  intro t ht
                  have hadj_yt : G.Adj y t := (G.mem_neighborFinset _ _).mp ht
                  have ht_not_A : t ∉ A := by
                    rw [hy0_eq, Finset.mem_singleton]
                    exact (G.ne_of_adj hadj_yt).symm
                  exact hbdy_A y hyA t ht_not_A hadj_yt
                have hy_eq_Nx : G.neighborFinset y = Nx := by
                  apply Finset.eq_of_subset_of_card_le hy_sub_Nx
                  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
                  exact hdeg_le
                -- Pick `u ∈ Nx` with `u ≠ z`.
                have hex_u : ∃ u ∈ Nx, u ≠ z := by
                  by_cases hzNx : z ∈ Nx
                  · obtain ⟨u, huNx, huz⟩ := Finset.exists_mem_ne hNx_card z
                    exact ⟨u, huNx, huz⟩
                  · obtain ⟨u, huNx⟩ := Finset.card_pos.mp (by omega : 0 < Nx.card)
                    exact ⟨u, huNx, fun h ↦ hzNx (h ▸ huNx)⟩
                rcases hex_u with ⟨u, huNx, huz⟩
                have hux : u ≠ x := fun h ↦ hx_not_Nx (h ▸ huNx)
                have huy : u ≠ y := fun h ↦ hy_not_Nx (h ▸ huNx)
                have hu_deg : 3 ≤ G.degree u := hdeg u hux huy huz
                have hu_out : ∃ d0 : W, d0 ∉ insert x (insert y Nx) ∧ G.Adj u d0 := by
                  by_contra hall
                  push Not at hall
                  have hsub : G.neighborFinset u ⊆ ({x, y} : Finset W) := by
                    intro t ht
                    have hadj_ut : G.Adj u t := (G.mem_neighborFinset _ _).mp ht
                    have hmem : t ∈ insert x (insert y Nx) := by
                      by_contra hnot
                      exact hall t hnot hadj_ut
                    simp only [Finset.mem_insert] at hmem
                    rcases hmem with htx | hty | htNx
                    · rw [htx]; simp
                    · rw [hty]; simp
                    · exact (hNx_indep u huNx t htNx hadj_ut).elim
                  have hc1 := Finset.card_le_card hsub
                  have hc2 : ({x, y} : Finset W).card ≤ 2 := Finset.card_le_two
                  rw [card_neighborFinset_eq_degree] at hc1
                  omega
                rcases hu_out with ⟨d0, hd0_out, hadj_ud0⟩
                set U' := Finset.univ \ insert x (insert y Nx)
                have hd0U' : d0 ∈ U' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ d0, hd0_out⟩
                set D := compIn G U' d0
                have hd0D : d0 ∈ D := self_mem_compIn hd0U'
                have hdisj_D_ins : Disjoint D (insert x (insert y Nx)) := by
                  rw [Finset.disjoint_left]
                  intro t htD hmem
                  exact (Finset.mem_sdiff.mp (compIn_subset htD)).2 hmem
                have hx_not_D : x ∉ D :=
                  fun hm ↦ Finset.disjoint_left.mp hdisj_D_ins hm (by simp)
                have hy_not_D : y ∉ D :=
                  fun hm ↦ Finset.disjoint_left.mp hdisj_D_ins hm (by simp)
                have hdisj_D_Nx : Disjoint D Nx := by
                  rw [Finset.disjoint_left]
                  intro t htD htNx
                  exact Finset.disjoint_left.mp hdisj_D_ins htD (by simp [htNx])
                have hbdy_D : ∀ d ∈ D, ∀ w ∉ D, G.Adj d w → w ∈ Nx := by
                  intro d hdD w hwD hadj_dw
                  by_cases hwU' : w ∈ U'
                  · exact (compIn_no_edge_out hdD hwU' hwD hadj_dw).elim
                  · simp only [U', Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
                      Finset.mem_insert] at hwU'
                    rcases hwU' with hwx | hwy | hwNx
                    · exfalso
                      rw [hwx] at hadj_dw
                      exact Finset.disjoint_left.mp hdisj_D_Nx hdD ((G.mem_neighborFinset _ _).mpr hadj_dw.symm)
                    · exfalso
                      rw [hwy] at hadj_dw
                      have hd_nb_y : d ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).mpr hadj_dw.symm
                      rw [hy_eq_Nx] at hd_nb_y
                      exact Finset.disjoint_left.mp hdisj_D_Nx hdD hd_nb_y
                    · exact hwNx
                have hD_card : 2 ≤ D.card := by
                  by_contra hlt2
                  have hD1 : D.card = 1 := by
                    have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨d0, hd0D⟩
                    omega
                  obtain ⟨d1, hd1_eq⟩ := Finset.card_eq_one.mp hD1
                  have hd1_d0 : d0 = d1 := Finset.mem_singleton.mp (hd1_eq ▸ hd0D)
                  subst hd1_d0
                  have hsub_d0 : G.neighborFinset d0 ⊆ G.neighborFinset d0 ∩ Nx := by
                    intro t ht
                    have hadj_dt : G.Adj d0 t := (G.mem_neighborFinset _ _).mp ht
                    have ht_not_D : t ∉ D := by
                      rw [hd1_eq, Finset.mem_singleton]
                      exact (G.ne_of_adj hadj_dt).symm
                    exact Finset.mem_inter.mpr ⟨ht, hbdy_D d0 hd0D t ht_not_D hadj_dt⟩
                  have hc1 := Finset.card_le_card hsub_d0
                  rw [card_neighborFinset_eq_degree] at hc1
                  have hc2 := hle1_Nx d0 (fun h ↦ hx_not_D (h ▸ hd0D)) (fun h ↦ hy_not_D (h ▸ hd0D))
                  have hc3 := h2G.two_le_degree (by omega) d0
                  omega
                set ND := Nx.filter (fun p ↦ ∃ d ∈ D, G.Adj d p)
                have hu_ND : u ∈ ND := by
                  simp only [ND, Finset.mem_filter]
                  exact ⟨huNx, d0, hd0D, hadj_ud0.symm⟩
                have hND_card : 2 ≤ ND.card := by
                  by_contra hlt2
                  have hND_sub : ND ⊆ {u} := by
                    intro p hp
                    rw [Finset.mem_singleton]
                    have hc_le : ND.card ≤ 1 := by omega
                    exact Finset.card_le_one.mp hc_le p hp u hu_ND
                  have hd0_ne_u : d0 ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_D_Nx hd0D (h ▸ huNx)
                  obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : W | t ≠ u})
                    hd0_ne_u hux.symm).mp ((h2G.2 u) ⟨d0, hd0_ne_u⟩ ⟨x, hux.symm⟩)
                  obtain ⟨q', hq'D, w_out, hw_outD, hadj_qw, hw_supp, _⟩ :=
                    first_exit D hd0D hx_not_D p
                  have hw_ND : w_out ∈ ND := by
                    simp only [ND, Finset.mem_filter]
                    exact ⟨hbdy_D q' hq'D w_out hw_outD hadj_qw, q', hq'D, hadj_qw⟩
                  exact hp w_out hw_supp (Finset.mem_singleton.mp (hND_sub hw_ND))
                obtain ⟨v1, hv1_ND, hv1_ne_u⟩ := Finset.exists_mem_ne hND_card u
                set X0 : Finset W := {u}
                set X1 : Finset W := ND.erase u
                have hdisj_DX0 : Disjoint D X0 := by
                  rw [Finset.disjoint_singleton_right]
                  exact fun hm ↦ Finset.disjoint_left.mp hdisj_D_Nx hm huNx
                have hdisj_DX1 : Disjoint D X1 := by
                  rw [Finset.disjoint_left]
                  intro t htD htX1
                  have htNx : t ∈ Nx := (Finset.mem_filter.mp (Finset.mem_erase.mp htX1).2).1
                  exact Finset.disjoint_left.mp hdisj_D_Nx htD htNx
                have hdisj_01 : Disjoint X0 X1 := by
                  rw [Finset.disjoint_singleton_left]
                  exact Finset.notMem_erase u ND
                have hbdy_D01 : ∀ q ∈ D, ∀ w ∉ D, G.Adj q w → w ∈ X0 ∪ X1 := by
                  intro q hqD w hwD hadj_qw
                  have hwND : w ∈ ND :=
                    Finset.mem_filter.mpr ⟨hbdy_D q hqD w hwD hadj_qw, q, hqD, hadj_qw⟩
                  by_cases hwu : w = u
                  · subst hwu; simp [X0]
                  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwu, hwND⟩)
                have hex0 : ∃ q0 ∈ D, ∃ u0 ∈ X0, G.Adj q0 u0 :=
                  ⟨d0, hd0D, u, by simp [X0], hadj_ud0.symm⟩
                have hex1 : ∃ q1 ∈ D, ∃ u1 ∈ X1, G.Adj q1 u1 := by
                  have hv1_X1 : v1 ∈ X1 := Finset.mem_erase.mpr ⟨hv1_ne_u, hv1_ND⟩
                  rcases (Finset.mem_filter.mp hv1_ND).2 with ⟨q1, hq1D, hadj_q1⟩
                  exact ⟨q1, hq1D, v1, hv1_X1, hadj_q1⟩
                set G2 := contractTwo G D X0 X1
                have h2G2 : IsTwoConn (addEdge G2 (.inr 0) (.inr 1)) :=
                  isTwoConn_addEdge_contractTwo h2G hd0U' hdisj_DX0 hbdy_D01 hex0 hex1
                have hcardG2 : 4 ≤ Fintype.card ({v : W // v ∈ D} ⊕ Fin 2) := by
                  simp [Fintype.card_sum, Fintype.card_coe]
                  omega
                have hltG2 : Fintype.card ({v : W // v ∈ D} ⊕ Fin 2) < Fintype.card W := by
                  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
                  have hle_u : (D ∪ insert x (insert y Nx)).card ≤ Fintype.card W :=
                    Finset.card_le_univ _
                  rw [Finset.card_union_of_disjoint hdisj_D_ins,
                    Finset.card_insert_of_notMem (by simp [hxy, hx_not_Nx]),
                    Finset.card_insert_of_notMem hy_not_Nx] at hle_u
                  omega
                set zG2 : {v : W // v ∈ D} ⊕ Fin 2 :=
                  if hzD : z ∈ D then .inl ⟨z, hzD⟩ else .inr 0
                have hdegG2 : ∀ s : {v : W // v ∈ D} ⊕ Fin 2,
                    s ≠ .inr 0 → s ≠ .inr 1 → s ≠ zG2 → 3 ≤ G2.degree s := by
                  intro s hs0 hs1 hsz
                  cases s with
                  | inr j =>
                    fin_cases j
                    · exact (hs0 rfl).elim
                    · exact (hs1 rfl).elim
                  | inl a =>
                    have hax : a.1 ≠ x := fun h ↦ hx_not_D (h ▸ a.2)
                    have hay : a.1 ≠ y := fun h ↦ hy_not_D (h ▸ a.2)
                    have haz : a.1 ≠ z := by
                      intro hza
                      apply hsz
                      dsimp only [zG2]
                      rw [dite_eq_left (hza ▸ a.2)]
                      exact congrArg Sum.inl (Subtype.ext hza)
                    have hX0_sub : G.neighborFinset a.1 ∩ X0 ⊆ G.neighborFinset a.1 ∩ Nx :=
                      Finset.inter_subset_inter_left (by simp [X0, huNx])
                    have hX1_sub : G.neighborFinset a.1 ∩ X1 ⊆ G.neighborFinset a.1 ∩ Nx := by
                      apply Finset.inter_subset_inter_left
                      intro t ht
                      exact (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1
                    exact (hdeg a.1 hax hay haz).trans (degree_le_contractTwo a (hbdy_D01 a.1 a.2)
                      ((Finset.card_le_card hX0_sub).trans (hle1_Nx a.1 hax hay))
                      ((Finset.card_le_card hX1_sub).trans (hle1_Nx a.1 hax hay)))
                have h01_ne : (Sum.inr 0 : {v : W // v ∈ D} ⊕ Fin 2) ≠ .inr 1 := by intro h; simp at h
                obtain ⟨q1, q2, hq1_path, hq2_path, hq_mod⟩ :=
                  ih (Fintype.card W ^ 3 - 1) hM_pos G2 (.inr 0) (.inr 1) zG2
                    (card_cube_add_edges_le_pred G2 hltG2)
                    hcardG2 h01_ne h2G2 hdegG2
                obtain ⟨u0_1, hu0_1, p_1, hp1_X1, r1, hr1_path, hr1_len, hr1_supp⟩ :=
                  lift_walk_contractTwo hdisj_DX0 hdisj_DX1 hdisj_01 q1 hq1_path
                obtain ⟨u0_2, hu0_2, p_2, hp2_X1, r2, hr2_path, hr2_len, hr2_supp⟩ :=
                  lift_walk_contractTwo hdisj_DX0 hdisj_DX1 hdisj_01 q2 hq2_path
                rw [Finset.mem_singleton] at hu0_1 hu0_2
                subst u0_1; subst u0_2
                have hp1_Nx : p_1 ∈ Nx :=
                  (Finset.mem_filter.mp (Finset.mem_erase.mp hp1_X1).2).1
                have hp2_Nx : p_2 ∈ Nx :=
                  (Finset.mem_filter.mp (Finset.mem_erase.mp hp2_X1).2).1
                have hadj_xu : G.Adj x u := (G.mem_neighborFinset _ _).mp huNx
                have hadj_p1y : G.Adj p_1 y :=
                  ((G.mem_neighborFinset _ _).mp (hy_eq_Nx.symm ▸ hp1_Nx)).symm
                have hadj_p2y : G.Adj p_2 y :=
                  ((G.mem_neighborFinset _ _).mp (hy_eq_Nx.symm ▸ hp2_Nx)).symm
                have build_xy : ∀ (pi : W) (hpi_X1 : pi ∈ X1) (hadj_piy : G.Adj pi y)
                    (ri : G.Walk u pi), ri.IsPath →
                    (∀ t ∈ ri.support, t ∈ D ∨ t = u ∨ t = pi) →
                    ∃ wi : G.Walk x y, wi.IsPath ∧ wi.length = ri.length + 2 := by
                  intro pi hpi_X1 hadj_piy ri hri_path hri_supp
                  have hy_not_ri : y ∉ ri.support := by
                    intro hm
                    rcases hri_supp y hm with hyD | hyu | h_eq
                    · exact hy_not_D hyD
                    · exact huy hyu.symm
                    · exact (G.ne_of_adj hadj_piy) h_eq.symm
                  have hri_y_path : (ri.append (.cons hadj_piy .nil)).IsPath := by
                    apply append_isPath hri_path
                      (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj_piy]))
                    intro t htr ht_end
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at ht_end
                    rcases ht_end with rfl | rfl
                    · rfl
                    · exact (hy_not_ri htr).elim
                  have hx_not_riy : x ∉ (ri.append (.cons hadj_piy .nil)).support := by
                    intro hm
                    rw [Walk.support_append] at hm
                    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
                      List.mem_append, List.mem_singleton] at hm
                    rcases hm with hmr | h_eq
                    · rcases hri_supp x hmr with hxD | hxu | hxpi
                      · exact hx_not_D hxD
                      · exact hux hxu.symm
                      · have hpiNx := (Finset.mem_filter.mp (Finset.mem_erase.mp hpi_X1).2).1
                        exact hx_not_Nx (hxpi ▸ hpiNx)
                    · exact hxy h_eq
                  exact ⟨.cons hadj_xu (ri.append (.cons hadj_piy .nil)),
                    Walk.IsPath.cons hri_y_path hx_not_riy, by simp [Walk.length_append]⟩
                obtain ⟨w1, hw1_path, hw1_len⟩ :=
                  build_xy p_1 hp1_X1 hadj_p1y r1 hr1_path hr1_supp
                obtain ⟨w2, hw2_path, hw2_len⟩ :=
                  build_xy p_2 hp2_X1 hadj_p2y r2 hr2_path hr2_supp
                exact ⟨w1, w2, hw1_path, hw2_path, by rw [hw1_len, hw2_len, hr1_len, hr2_len]; omega⟩
    · -- Step 1b: `¬ IsTwoConn G` (cut-vertex reduction).
      -- First show `G.Connected`.
      have hG_conn : G.Connected := by
        set Cx0 := compIn G Finset.univ x
        have hx_Cx0 : x ∈ Cx0 := self_mem_compIn (Finset.mem_univ x)
        by_cases hfull : Cx0 = Finset.univ
        · have hreach : ∀ v : W, G.Reachable x v := by
            intro v
            have hv : v ∈ Cx0 := hfull ▸ Finset.mem_univ v
            rcases mem_compIn_iff.mp hv with ⟨_, p, _⟩
            exact ⟨p⟩
          exact @Connected.mk _ G (fun a b ↦ (hreach a).symm.trans (hreach b)) ⟨x⟩
        · exfalso
          have hy_not_Cx0 : y ∉ Cx0 := by
            intro hy_Cx0
            rcases mem_compIn_iff.mp hy_Cx0 with ⟨_, p_xy, _⟩
            apply hfull
            ext v
            simp only [Finset.mem_univ, iff_true]
            rw [mem_compIn_iff]
            refine ⟨Finset.mem_univ v, ?_⟩
            obtain ⟨q⟩ := h2conn.1 x v
            have liftG : ∀ {a b : W} (wlk : (addEdge G x y).Walk a b), G.Reachable a b := by
              intro a b wlk
              induction wlk with
              | nil => exact Reachable.refl _
              | @cons u1 u2 u3 hadj tl ihtl =>
                have hr_step : G.Reachable u1 u2 := by
                  rcases hadj with hadjG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                  · exact hadjG.reachable
                  · exact ⟨p_xy⟩
                  · exact ⟨p_xy.reverse⟩
                exact hr_step.trans ihtl
            obtain ⟨r⟩ := liftG q
            exact ⟨r, fun _ _ ↦ Finset.mem_univ _⟩
          have hcard_sum : Cx0.card + (Finset.univ \ Cx0).card = Fintype.card W := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Cx0)
            rw [Finset.card_univ] at this
            omega
          by_cases hCx0_2 : 2 ≤ Cx0.card
          · obtain ⟨w, hwCx0, hwx⟩ := Finset.exists_mem_ne hCx0_2 x
            obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : W | t ≠ x})
              hwx hxy.symm).mp ((h2conn.2 x) ⟨w, hwx⟩ ⟨y, hxy.symm⟩)
            obtain ⟨q', hq'Cx0, t_out, ht_outCx0, hadj_qt, ht_supp, h_r⟩ :=
              first_exit Cx0 hwCx0 hy_not_Cx0 p
            rcases h_r with ⟨r_walk, hr_walk⟩
            have hq'_ne_x : q' ≠ x := hp q' (hr_walk q' (Walk.end_mem_support r_walk)).2
            have ht_ne_x : t_out ≠ x := hp t_out ht_supp
            have hadjG : G.Adj q' t_out := by
              rcases hadj_qt with hadjG | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
              · exact hadjG
              · exact (hq'_ne_x rfl).elim
              · exact (ht_ne_x rfl).elim
            exact compIn_no_edge_out hq'Cx0 (Finset.mem_univ t_out) ht_outCx0 hadjG
          · have hCo_2 : 2 ≤ (Finset.univ \ Cx0).card := by omega
            obtain ⟨w, hwCo, hwy⟩ := Finset.exists_mem_ne hCo_2 y
            have hw_not_Cx0 : w ∉ Cx0 := (Finset.mem_sdiff.mp hwCo).2
            obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : W | t ≠ y}) hxy hwy).mp
              ((h2conn.2 y) ⟨x, hxy⟩ ⟨w, hwy⟩)
            obtain ⟨q', hq'Cx0, t_out, ht_outCx0, hadj_qt, ht_supp, r_walk, hr_walk⟩ :=
              first_exit Cx0 hx_Cx0 hw_not_Cx0 p
            have hq'_ne_y : q' ≠ y := hp q' (hr_walk q' (Walk.end_mem_support r_walk)).2
            have ht_ne_y : t_out ≠ y := hp t_out ht_supp
            have hadjG : G.Adj q' t_out := by
              rcases hadj_qt with hadjG | ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
              · exact hadjG
              · exact (ht_ne_y rfl).elim
              · exact (hq'_ne_y rfl).elim
            exact compIn_no_edge_out hq'Cx0 (Finset.mem_univ t_out) ht_outCx0 hadjG
      -- Obtain cut-vertex `b : W` such that `G - b` is disconnected.
      have hex_b : ∃ b : W, ¬ (G.induce {v : W | v ≠ b}).Connected := by
        by_contra hall
        push Not at hall
        exact h2G ⟨hG_conn, hall⟩
      rcases hex_b with ⟨b, hb_cut⟩
      have hbx : b ≠ x := by
        rintro rfl
        apply hb_cut
        have heq : G.induce {v : W | v ≠ b} = (addEdge G b y).induce {v : W | v ≠ b} := by
          ext ⟨u1, hu1⟩ ⟨u2, hu2⟩
          simp only [induce_adj, addEdge]
          simp at hu1 hu2
          tauto
        rw [heq]
        exact h2conn.2 b
      have hby : b ≠ y := by
        rintro rfl
        apply hb_cut
        have heq : G.induce {v : W | v ≠ b} = (addEdge G x b).induce {v : W | v ≠ b} := by
          ext ⟨u1, hu1⟩ ⟨u2, hu2⟩
          simp only [induce_adj, addEdge]
          simp at hu1 hu2
          tauto
        rw [heq]
        exact h2conn.2 b
      set Ub := Finset.univ.erase b
      have hxUb : x ∈ Ub := Finset.mem_erase.mpr ⟨hbx.symm, Finset.mem_univ x⟩
      have hyUb : y ∈ Ub := Finset.mem_erase.mpr ⟨hby.symm, Finset.mem_univ y⟩
      set Cx := compIn G Ub x
      set Cy := compIn G Ub y
      have hxCx : x ∈ Cx := self_mem_compIn hxUb
      have hyCy : y ∈ Cy := self_mem_compIn hyUb
      have hy_not_Cx : y ∉ Cx := by
        intro hyCx
        rcases mem_compIn_iff.mp hyCx with ⟨_, p_xy, hp_xy⟩
        apply hb_cut
        apply connected_induce_of_base x hbx.symm
        intro a ha
        obtain ⟨q, hq⟩ := (reachable_induce_iff (U := {t : W | t ≠ b}) hbx.symm ha).mp
          ((h2conn.2 b) ⟨x, hbx.symm⟩ ⟨a, ha⟩)
        have liftUb : ∀ {u1 u2 : W} (wlk : (addEdge G x y).Walk u1 u2),
            (∀ t ∈ wlk.support, t ≠ b) →
            ∃ r : G.Walk u1 u2, ∀ t ∈ r.support, t ≠ b := by
          intro u1 u2 wlk
          induction wlk with
          | nil =>
            intro hno
            exact ⟨.nil, hno⟩
          | @cons s1 s2 s3 hadj_step tl ihtl =>
            intro hno
            obtain ⟨r_tl, hr_tl⟩ := ihtl (fun t ht ↦ hno t (by simp [ht]))
            have hs1 : s1 ≠ b := hno s1 (by simp)
            rcases hadj_step with hadjG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · refine ⟨.cons hadjG r_tl, fun t ht ↦ ?_⟩
              simp only [Walk.support_cons, List.mem_cons] at ht
              rcases ht with rfl | ht
              · exact hs1
              · exact hr_tl t ht
            · refine ⟨p_xy.append r_tl, fun t ht ↦ ?_⟩
              rw [Walk.support_append] at ht
              rcases List.mem_append.mp ht with ht1 | ht2
              · exact (Finset.mem_erase.mp (hp_xy t ht1)).1
              · exact hr_tl t (List.mem_of_mem_tail ht2)
            · refine ⟨p_xy.reverse.append r_tl, fun t ht ↦ ?_⟩
              rw [Walk.support_append] at ht
              rcases List.mem_append.mp ht with ht1 | ht2
              · rw [Walk.support_reverse, List.mem_reverse] at ht1
                exact (Finset.mem_erase.mp (hp_xy t ht1)).1
              · exact hr_tl t (List.mem_of_mem_tail ht2)
        obtain ⟨r, hr⟩ := liftUb q hq
        exact (reachable_induce_iff hbx.symm ha).mpr ⟨r, hr⟩
      have hdisj_CxCy : Disjoint Cx Cy := by
        rw [Finset.disjoint_left]
        intro w hwCx hwCy
        rcases mem_compIn_iff.mp hwCx with ⟨_, p1, hp1⟩
        rcases mem_compIn_iff.mp hwCy with ⟨_, p2, hp2⟩
        apply hy_not_Cx
        rw [mem_compIn_iff]
        refine ⟨hyUb, p1.append p2.reverse, fun t ht ↦ ?_⟩
        rw [Walk.support_append] at ht
        rcases List.mem_append.mp ht with ht1 | ht2
        · exact hp1 t ht1
        · have ht2' := List.mem_of_mem_tail ht2
          rw [Walk.support_reverse, List.mem_reverse] at ht2'
          exact hp2 t ht2'
      have hUb_eq : Ub = Cx ∪ Cy := by
        apply Finset.Subset.antisymm
        · intro v hvUb
          have hvb : v ≠ b := (Finset.mem_erase.mp hvUb).1
          obtain ⟨q, hq⟩ := (reachable_induce_iff (U := {t : W | t ≠ b}) hvb hbx.symm).mp
            ((h2conn.2 b) ⟨v, hvb⟩ ⟨x, hbx.symm⟩)
          have splitXY : ∀ {u1 u2 : W} (wlk : (addEdge G x y).Walk u1 u2),
              u2 = x → (∀ t ∈ wlk.support, t ≠ b) →
              (∃ r : G.Walk x u1, ∀ t ∈ r.support, t ∈ Ub) ∨
              (∃ r : G.Walk y u1, ∀ t ∈ r.support, t ∈ Ub) := by
            intro u1 u2 wlk
            induction wlk with
            | @nil u0 =>
              intro hu0 _
              subst u0
              exact Or.inl ⟨.nil, by simp [hxUb]⟩
            | @cons s1 s2 s3 hadj_step tl ihtl =>
              intro hs3 hno
              have hs1Ub : s1 ∈ Ub := Finset.mem_erase.mpr ⟨hno s1 (by simp), Finset.mem_univ s1⟩
              have hno_tl : ∀ t ∈ tl.support, t ≠ b := fun t ht ↦ hno t (by simp [ht])
              clear hno
              rcases hadj_step with hadjG | ⟨_, ⟨hs1x, _⟩ | ⟨hs1y, _⟩⟩
              · rcases ihtl hs3 hno_tl with ⟨rx, hrx⟩ | ⟨ry, hry⟩
                · refine Or.inl ⟨rx.append (.cons hadjG.symm .nil), fun t ht ↦ ?_⟩
                  rw [Walk.support_append] at ht
                  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
                    List.mem_append, List.mem_singleton] at ht
                  rcases ht with ht1 | rfl
                  · exact hrx t ht1
                  · exact hs1Ub
                · refine Or.inr ⟨ry.append (.cons hadjG.symm .nil), fun t ht ↦ ?_⟩
                  rw [Walk.support_append] at ht
                  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
                    List.mem_append, List.mem_singleton] at ht
                  rcases ht with ht1 | rfl
                  · exact hry t ht1
                  · exact hs1Ub
              · subst s1
                exact Or.inl ⟨.nil, by simp [hxUb]⟩
              · subst s1
                exact Or.inr ⟨.nil, by simp [hyUb]⟩
          rcases splitXY q rfl hq with ⟨rx, hrx⟩ | ⟨ry, hry⟩
          · exact Finset.mem_union_left _ (mem_compIn_iff.mpr ⟨hvUb, rx, hrx⟩)
          · exact Finset.mem_union_right _ (mem_compIn_iff.mpr ⟨hvUb, ry, hry⟩)
        · exact Finset.union_subset compIn_subset compIn_subset
      have hb_not_Cx : b ∉ Cx := fun hm ↦ (Finset.mem_erase.mp (compIn_subset hm)).1 rfl
      have hb_not_Cy : b ∉ Cy := fun hm ↦ (Finset.mem_erase.mp (compIn_subset hm)).1 rfl
      -- Helper: simple `(s0, b)`-path inside `Cs ∪ {b}` for `Cs = compIn G Ub s0`.
      have path_to_b : ∀ (s0 : W) (hs0 : s0 ∈ Ub),
          (∃ q ∈ compIn G Ub s0, G.Adj q b) ∧
          ∃ p : G.Walk s0 b, p.IsPath ∧ ∀ t ∈ p.support, t ∈ compIn G Ub s0 ∨ t = b := by
        intro s0 hs0
        set Cs := compIn G Ub s0
        have hs0_Cs : s0 ∈ Cs := self_mem_compIn hs0
        have hb_not_Cs : b ∉ Cs := fun hm ↦ (Finset.mem_erase.mp (compIn_subset hm)).1 rfl
        obtain ⟨p0⟩ := hG_conn s0 b
        obtain ⟨q', hq'Cs, w_out, hw_outCs, hadj_qw, _, r_sq, hr_sq⟩ :=
          first_exit Cs hs0_Cs hb_not_Cs p0
        have hw_eq_b : w_out = b := by
          by_contra hneb
          have hwUb : w_out ∈ Ub := Finset.mem_erase.mpr ⟨hneb, Finset.mem_univ w_out⟩
          exact compIn_no_edge_out hq'Cs hwUb hw_outCs hadj_qw
        subst w_out
        set r_full : G.Walk s0 b := r_sq.append (.cons hadj_qw .nil)
        set p_clean := r_full.toPath
        refine ⟨⟨q', hq'Cs, hadj_qw⟩, p_clean.1, p_clean.2, fun t ht ↦ ?_⟩
        have ht_full := Walk.support_toPath_subset_support r_full ht
        rw [Walk.support_append] at ht_full
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
          List.mem_singleton] at ht_full
        rcases ht_full with ht1 | rfl
        · exact Or.inl (hr_sq t ht1).1
        · exact Or.inr rfl
      obtain ⟨⟨qx, hqxCx, hadj_qxb⟩, px_b, hpx_path, hpx_supp⟩ := path_to_b x hxUb
      obtain ⟨⟨qy, hqyCy, hadj_qyb⟩, py_b, hpy_path, hpy_supp⟩ := path_to_b y hyUb
      -- Helper: if `3 ≤ Cs.card`, apply IH to `contractOne G Cs {b}`.
      have solve_large_side : ∀ (s0 o0 : W) (hs0 : s0 ∈ Ub) (ho0 : o0 ∈ Ub),
          ((s0 = x ∧ o0 = y) ∨ (s0 = y ∧ o0 = x)) →
          3 ≤ (compIn G Ub s0).card →
          (∃ p_ob : G.Walk o0 b, p_ob.IsPath ∧ ∀ t ∈ p_ob.support, t ∈ compIn G Ub o0 ∨ t = b) →
          (∃ q_s ∈ compIn G Ub s0, G.Adj q_s b) →
          ∃ (p1 p2 : G.Walk s0 o0), p1.IsPath ∧ p2.IsPath ∧ p1.length % 3 ≠ p2.length % 3 := by
        intro s0 o0 hs0 ho0 hpair hCs3 ⟨p_ob, hpob_path, hpob_supp⟩ ⟨q_s, hqs_Cs, hadj_qsb⟩
        set Cs := compIn G Ub s0
        set Co := compIn G Ub o0
        have hs0_Cs : s0 ∈ Cs := self_mem_compIn hs0
        have ho0_Co : o0 ∈ Co := self_mem_compIn ho0
        have hdisj_so : Disjoint Cs Co := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdisj_CxCy
          · exact hdisj_CxCy.symm
        have ho0_not_Cs : o0 ∉ Cs := Finset.disjoint_right.mp hdisj_so ho0_Co
        have hb_not_Cs : b ∉ Cs := fun hm ↦ (Finset.mem_erase.mp (compIn_subset hm)).1 rfl
        have hdisj_Cs_b : Disjoint Cs ({b} : Finset W) :=
          Finset.disjoint_singleton_right.mpr hb_not_Cs
        -- Notice `compIn (addEdge G x y) (Finset.univ \ {b, o0}) s0 = Cs`!
        set U_add := Finset.univ \ ({b, o0} : Finset W)
        have hs0_ne_b : s0 ≠ b := (Finset.mem_erase.mp hs0).1
        have hs0_ne_o0 : s0 ≠ o0 := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy
          · exact hxy.symm
        have hs0_Uadd : s0 ∈ U_add := by
          simp [U_add, hs0_ne_b, hs0_ne_o0]
        have hCs_eq_add : compIn (addEdge G x y) U_add s0 = Cs := by
          apply Finset.Subset.antisymm
          · intro v hv
            rcases mem_compIn_iff.mp hv with ⟨_, p, hp⟩
            have hpG : ∃ r : G.Walk s0 v, ∀ t ∈ r.support, t ∈ Ub := by
              -- Any walk in `U_add` avoids `o0`, so it never uses the new edge `{x, y}`!
              have walk_no_xy : ∀ {u1 u2 : W} (wlk : (addEdge G x y).Walk u1 u2),
                  (∀ t ∈ wlk.support, t ∈ U_add) →
                  ∃ r : G.Walk u1 u2, ∀ t ∈ r.support, t ∈ Ub := by
                intro u1 u2 wlk
                induction wlk with
                | @nil u0 =>
                  intro hmem
                  have hu0 := hmem u0 (by simp)
                  simp only [U_add, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                    Finset.mem_singleton, true_and, not_or] at hu0
                  exact ⟨.nil, by simp [Ub, hu0.1]⟩
                | @cons a1 a2 a3 hadj_step tl ihtl =>
                  intro hmem
                  have ha1 := hmem a1 (by simp)
                  have ha2 := hmem a2 (by simp)
                  simp only [U_add, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                    Finset.mem_singleton, true_and, not_or] at ha1 ha2
                  have hadjG : G.Adj a1 a2 := by
                    rcases hadj_step with hadjG | ⟨_, ⟨ha1x, ha2y⟩ | ⟨ha1y, ha2x⟩⟩
                    · exact hadjG
                    · rcases hpair with ⟨_, hoy⟩ | ⟨hsy, hox⟩
                      · exact (ha2.2 (ha2y.trans hoy.symm)).elim
                      · exact (ha1.2 (ha1x.trans hox.symm)).elim
                    · rcases hpair with ⟨_, hoy⟩ | ⟨hsy, hox⟩
                      · exact (ha1.2 (ha1y.trans hoy.symm)).elim
                      · exact (ha2.2 (ha2x.trans hox.symm)).elim
                  obtain ⟨r_tl, hr_tl⟩ := ihtl (fun t ht ↦ hmem t (by simp [ht]))
                  refine ⟨.cons hadjG r_tl, fun t ht ↦ ?_⟩
                  simp only [Walk.support_cons, List.mem_cons] at ht
                  rcases ht with rfl | ht
                  · exact Finset.mem_erase.mpr ⟨ha1.1, Finset.mem_univ _⟩
                  · exact hr_tl t ht
              exact walk_no_xy p hp
            rcases hpG with ⟨r, hr⟩
            exact mem_compIn_iff.mpr ⟨hr v (Walk.end_mem_support r), r, hr⟩
          · intro v hv
            rcases mem_compIn_iff.mp hv with ⟨_, p, hp⟩
            have hp_Cs := walk_in_U_stays_in_compIn hs0_Cs p hp
            rw [mem_compIn_iff]
            have liftAdd : ∀ {u1 u2 : W} (wlk : G.Walk u1 u2),
                (∀ t ∈ wlk.support, t ∈ Cs) →
                ∃ r : (addEdge G x y).Walk u1 u2, ∀ t ∈ r.support, t ∈ U_add := by
              intro u1 u2 wlk
              induction wlk with
              | @nil u0 =>
                intro hmem
                have hu0Cs := hmem u0 (by simp)
                have hu0_b : u0 ≠ b := fun h ↦ hb_not_Cs (h ▸ hu0Cs)
                have hu0_o : u0 ≠ o0 := fun h ↦ ho0_not_Cs (h ▸ hu0Cs)
                exact ⟨.nil, by simp [U_add, hu0_b, hu0_o]⟩
              | @cons a1 a2 _ hadjG tl ihtl =>
                intro hmem
                have ha1Cs := hmem a1 (by simp)
                have ha1_b : a1 ≠ b := fun h ↦ hb_not_Cs (h ▸ ha1Cs)
                have ha1_o : a1 ≠ o0 := fun h ↦ ho0_not_Cs (h ▸ ha1Cs)
                let hadj_a : (addEdge G x y).Adj a1 a2 := Or.inl hadjG
                obtain ⟨r_tl, hr_tl⟩ := ihtl (fun t ht ↦ hmem t (by simp [ht]))
                refine ⟨.cons hadj_a r_tl, fun t ht ↦ ?_⟩
                simp only [Walk.support_cons, List.mem_cons] at ht
                rcases ht with rfl | ht
                · simp [U_add, ha1_b, ha1_o]
                · exact hr_tl t ht
            obtain ⟨r_add, hr_add⟩ := liftAdd p hp_Cs
            exact ⟨hr_add v (Walk.end_mem_support r_add), r_add, hr_add⟩
        set H1 := contractOne G Cs {b}
        have hbdy_Cs_G : ∀ a ∈ Cs, ∀ w ∉ Cs, G.Adj a w → w ∈ ({b} : Finset W) := by
          intro a haCs w hwCs hadj_aw
          rw [Finset.mem_singleton]
          by_contra hwb
          exact compIn_no_edge_out haCs (Finset.mem_erase.mpr ⟨hwb, Finset.mem_univ w⟩) hwCs hadj_aw
        have h_adj_none : ∀ (a : {v : W // v ∈ Cs}),
            (addEdge H1 none (some ⟨s0, hs0_Cs⟩)).Adj none (some a) ↔
              (contractOne (addEdge G x y) Cs ({b, o0} : Finset W)).Adj none (some a) := by
          intro a
          dsimp only [addEdge, H1, contractOne]
          have hbo_ne_xy : ¬((b = x ∧ a.1 = y) ∨ (b = y ∧ a.1 = x)) :=
            fun h ↦ h.elim (fun h1 ↦ hbx h1.1) (fun h2 ↦ hby h2.1)
          constructor
          · rintro (⟨u', hu'b, hadj_ua⟩ | ⟨_, ⟨_, h_eq⟩ | ⟨h_bad, _⟩⟩)
            · rw [Finset.mem_singleton] at hu'b
              subst u'
              exact ⟨b, by simp, Or.inl hadj_ua⟩
            · have ha_s0 : a.1 = s0 := congrArg Subtype.val (Option.some.inj h_eq)
              refine ⟨o0, by simp, Or.inr ⟨hxy, ?_⟩⟩
              rcases hpair with ⟨hsx, hoy⟩ | ⟨hsy, hox⟩
              · exact Or.inr ⟨hoy, ha_s0.trans hsx⟩
              · exact Or.inl ⟨hox, ha_s0.trans hsy⟩
            · cases h_bad
          · rintro ⟨u', hu'_bo, hadj_u⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_bo
            rcases hu'_bo with hu'b | hu'o
            · subst u'
              rcases hadj_u with hadj_ba | ⟨_, h_imp⟩
              · exact Or.inl ⟨b, Finset.mem_singleton_self b, hadj_ba⟩
              · exact (hbo_ne_xy h_imp).elim
            · subst u'
              rcases hadj_u with hadj_oa | ⟨_, h_xy⟩
              · exact (compIn_no_edge_out a.2 ho0 ho0_not_Cs hadj_oa.symm).elim
              · refine Or.inr ⟨(Option.some_ne_none _).symm, Or.inl ⟨rfl, congrArg some (Subtype.ext ?_)⟩⟩
                rcases hpair with ⟨hsx, hoy⟩ | ⟨hsy, hox⟩
                · rcases h_xy with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact (hxy (h1.symm.trans hoy)).elim
                  · exact h2.trans hsx.symm
                · rcases h_xy with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact h2.trans hsy.symm
                  · exact (hxy (hox.symm.trans h1)).elim
        have hH1_add_eq : addEdge H1 none (some ⟨s0, hs0_Cs⟩) =
            contractOne (addEdge G x y) Cs ({b, o0} : Finset W) := by
          ext u1 u2
          cases u1 <;> cases u2
          · simp [addEdge, H1, contractOne]
          · rename_i a2
            exact h_adj_none a2
          · rename_i a1
            rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (contractOne _ _ _)]
            exact h_adj_none a1
          · rename_i a1 a2
            dsimp only [addEdge, H1, contractOne]
            constructor
            · rintro (hadjG | ⟨_, ⟨h_bad, _⟩ | ⟨_, h_bad⟩⟩)
              · exact Or.inl hadjG
              · cases h_bad
              · cases h_bad
            · rintro (hadjG | ⟨_, ⟨ha1x, ha2y⟩ | ⟨ha1y, ha2x⟩⟩)
              · exact Or.inl hadjG
              · exfalso
                rcases hpair with ⟨_, hoy⟩ | ⟨_, hox⟩
                · exact ho0_not_Cs (hoy.symm ▸ ha2y ▸ a2.2)
                · exact ho0_not_Cs (hox.symm ▸ ha1x ▸ a1.2)
              · exfalso
                rcases hpair with ⟨_, hoy⟩ | ⟨_, hox⟩
                · exact ho0_not_Cs (hoy.symm ▸ ha1y ▸ a1.2)
                · exact ho0_not_Cs (hox.symm ▸ ha2x ▸ a2.2)
        have h2H1_add : IsTwoConn (addEdge H1 none (some ⟨s0, hs0_Cs⟩)) := by
          rw [hH1_add_eq, ← hCs_eq_add]
          apply isTwoConn_contractOne h2conn hs0_Uadd (by rw [hCs_eq_add]; omega)
            (by rw [hCs_eq_add]; exact ho0_not_Cs)
          intro a ha w hw hadj_add
          rw [hCs_eq_add] at ha hw
          by_cases hw_bo : w ∈ ({b, o0} : Finset W)
          · exact hw_bo
          · have hw_Uadd : w ∈ U_add := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_bo⟩
            rw [← hCs_eq_add] at ha hw
            exact (compIn_no_edge_out ha hw_Uadd hw hadj_add).elim
        have hcardH1 : 4 ≤ Fintype.card (Option {v : W // v ∈ Cs}) := by
          simp [Fintype.card_option, Fintype.card_coe]
          omega
        have hltH1 : Fintype.card (Option {v : W // v ∈ Cs}) < Fintype.card W := by
          simp only [Fintype.card_option, Fintype.card_coe]
          have hsub_u : (Cs ∪ insert b ({o0} : Finset W)).card ≤ Fintype.card W :=
            Finset.card_le_univ _
          have hbo_ne : b ≠ o0 := by
            rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
          have hdisj_Cs_bo : Disjoint Cs (insert b ({o0} : Finset W)) := by
            simp [Finset.disjoint_insert_right, hb_not_Cs, ho0_not_Cs]
          rw [Finset.card_union_of_disjoint hdisj_Cs_bo,
            Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hbo_ne),
            Finset.card_singleton] at hsub_u
          omega
        set zH1 : Option {v : W // v ∈ Cs} :=
          if hzCs : z ∈ Cs then some ⟨z, hzCs⟩ else none
        have hdegH1 : ∀ o : Option {v : W // v ∈ Cs},
            o ≠ none → o ≠ some ⟨s0, hs0_Cs⟩ → o ≠ zH1 → 3 ≤ H1.degree o := by
          intro o hon hos hoz
          cases o with
          | none => exact (hon rfl).elim
          | some a =>
            have ha_ne_s0 : a.1 ≠ s0 := fun heq ↦ hos (congrArg some (Subtype.ext heq))
            have ha_ne_o0 : a.1 ≠ o0 := fun h ↦ ho0_not_Cs (h ▸ a.2)
            have ha_ne_x : a.1 ≠ x := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have ha_ne_y : a.1 ≠ y := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have ha_ne_z : a.1 ≠ z := by
              intro hza
              apply hoz
              dsimp only [zH1]
              rw [dite_eq_left (hza ▸ a.2)]
              exact congrArg some (Subtype.ext hza)
            have hle1_b : (G.neighborFinset a.1 ∩ ({b} : Finset W)).card ≤ 1 :=
              (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
            exact (hdeg a.1 ha_ne_x ha_ne_y ha_ne_z).trans
              (degree_le_contractOne a (hbdy_Cs_G a.1 a.2) hle1_b)
        obtain ⟨q1, q2, hq1_path, hq2_path, hq_mod⟩ :=
          ih (Fintype.card W ^ 3 - 1) hM_pos H1 none (some ⟨s0, hs0_Cs⟩) zH1
            (card_cube_add_edges_le_pred H1 hltH1)
            hcardH1 (Option.some_ne_none _).symm h2H1_add hdegH1
        obtain ⟨ub1, hub1, r1, hr1_path, hr1_len, hr1_tl⟩ :=
          lift_walk_contractOne hdisj_Cs_b q1 hq1_path
        obtain ⟨ub2, hub2, r2, hr2_path, hr2_len, hr2_tl⟩ :=
          lift_walk_contractOne hdisj_Cs_b q2 hq2_path
        rw [Finset.mem_singleton] at hub1 hub2
        subst ub1; subst ub2
        have hdisj_r_pob : ∀ (ri : G.Walk b s0), (∀ t ∈ ri.support.tail, t ∈ Cs) →
            ∀ t ∈ ri.reverse.support, t ∈ p_ob.reverse.support → t = b := by
          intro ri hri_tl t ht1 ht2
          rw [Walk.support_reverse, List.mem_reverse] at ht1 ht2
          rw [support_eq_cons_tail ri, List.mem_cons] at ht1
          rcases ht1 with rfl | ht1_tl
          · rfl
          · have htCs : t ∈ Cs := hri_tl t ht1_tl
            rcases hpob_supp t ht2 with htCo | rfl
            · exact (Finset.disjoint_left.mp hdisj_so htCs htCo).elim
            · rfl
        refine ⟨r1.reverse.append p_ob.reverse, r2.reverse.append p_ob.reverse,
          append_isPath hr1_path.reverse hpob_path.reverse (hdisj_r_pob r1 hr1_tl),
          append_isPath hr2_path.reverse hpob_path.reverse (hdisj_r_pob r2 hr2_tl), ?_⟩
        simp only [Walk.length_append, Walk.length_reverse, hr1_len, hr2_len]
        omega
      -- Now apply `solve_large_side` if `3 ≤ Cx.card` or `3 ≤ Cy.card`, else `Cx.card ≤ 2` and `Cy.card ≤ 2`.
      by_cases hCx3 : 3 ≤ Cx.card
      · exact solve_large_side x y hxUb hyUb (Or.inl ⟨rfl, rfl⟩) hCx3
          ⟨py_b, hpy_path, hpy_supp⟩ ⟨qx, hqxCx, hadj_qxb⟩
      · by_cases hCy3 : 3 ≤ Cy.card
        · obtain ⟨p1, p2, hp1, hp2, hmod⟩ :=
            solve_large_side y x hyUb hxUb (Or.inr ⟨rfl, rfl⟩) hCy3
              ⟨px_b, hpx_path, hpx_supp⟩ ⟨qy, hqyCy, hadj_qyb⟩
          exact ⟨p1.reverse, p2.reverse, hp1.reverse, hp2.reverse, by simpa using hmod⟩
        · -- Small case: `Cx.card ≤ 2` and `Cy.card ≤ 2`, with `Cx.card + Cy.card = Fintype.card W - 1 ≥ 3`.
          have hsum_card : Cx.card + Cy.card = Fintype.card W - 1 := by
            have hcUb : Ub.card = Fintype.card W - 1 := by
              simp [Ub, Finset.card_erase_of_mem]
            rw [← hcUb, hUb_eq, Finset.card_union_of_disjoint hdisj_CxCy]
          have solve_card2_side : ∀ (s0 o0 : W) (hs0 : s0 ∈ Ub) (ho0 : o0 ∈ Ub),
              ((s0 = x ∧ o0 = y) ∨ (s0 = y ∧ o0 = x)) →
              (compIn G Ub s0).card = 2 →
              (compIn G Ub o0).card ≤ 2 →
              (∃ p_ob : G.Walk o0 b, p_ob.IsPath ∧ ∀ t ∈ p_ob.support, t ∈ compIn G Ub o0 ∨ t = b) →
              ∃ (p1 p2 : G.Walk s0 o0), p1.IsPath ∧ p2.IsPath ∧ p1.length % 3 ≠ p2.length % 3 := by
            intro s0 o0 hs0 ho0 hpair hCs2 hCo2 ⟨p_ob, hpob_path, hpob_supp⟩
            set Cs := compIn G Ub s0
            set Co := compIn G Ub o0
            have hs0_Cs : s0 ∈ Cs := self_mem_compIn hs0
            have ho0_Co : o0 ∈ Co := self_mem_compIn ho0
            have hdisj_so : Disjoint Cs Co := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hdisj_CxCy
              · exact hdisj_CxCy.symm
            have hb_not_Cs : b ∉ Cs := fun hm ↦ (Finset.mem_erase.mp (compIn_subset hm)).1 rfl
            have hb_not_Co : b ∉ Co := fun hm ↦ (Finset.mem_erase.mp (compIn_subset hm)).1 rfl
            obtain ⟨w, hwCs, hws0⟩ := Finset.exists_mem_ne (by omega : 1 < Cs.card) s0
            have hCs_eq : Cs = {s0, w} :=
              (Finset.eq_of_subset_of_card_le
                (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht;
                    rcases ht with rfl | rfl <;> assumption)
                (by rw [hCs2, Finset.card_pair hws0.symm])).symm
            have hw_ne_b : w ≠ b := fun h ↦ hb_not_Cs (h ▸ hwCs)
            have hw_ne_o0 : w ≠ o0 := fun h ↦ Finset.disjoint_left.mp hdisj_so hwCs (h ▸ ho0_Co)
            have hw_ne_x : w ≠ x := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hw_ne_y : w ≠ y := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hw_nb_sub : G.neighborFinset w ⊆ ({s0, b} : Finset W) := by
              intro t ht
              have hadj_wt : G.Adj w t := (G.mem_neighborFinset _ _).mp ht
              by_cases htUb : t ∈ Ub
              · have htCs : t ∈ Cs := by
                  by_contra hnot
                  exact compIn_no_edge_out hwCs htUb hnot hadj_wt
                rw [hCs_eq, Finset.mem_insert, Finset.mem_singleton] at htCs
                rcases htCs with rfl | rfl
                · simp
                · exact (G.ne_of_adj hadj_wt rfl).elim
              · simp only [Ub, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at htUb
                subst t; simp
            have hw_deg_ge2 : 2 ≤ G.degree w := by
              have hdeg_add : 2 ≤ (addEdge G x y).degree w := h2conn.two_le_degree (by omega) w
              have heq_deg : (addEdge G x y).degree w = G.degree w := by
                rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
                congr 1; ext t
                rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
                dsimp only [addEdge]
                tauto
              omega
            have hw_nb_eq : G.neighborFinset w = ({s0, b} : Finset W) := by
              apply Finset.eq_of_subset_of_card_le hw_nb_sub
              have hc2 : ({s0, b} : Finset W).card ≤ 2 := Finset.card_le_two
              rw [card_neighborFinset_eq_degree]
              omega
            have hadj_ws0 : G.Adj w s0 := (G.mem_neighborFinset _ _).mp (by rw [hw_nb_eq]; simp)
            have hadj_wb : G.Adj w b := (G.mem_neighborFinset _ _).mp (by rw [hw_nb_eq]; simp)
            have hw_deg_eq2 : G.degree w = 2 := by
              rw [← card_neighborFinset_eq_degree, hw_nb_eq,
                Finset.card_pair (Finset.mem_erase.mp hs0).1]
            have hw_eq_z : w = z := by
              by_contra hwz
              have := hdeg w hw_ne_x hw_ne_y hwz
              omega
            -- If `G.Adj s0 b`, then `s0 - b` (len 1) and `s0 - w - b` (len 2) + `p_ob.reverse` finish!
            by_cases hadj_s0b : G.Adj s0 b
            · set r1 : G.Walk s0 b := .cons hadj_s0b .nil
              set r2 : G.Walk s0 b := .cons hadj_ws0.symm (.cons hadj_wb .nil)
              have hr1_path : r1.IsPath :=
                Walk.IsPath.cons Walk.IsPath.nil (by simp [(Finset.mem_erase.mp hs0).1])
              have hr2_path : r2.IsPath := by
                apply Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hw_ne_b]))
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false, not_or]
                exact ⟨hws0.symm, (Finset.mem_erase.mp hs0).1⟩
              have hdisj1 : ∀ t ∈ r1.support, t ∈ p_ob.reverse.support → t = b := by
                intro t ht1 ht2
                rw [Walk.support_reverse, List.mem_reverse] at ht2
                simp only [r1, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at ht1
                rcases ht1 with hts | htb
                · rw [hts] at ht2 ⊢
                  rcases hpob_supp s0 ht2 with hs0_Co | h_eq
                  · exact (Finset.disjoint_left.mp hdisj_so hs0_Cs hs0_Co).elim
                  · exact h_eq
                · exact htb
              have hdisj2 : ∀ t ∈ r2.support, t ∈ p_ob.reverse.support → t = b := by
                intro t ht1 ht2
                rw [Walk.support_reverse, List.mem_reverse] at ht2
                simp only [r2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at ht1
                rcases ht1 with hts | htw | htb
                · rw [hts] at ht2 ⊢
                  rcases hpob_supp s0 ht2 with hs0_Co | h_eq
                  · exact (Finset.disjoint_left.mp hdisj_so hs0_Cs hs0_Co).elim
                  · exact h_eq
                · rw [htw] at ht2 ⊢
                  rcases hpob_supp w ht2 with hw_Co | h_eq
                  · exact (Finset.disjoint_left.mp hdisj_so hwCs hw_Co).elim
                  · exact h_eq
                · exact htb
              refine ⟨r1.append p_ob.reverse, r2.append p_ob.reverse,
                append_isPath hr1_path hpob_path.reverse hdisj1,
                append_isPath hr2_path hpob_path.reverse hdisj2, ?_⟩
              simp only [r1, r2, Walk.length_append, Walk.length_cons, Walk.length_nil,
                Walk.length_reverse]
              omega
            · -- Otherwise `¬ G.Adj s0 b`! Inspect `Co.card ∈ {1, 2}`:
              by_cases hCo_eq2 : Co.card = 2
              · obtain ⟨w', hw'Co, hw'o0⟩ := Finset.exists_mem_ne (by omega : 1 < Co.card) o0
                have hCo_eq : Co = {o0, w'} :=
                  (Finset.eq_of_subset_of_card_le
                    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht;
                        rcases ht with rfl | rfl <;> assumption)
                    (by rw [hCo_eq2, Finset.card_pair hw'o0.symm])).symm
                have hw'_ne_s0 : w' ≠ s0 :=
                  fun h ↦ Finset.disjoint_right.mp hdisj_so hw'Co (h ▸ hs0_Cs)
                have hw'_ne_x : w' ≠ x := by
                  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                have hw'_ne_y : w' ≠ y := by
                  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                have hw'_ne_z : w' ≠ z := by
                  rw [← hw_eq_z]
                  exact fun h ↦ Finset.disjoint_left.mp hdisj_so (h.symm ▸ hwCs) hw'Co
                have hw'_nb_sub : G.neighborFinset w' ⊆ ({o0, b} : Finset W) := by
                  intro t ht
                  have hadj_w't : G.Adj w' t := (G.mem_neighborFinset _ _).mp ht
                  by_cases htUb : t ∈ Ub
                  · have htCo : t ∈ Co := by
                      by_contra hnot
                      exact compIn_no_edge_out hw'Co htUb hnot hadj_w't
                    rw [hCo_eq, Finset.mem_insert, Finset.mem_singleton] at htCo
                    rcases htCo with rfl | rfl
                    · simp
                    · exact (G.ne_of_adj hadj_w't rfl).elim
                  · simp only [Ub, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at htUb
                    subst t; simp
                have hc1 := Finset.card_le_card hw'_nb_sub
                have hc2 : ({o0, b} : Finset W).card ≤ 2 := Finset.card_le_two
                rw [card_neighborFinset_eq_degree] at hc1
                have hc3 := hdeg w' hw'_ne_x hw'_ne_y hw'_ne_z
                omega
              · have hCo_eq1 : Co.card = 1 := by
                  have hpos : 1 ≤ Co.card := Finset.card_pos.mpr ⟨o0, ho0_Co⟩
                  omega
                obtain ⟨o1, ho1_eq⟩ := Finset.card_eq_one.mp hCo_eq1
                have ho1_o0 : o0 = o1 := Finset.mem_singleton.mp (ho1_eq ▸ ho0_Co)
                subst o1
                -- Now `Ub = {s0, w, o0}` and `¬ G.Adj s0 b`, so `G.neighborFinset b ⊆ {w, o0}`!
                have hb_nb_sub : G.neighborFinset b ⊆ ({w, o0} : Finset W) := by
                  intro t ht
                  have hadj_bt : G.Adj b t := (G.mem_neighborFinset _ _).mp ht
                  have htUb : t ∈ Ub :=
                    Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj_bt).symm, Finset.mem_univ t⟩
                  have ht_union : t ∈ Cs ∪ Co := by
                    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · rwa [← hUb_eq]
                    · rw [Finset.union_comm]; rwa [← hUb_eq]
                  rw [hCs_eq, ho1_eq] at ht_union
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht_union
                  rcases ht_union with (rfl | rfl) | rfl
                  · exact (hadj_s0b hadj_bt.symm).elim
                  · simp
                  · simp
                have hc1 := Finset.card_le_card hb_nb_sub
                have hc2 : ({w, o0} : Finset W).card ≤ 2 := Finset.card_le_two
                rw [card_neighborFinset_eq_degree] at hc1
                have hb_ne_z : b ≠ z := by rw [← hw_eq_z]; exact hw_ne_b.symm
                have hc3 := hdeg b hbx hby hb_ne_z
                omega
          by_cases hCx2 : Cx.card = 2
          · exact solve_card2_side x y hxUb hyUb (Or.inl ⟨rfl, rfl⟩) hCx2 (by change Cy.card ≤ 2; omega)
              ⟨py_b, hpy_path, hpy_supp⟩
          · have hCy2 : Cy.card = 2 := by
              have hpos : 1 ≤ Cx.card := Finset.card_pos.mpr ⟨x, hxCx⟩
              omega
            obtain ⟨p1, p2, hp1, hp2, hmod⟩ :=
              solve_card2_side y x hyUb hxUb (Or.inr ⟨rfl, rfl⟩) hCy2 (by change Cx.card ≤ 2; omega)
                ⟨px_b, hpx_path, hpx_supp⟩
            exact ⟨p1.reverse, p2.reverse, hp1.reverse, hp2.reverse, by simpa using hmod⟩

end DeanThreeProof
