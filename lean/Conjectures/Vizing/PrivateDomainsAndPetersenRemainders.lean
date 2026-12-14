import Mathlib

theorem Conjectures.Vizing.PrivateDomainsAndPetersenRemainders : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (x : V),
    let cov := fun (S : Finset V) (w : V) => ∃ u ∈ S, u = w ∨ G.Adj u w
    let T := Finset.univ.filter fun u => u = x ∨ G.Adj x u
    let U := Finset.univ \ T
    let W := Finset.univ.filter fun w => ¬ cov T w
    let minD := fun {A : Type} (K : SimpleGraph A) (m : ℕ) =>
      IsLeast {n : ℕ | ∃ S : Finset A, S.card = n ∧
        ∀ z : A, ∃ t ∈ S, t = z ∨ K.Adj t z} m
    let petals := fun (a : Fin 3 → V) (i : Fin 3) =>
      W.filter fun w => (w = a i ∨ G.Adj w (a i)) ∧
        ∀ j, (w = a j ∨ G.Adj w (a j)) → j = i
    let rooted :=
      ∃ a : Fin 3 → V, (∀ i, a i ∈ W) ∧
      (∀ i j, i ≠ j → a i ≠ a j ∧ ¬ G.Adj (a i) (a j)) ∧
      ∀ u ∈ U, ∀ i j, (∀ w ∈ petals a i, cov {u} w) →
        (∀ w ∈ petals a j, cov {u} w) → i = j
    let petersen :=
      ∃ f : V → Finset (Fin 5), (∀ w ∈ W, (f w).card = 2) ∧
      (∀ u ∈ W, ∀ w ∈ W, f u = f w → u = w) ∧
      (∀ s : Finset (Fin 5), s.card = 2 → ∃ w ∈ W, f w = s) ∧
      (∀ u ∈ W, ∀ w ∈ W, (G.Adj u w ↔ Disjoint (f u) (f w)))
    (∀ S : Finset V, S ⊆ U → S.card ≤ 2 → ∃ w ∈ W, ¬ cov S w) →
    (rooted ∨ petersen) →
    ∀ (Y : Type) [Fintype Y] (H : SimpleGraph Y) (h : ℕ), minD H h →
      ∀ D : Finset (V × Y),
      (∀ z, ∃ t ∈ D, t = z ∨ (G.boxProd H).Adj t z) →
      4 * h ≤ D.card) := by
  classical
  have blockBound : (by
    classical
    exact
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (x : V),
      let cov := fun (S : Finset V) (w : V) => ∃ u ∈ S, u = w ∨ G.Adj u w
      let T := Finset.univ.filter fun u => u = x ∨ G.Adj x u
      let U := Finset.univ \ T
      let W := Finset.univ.filter fun w => ¬ cov T w
      let minD := fun {A : Type} (K : SimpleGraph A) (m : ℕ) =>
        IsLeast {n : ℕ | ∃ S : Finset A, S.card = n ∧
          ∀ z : A, ∃ t ∈ S, t = z ∨ K.Adj t z} m
      ∀ (C : Fin 3 → Finset V) (a : Fin 3 → V),
      let hit := fun (S : Finset V) (i : Fin 3) => ∃ w ∈ S, w ∈ C i
      let ask := fun S : Finset V =>
        Finset.univ.filter fun i : Fin 3 => hit S i ∨ ∀ w ∈ C i, cov S w
      let overloaded := fun S : Finset V => S.card < (ask S).card
      (∀ S : Finset V, S ⊆ U → S.card ≤ 2 → ∃ w ∈ W, ¬ cov S w) →
      (∀ i, a i ∈ C i ∧ C i ⊆ W) →
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
      (∀ u ∈ U, ¬ overloaded {u}) →
      (∀ S : Finset V, S ⊆ U → S.card = 2 → overloaded S →
        (∀ i j, hit S i → hit S j → i = j) ∧ (∀ i, a i ∉ S)) →
      ∀ (Y : Type) [Fintype Y] (H : SimpleGraph Y) (h : ℕ), minD H h →
        ∀ D : Finset (V × Y),
        (∀ z, ∃ t ∈ D, t = z ∨ (G.boxProd H).Adj t z) →
        h ≤ (D.filter fun t => t.1 ∈ T).card ∧
        3 * h ≤ (D.filter fun t => t.1 ∈ U).card ∧ 4 * h ≤ D.card) := by
    have projection : (by
      classical
      exact
        ∀ (V Y : Type) [Fintype V] [Fintype Y] (G : SimpleGraph V) (H : SimpleGraph Y)
          (U W : Finset V) (C : Fin 3 → Finset V) (a : Fin 3 → V) (X : Y → Finset V),
        let cov := fun (S : Finset V) (w : V) => ∃ u ∈ S, u = w ∨ G.Adj u w
        let hit := fun (S : Finset V) (i : Fin 3) => ∃ w ∈ S, w ∈ C i
        let ask := fun S : Finset V =>
          Finset.univ.filter fun i : Fin 3 => hit S i ∨ ∀ w ∈ C i, cov S w
        let overloaded := fun S : Finset V => S.card < (ask S).card
        W ⊆ U →
        (∀ S : Finset V, S ⊆ U → S.card ≤ 2 → ∃ w ∈ W, ¬ cov S w) →
        (∀ i, a i ∈ C i ∧ C i ⊆ W) →
        (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
        (∀ u ∈ U, ¬ overloaded {u}) →
        (∀ S : Finset V, S ⊆ U → S.card = 2 → overloaded S →
          (∀ i j, hit S i → hit S j → i = j) ∧ (∀ i, a i ∉ S)) →
        (∀ y, X y ⊆ U) →
        (∀ y, ∀ w ∈ W, cov (X y) w ∨ ∃ z, H.Adj y z ∧ w ∈ X z) →
        ∃ L : Y → Finset (Fin 3),
          (∀ y, (L y).card ≤ (X y).card) ∧
          (∀ y i, a i ∈ X y → i ∈ L y) ∧
          (∀ y i, ∃ z, (z = y ∨ H.Adj y z) ∧ i ∈ L z)) := by
      intro V Y _ _ G H U W C a X cov hit ask overloaded _ hmiss ha _ hsing htwo hsub hcover
      obtain ⟨F,hard,anchor,reg⟩ :
        ∃ F : Y → Finset (Fin 3),
              (∀ y, overloaded (X y) →
                (X y).card = 2 ∧ F y = ∅ ∧
                (∀ i j, hit (X y) i → hit (X y) j → i = j) ∧
                (∃ z, H.Adj y z ∧ (X z).Nonempty)) ∧
              (∀ y i, a i ∈ X y → ¬ overloaded (X y) ∧ i ∈ F y) ∧
              (∀ y, ¬ overloaded (X y) →
                ask (X y) ⊆ F y ∧ (F y).card ≤ (X y).card ∧
                ((X y).Nonempty → (F y).Nonempty) ∧
                ∀ i, i ∉ F y → ∃ z, H.Adj y z ∧
                  (i ∈ F z ∨ (overloaded (X z) ∧ hit (X z) i ∧ (F y).Nonempty))) := by
        have requested (S : Finset V) (i : Fin 3) (hi : hit S i) : i ∈ ask S := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi⟩
        have two (y : Y) (hy : overloaded (X y)) : (X y).card = 2 := by
          have hle : (ask (X y)).card ≤ 3 := by
            simpa using (Finset.card_le_univ (ask (X y)))
          change (X y).card < (ask (X y)).card at hy
          by_cases hz : (X y).card = 0
          · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (ask (X y)).card by omega)
            have he := Finset.card_eq_zero.mp hz
            dsimp only [ask] at hi
            rcases (Finset.mem_filter.mp hi).2 with hh|hh
            · obtain ⟨w,hw,_⟩ := hh
              simp [he] at hw
            · obtain ⟨v,hv,_⟩ := hh (a i) (ha i).1
              simp [he] at hv
          by_cases h1 : (X y).card = 1
          · obtain ⟨u,he⟩ := Finset.card_eq_one.mp h1
            have hmem : u ∈ U := hsub y (by simp [he])
            apply False.elim
            apply hsing u hmem
            rw [← he]
            exact hy
          omega
        let F : Y → Finset (Fin 3) := fun y =>
          if overloaded (X y) then ∅ else
          if ask (X y) = ∅ ∧ (X y).Nonempty then {0} else ask (X y)
        have reg (y : Y) (hy : ¬ overloaded (X y)) :
            ask (X y) ⊆ F y ∧ (F y).card ≤ (X y).card ∧ ((X y).Nonempty → (F y).Nonempty) := by
          dsimp only [F]
          rw [ite_eq_right hy]
          split
          · rename_i h
            refine ⟨?_, ?_, fun _ => Finset.singleton_nonempty _⟩
            · rw [h.1]
              exact Finset.empty_subset _
            · rw [Finset.card_singleton]
              exact Finset.card_pos.mpr h.2
          · rename_i h
            exact ⟨Finset.Subset.refl _, Nat.le_of_not_lt hy,
              fun hn => Finset.nonempty_iff_ne_empty.mpr (fun he => h ⟨he,hn⟩)⟩
        have anchor (y : Y) (i : Fin 3) (hi : a i ∈ X y) : ¬overloaded (X y) ∧ i ∈ F y := by
          have nr : ¬overloaded (X y) := fun ho => (htwo (X y) (hsub y) (two y ho) ho).2 i hi
          exact ⟨nr, (reg y nr).1 (requested _ i ⟨a i,hi,(ha i).1⟩)⟩
        refine ⟨F, ?_, anchor, ?_⟩
        · intro y hy
          have hc := two y hy
          obtain ⟨w,hw,hno⟩ := hmiss (X y) (hsub y) hc.le
          obtain ⟨z,hz,hwz⟩ := (hcover y w hw).resolve_left hno
          exact ⟨hc, by simp [F,hy], (htwo (X y) (hsub y) hc hy).1, z,hz,w,hwz⟩
        · intro y hy
          obtain ⟨hs,hc,hne⟩ := reg y hy
          refine ⟨hs,hc,hne,?_⟩
          intro i hi
          have miss : ¬∀ w ∈ C i, cov (X y) w := fun h =>
            hi (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩))
          by_cases hn : (X y).Nonempty
          · obtain ⟨w,hw⟩ := not_forall.mp miss
            have hwi : w ∈ C i := by
              by_contra h
              exact hw (fun h' => (h h').elim)
            have hwno : ¬cov (X y) w := fun hc => hw (fun _ => hc)
            obtain ⟨z,hz,hwz⟩ := (hcover y w ((ha i).2 hwi)).resolve_left hwno
            have hitz : hit (X z) i := ⟨w,hwz,hwi⟩
            refine ⟨z,hz,?_⟩
            by_cases ho : overloaded (X z)
            · exact Or.inr ⟨ho,hitz,hne hn⟩
            · exact Or.inl ((reg z ho).1 (requested _ i hitz))
          · have hl : ¬ cov (X y) (a i) := by
              rintro ⟨w,hw,_⟩
              exact hn ⟨w,hw⟩
            obtain ⟨z,hz,ha'⟩ := (hcover y (a i) ((ha i).2 (ha i).1)).resolve_left hl
            exact ⟨z,hz,Or.inl (anchor z i ha').2⟩
      let hot (y : Y) := overloaded (X y)
      let keep (y : Y) (i : Fin 3) := hit (X y) i ∧
        ∃ z, H.Adj y z ∧ i ∉ F z ∧ (F z).Nonempty
      have uniq (y : Y) (hy : hot y) (i j : Fin 3) (hi : keep y i) (hj : keep y j) : i = j :=
        (hard y hy).2.2.1 i j hi.1 hj.1
      have alt : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
      have avoid (y : Y) (hy : hot y) (j : Fin 3) : ∃ i, i ≠ j ∧ ¬ keep y i := by
        by_cases h : ∃ r, keep y r
        · obtain ⟨r,hr⟩ := h
          obtain ⟨i,hi,hir⟩ := alt j r
          exact ⟨i,hi,fun h' => hir (uniq y hy i r h' hr)⟩
        · obtain ⟨i,hi,_⟩ := alt j j
          exact ⟨i,hi,fun h' => h ⟨i,h'⟩⟩
      let served (o : Y → Fin 3) (y : Y) := ∃ z, H.Adj y z ∧
        (o y ∈ F z ∨ (hot z ∧ o y ≠ o z))
      have supply (o : Y → Fin 3) (y : Y) (hy : hot y) :
          ∃ i, ¬ keep y i ∧ ∃ z, H.Adj y z ∧ (i ∈ F z ∨ (hot z ∧ i ≠ o z)) := by
        obtain ⟨z,hz,hn⟩ := (hard y hy).2.2.2
        by_cases hz' : hot z
        · obtain ⟨i,hne,hk⟩ := avoid y hy (o z)
          exact ⟨i,hk,z,hz,Or.inr ⟨hz',hne⟩⟩
        obtain ⟨i,hi⟩ := (reg z hz').2.2.1 hn
        by_cases hk : keep y i
        · obtain ⟨w,hw,hm,j,hj⟩ := hk.2
          have hjk : ¬keep y j := by
            intro hh
            exact hm ((uniq y hy j i hh hk) ▸ hj)
          exact ⟨j,hjk,w,hw,Or.inl hj⟩
        · exact ⟨i,hk,z,hz,Or.inl hi⟩
      -- Repair an unsupported omission. No other hot neighbor can be relying on it.
      have assign (B : Finset Y) :
          ∃ o : Y → Fin 3, (∀ y, hot y → ¬ keep y (o y)) ∧
            ∀ y ∈ B, hot y → served o y := by
        induction B using Finset.induction_on with
        | empty =>
          have hh (y : Y) : ∃ i, hot y → ¬keep y i := by
            by_cases hy : hot y
            · obtain ⟨i,_,hi⟩ := avoid y hy 0
              exact ⟨i,fun _ => hi⟩
            · exact ⟨0,fun h => (hy h).elim⟩
          exact ⟨fun y => (hh y).choose,fun y => (hh y).choose_spec,by simp⟩
        | @insert y B hB ih =>
          obtain ⟨o,ho,hserved⟩ := ih
          by_cases h : hot y → served o y
          · refine ⟨o,ho,?_⟩
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl|hw
            · exact h
            · exact hserved w hw
          have hy : hot y := by
            by_contra hn
            exact h (fun hh => (hn hh).elim)
          obtain ⟨i,hi,z,hz,hiz⟩ := supply o y hy
          let o' (w : Y) := if w = y then i else o w
          have same (w : Y) (hw : w ≠ y) : o' w = o w := by simp [o',hw]
          have newval : o' y = i := by simp [o']
          refine ⟨o', ?_, ?_⟩
          · intro w hw
            by_cases he : w = y
            · subst w
              rw [newval]
              exact hi
            · rw [same w he]
              exact ho w hw
          · intro w hw hwh
            rcases Finset.mem_insert.mp hw with he|hw
            · subst w
              have hzy : z ≠ y := by
                rintro rfl
                exact H.loopless.irrefl _ hz
              refine ⟨z,hz,?_⟩
              rw [newval,same z hzy]
              exact hiz
            have hwy : w ≠ y := fun he => hB (he ▸ hw)
            obtain ⟨v,hv,hvc⟩ := hserved w hw hwh
            refine ⟨v,hv,?_⟩
            rw [same w hwy]
            rcases hvc with hvc|⟨hh,hd⟩
            · exact Or.inl hvc
            · have hvy : v ≠ y := by
                rintro rfl
                exact h (fun _ => ⟨w,H.symm.symm _ _ hv,Or.inr ⟨hwh,Ne.symm hd⟩⟩)
              rw [same v hvy]
              exact Or.inr ⟨hh,hd⟩
      obtain ⟨o,ho,hs⟩ := assign Finset.univ
      let L (y : Y) := if hot y then Finset.univ.erase (o y) else F y
      have extend (y : Y) : F y ⊆ L y := by
        by_cases hy : hot y
        · rw [(hard y hy).2.1]
          exact Finset.empty_subset _
        · simp [L,hy]
      have kept (y : Y) (hy : hot y) (i : Fin 3) (hi : i ≠ o y) : i ∈ L y := by
        simp [L,hy,hi]
      refine ⟨L, ?_, fun y i hi => extend y (anchor y i hi).2, ?_⟩
      · intro y
        by_cases hy : hot y
        · simp [L,hy,Finset.card_erase_of_mem,(hard y hy).1]
        · simpa only [L,ite_eq_right hy] using (reg y hy).2.1
      · intro y i
        by_cases hy : hot y
        · by_cases he : i = o y
          · subst i
            obtain ⟨z,hz,hi⟩ := hs y (Finset.mem_univ y) hy
            refine ⟨z,Or.inr hz,?_⟩
            rcases hi with hf|⟨hh,hd⟩
            · exact extend z hf
            · exact kept z hh _ hd
          · exact ⟨y,Or.inl rfl,kept y hy i he⟩
        · by_cases he : i ∈ F y
          · exact ⟨y,Or.inl rfl,extend y he⟩
          obtain ⟨z,hz,hi⟩ := (reg y hy).2.2.2 i he
          refine ⟨z,Or.inr hz,?_⟩
          rcases hi with hf|⟨hh,hit',hne⟩
          · exact extend z hf
          · apply kept z hh i
            intro heq
            apply ho z hh
            rw [← heq]
            exact ⟨hit',y,H.symm.symm _ _ hz,he,hne⟩

    intro V _ G x cov T U W minD C a hit ask overloaded hmiss ha hd hsing htwo Y _ H h hmin D hdom
    let DT := D.filter fun t => t.1 ∈ T
    let DU := D.filter fun t => t.1 ∈ U
    have xt : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩
    have small : h ≤ DT.card := by
      suffices h ≤ (DT.image Prod.snd).card from this.trans Finset.card_image_le
      refine hmin.2 ⟨DT.image Prod.snd,rfl,?_⟩
      intro y
      obtain ⟨⟨v,z⟩,hD,hc⟩ := hdom (x,y)
      have hpair : v ∈ T ∧ (z = y ∨ H.Adj z y) := by
        change (v,z) = (x,y) ∨ (G.Adj v x ∧ z = y ∨ H.Adj z y ∧ v = x) at hc
        rcases hc with he|⟨hv,hz⟩|⟨hz,hv⟩
        · cases he
          exact ⟨xt,Or.inl rfl⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (G.symm.symm _ _ hv)⟩,Or.inl hz⟩
        · exact ⟨hv.symm ▸ xt,Or.inr hz⟩
      exact ⟨z,Finset.mem_image.mpr ⟨(v,z),Finset.mem_filter.mpr ⟨hD,hpair.1⟩,rfl⟩,hpair.2⟩
    have outside (w : V) (hw : w ∈ W) (v : V) (hv : v = w ∨ G.Adj v w) : v ∈ U := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro ht
      exact (Finset.mem_filter.mp hw).2 ⟨v,ht,hv⟩
    have hWU : W ⊆ U := fun w hw => outside w hw w (Or.inl rfl)
    let X (y : Y) := (DU.filter fun t => t.2 = y).image Prod.fst
    have xin (v : V) (z : Y) (hdv : (v,z) ∈ D) (hv : v ∈ U) : v ∈ X z := by
      exact Finset.mem_image.mpr ⟨(v,z),Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hdv,hv⟩,rfl⟩,rfl⟩
    have sub (y : Y) : X y ⊆ U := by
      intro v hv
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have cover (y : Y) (w : V) (hw : w ∈ W) :
        cov (X y) w ∨ ∃ z, H.Adj y z ∧ w ∈ X z := by
      obtain ⟨⟨v,z⟩,hD,hc⟩ := hdom (w,y)
      change (v,z) = (w,y) ∨ (G.Adj v w ∧ z = y ∨ H.Adj z y ∧ v = w) at hc
      rcases hc with he|⟨hv,hz⟩|⟨hz,hv⟩
      · cases he
        exact Or.inl ⟨_,xin _ _ hD (hWU hw),Or.inl rfl⟩
      · subst z
        exact Or.inl ⟨v,xin v y hD (outside w hw v (Or.inr hv)),Or.inr hv⟩
      · subst v
        exact Or.inr ⟨z,H.symm.symm _ _ hz,xin w z hD (hWU hw)⟩
    obtain ⟨L,hcap,_,hlabel⟩ :=
      projection V Y G H U W C a X hWU hmiss ha hd hsing htwo sub cover
    have col (i : Fin 3) : h ≤ (Finset.univ.filter fun y => i ∈ L y).card := by
      refine hmin.2 ⟨Finset.univ.filter fun y => i ∈ L y,rfl,?_⟩
      intro y
      obtain ⟨z,hz,hi⟩ := hlabel y i
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
        hz.imp_right (fun hzy => H.symm.symm _ _ hzy)⟩
    have big : 3 * h ≤ DU.card := by
      calc
        3 * h = ∑ _i : Fin 3, h := by simp
        _ ≤ ∑ i : Fin 3, (Finset.univ.filter fun y => i ∈ L y).card :=
          Finset.sum_le_sum fun i _ => col i
        _ = ∑ y : Y, (L y).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          have he : (Finset.univ.filter fun i => i ∈ L y) = L y := by ext; simp
          rw [← Finset.card_filter,he]
        _ ≤ ∑ y : Y, (DU.filter fun t => t.2 = y).card :=
          Finset.sum_le_sum fun y _ => (hcap y).trans Finset.card_image_le
        _ = DU.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := DU)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have total : DT.card + DU.card = D.card := by
      simpa [DT,DU,U] using (Finset.card_filter_add_card_filter_not (s := D) (fun t => t.1 ∈ T))
    exact ⟨small,big,by omega⟩
  intro V _ G x cov T U W minD petals rooted petersen hmiss cases0 Y _ H h hmin D hdom
  have third : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  have hWU : W ⊆ U := by
    intro w hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ht =>
      (Finset.mem_filter.mp hw).2 ⟨w,ht,Or.inl rfl⟩⟩
  have roots : rooted := by
    rcases cases0 with hr|hp
    · exact hr
    obtain ⟨f,sz,inj,sur,adj⟩ := hp
    let pair : Fin 3 → Finset (Fin 5) := fun i =>
      if i = 0 then {2,3} else if i = 1 then {2,4} else {3,4}
    let near (s : Finset (Fin 5)) (i : Fin 3) := s = pair i ∨ Disjoint s (pair i)
    let privateTo (s : Finset (Fin 5)) (i : Fin 3) :=
      near s i ∧ ∀ j, near s j → j = i
    have sizes : ∀ i, (pair i).card = 2 := by unfold pair; decide
    have separated : ∀ i j, i ≠ j → ¬ near (pair i) j := by unfold near pair; decide
    have table : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
        ∀ b c : Fin 5, b ≠ c →
          privateTo {b,c} i ∨ privateTo {b,c} j ∨ near {b,c} k := by
      unfold privateTo near pair
      decide
    have pick (i : Fin 3) : ∃ w ∈ W, f w = pair i := sur _ (sizes i)
    let a (i : Fin 3) := (pick i).choose
    have ha (i : Fin 3) : a i ∈ W := (pick i).choose_spec.1
    have fa (i : Fin 3) : f (a i) = pair i := (pick i).choose_spec.2
    have trans (w : V) (hw : w ∈ W) (i : Fin 3) :
        (w = a i ∨ G.Adj w (a i)) ↔ near (f w) i := by
      unfold near
      rw [← fa i,adj w hw (a i) (ha i)]
      exact or_congr ⟨congrArg f,inj w hw (a i) (ha i)⟩ Iff.rfl
    have mem (w : V) (hw : w ∈ W) (i : Fin 3) (hi : privateTo (f w) i) :
        w ∈ petals a i :=
      Finset.mem_filter.mpr ⟨hw,(trans w hw i).mpr hi.1,
        fun j hj => hi.2 j ((trans w hw j).mp hj)⟩
    refine ⟨a,ha,?_,?_⟩
    · intro i j hij
      have hn : ¬ (a i = a j ∨ G.Adj (a i) (a j)) := by
        rw [trans (a i) (ha i) j,fa i]
        exact separated i j hij
      exact ⟨fun he => hn (Or.inl he), fun he => hn (Or.inr he)⟩
    · intro u hu i j ci cj
      by_contra hij
      obtain ⟨k,hki,hkj⟩ := third i j
      have hs : ({u,a k} : Finset V) ⊆ U :=
        Finset.insert_subset hu (Finset.singleton_subset_iff.mpr (hWU (ha k)))
      have hc : ({u,a k} : Finset V).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      obtain ⟨w,hw,hno⟩ := hmiss _ hs hc
      have impossible (c : cov {u} w) : False := by
        obtain ⟨v,hv,hv'⟩ := c
        exact hno ⟨v,Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hv)),hv'⟩
      obtain ⟨b,c,hbc,he⟩ := Finset.card_eq_two.mp (sz w hw)
      have hv := table i j k hij hki hkj b c hbc
      rw [← he] at hv
      rcases hv with hi|hj|hk
      · exact impossible (ci w (mem w hw i hi))
      · exact impossible (cj w (mem w hw j hj))
      · apply hno
        exact ⟨a k,by simp,((trans w hw k).mpr hk).imp Eq.symm (G.symm.symm _ _)⟩
  obtain ⟨a,ha,sep,unique⟩ := roots
  let C := petals a
  have anchor (i : Fin 3) : a i ∈ C i ∧ C i ⊆ W := by
    refine ⟨Finset.mem_filter.mpr ⟨ha i,Or.inl rfl,?_⟩, Finset.filter_subset _ _⟩
    intro j hj
    by_contra hji
    exact hj.elim (sep i j (Ne.symm hji)).1 (sep i j (Ne.symm hji)).2
  have pin (w : V) (i j : Fin 3) (hi : w ∈ C i) (hj : w = a j ∨ G.Adj w (a j)) : j = i :=
    (Finset.mem_filter.mp hi).2.2 j hj
  have dis (i j : Fin 3) (hij : i ≠ j) : Disjoint (C i) (C j) :=
    Finset.disjoint_left.mpr fun w hi hj => hij (pin w j i hj (Finset.mem_filter.mp hi).2.1)
  let hit (S : Finset V) (i : Fin 3) := ∃ w ∈ S, w ∈ C i
  let req (S : Finset V) (i : Fin 3) := hit S i ∨ ∀ w ∈ C i, cov S w
  let ask (S : Finset V) := Finset.univ.filter (req S)
  let isOverBudget (S : Finset V) := S.card < (ask S).card
  have sees (u : V) (i : Fin 3) (hi : req {u} i) : u = a i ∨ G.Adj u (a i) := by
    rcases hi with ⟨w,hw,hc⟩|hc
    · rw [Finset.mem_singleton.mp hw] at hc
      exact (Finset.mem_filter.mp hc).2.1
    · obtain ⟨w,hw,hv⟩ := hc _ (anchor i).1
      rwa [Finset.mem_singleton.mp hw] at hv
  have single (u : V) (hu : u ∈ U) (i j : Fin 3) (hi : req {u} i) (hj : req {u} j) :
      i = j := by
    have vi := sees u i hi
    have vj := sees u j hj
    rcases hi with ⟨w,hw,hc⟩|ci
    · rw [Finset.mem_singleton.mp hw] at hc
      exact (pin u i j hc vj).symm
    rcases hj with ⟨w,hw,hc⟩|cj
    · rw [Finset.mem_singleton.mp hw] at hc
      exact pin u j i hc vi
    exact unique u hu i j ci cj
  have hsing (u : V) (hu : u ∈ U) : ¬isOverBudget {u} := by
    have hle : (ask {u}).card ≤ 1 := Finset.card_le_one.mpr
      fun i hi j hj => single u hu i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact Nat.not_lt.mpr (by simpa using hle : (ask {u}).card ≤ ({u} : Finset V).card)
  have htwo (S : Finset V) (hS : S ⊆ U) (hs : S.card = 2) (ho : isOverBudget S) :
      (∀ i j, hit S i → hit S j → i = j) ∧ (∀ i, a i ∉ S) := by
    have requestsAllLabels (i : Fin 3) : req S i := by
      have he : ask S = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle := Finset.card_le_univ (ask S)
        change S.card < (ask S).card at ho
        rw [Fintype.card_fin] at hle ⊢
        omega
      have hi : i ∈ ask S := he.symm ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    constructor
    · rintro i j ⟨u,hu,hi⟩ ⟨v,hv,hj⟩
      by_contra hij
      have huv : u ≠ v := by
        rintro rfl
        exact Finset.disjoint_left.mp (dis i j hij) hi hj
      have he : ({u,v} : Finset V) = S := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) (by simp [hs,huv])
      obtain ⟨k,hki,hkj⟩ := third i j
      have hk := requestsAllLabels k
      rw [← he] at hk
      rcases hk with ⟨w,hw,hc⟩|hc
      · rcases Finset.mem_insert.mp hw with rfl|hw
        · exact Finset.disjoint_left.mp (dis k i hki) hc hi
        · rw [Finset.mem_singleton.mp hw] at hc
          exact Finset.disjoint_left.mp (dis k j hkj) hc hj
      · obtain ⟨w,hw,hw'⟩ := hc (a k) (anchor k).1
        rcases Finset.mem_insert.mp hw with rfl|hw
        · exact hki (pin _ i k hi hw')
        · rw [Finset.mem_singleton.mp hw] at hw'
          exact hkj (pin _ j k hj hw')
    · intro i hai
      have pick : ∃ v, v ∈ S ∧ S = {a i,v} := by
        obtain ⟨u,v,_,he⟩ := Finset.card_eq_two.mp hs
        rw [he] at hai ⊢
        rcases Finset.mem_insert.mp hai with hu|hv
        · exact ⟨v,by simp,by rw [hu]⟩
        · exact ⟨u,by simp,by rw [Finset.mem_singleton.mp hv,Finset.pair_comm]⟩
      obtain ⟨v,hv,he⟩ := pick
      have other (j : Fin 3) (hji : j ≠ i) : req {v} j := by
        have hj := requestsAllLabels j
        rw [he] at hj
        rcases hj with ⟨w,hw,hc⟩|hc
        · rcases Finset.mem_insert.mp hw with hw|hw
          · rw [hw] at hc
            exact (Finset.disjoint_left.mp (dis j i hji) hc (anchor i).1).elim
          · exact Or.inl ⟨w,hw,hc⟩
        · right
          intro w hw
          obtain ⟨t,ht,htw⟩ := hc w hw
          rcases Finset.mem_insert.mp ht with ht|ht
          · rw [ht] at htw
            exact ((Ne.symm hji) (pin w j i hw (htw.imp Eq.symm (G.symm.symm _ _)))).elim
          · exact ⟨t,ht,htw⟩
      obtain ⟨j,hji,_⟩ := third i i
      obtain ⟨k,hki,hkj⟩ := third i j
      exact hkj (single v (hS hv) k j (other k hki) (other j hji))
  exact (blockBound V G x C a hmiss anchor dis hsing htwo Y H h hmin D hdom).2.2
