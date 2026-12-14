import Mathlib

theorem Conjectures.Vizing.FourfoldBoundFromDisjointBlockBudgets : (by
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
  classical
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
