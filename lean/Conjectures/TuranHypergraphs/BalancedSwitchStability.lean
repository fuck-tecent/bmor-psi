import Mathlib

theorem Conjectures.TuranHypergraphs.BalancedSwitchStability : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Fail : Block → Block → Fam → Fam → Prop := fun A B H X => Legal A B H X ∧ X.card < H.card
    let Core : Block → Block → Fam → Fam → Prop := fun A B H X => Fail A B H X ∧ ∀ D E J Y, Fail D E J Y → H.card ≤ J.card
    let Degree : Fam → V → ℕ := fun H a => (H.filter (fun h => a ∈ h)).card
    let Enter : Block → Fam → V → V → Fam := fun A X a b => X.filter (fun x => b ∈ x ∧ x.erase b ⊆ A.erase a)
    let Exchange : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ a ∈ A, ∀ b ∈ B, Degree H a + Degree H b + (Enter A X a b).card + (Enter B X b a).card ≤ 2*(n-1).choose 2
    (∀ A B H X, Core A B H X → Exchange A B H X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Fail Core Degree Enter Exchange
  let Cost := 2 * n.choose 3
  have defect : ∀ A B C, Part A B → Cover C → let H := Base A B \ C
      let X := C \ Base A B
      Legal A B H X ∧ Pack A B H X = C ∧ C.card + H.card = Cost + X.card := by
    intro A B C hp hc H X
    have he : Pack A B H X = C := by
      ext e
      dsimp only [Pack, H, X]
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
      tauto
    have hs : Split A B H X := by
      refine ⟨hp, Finset.sdiff_subset, ?_⟩
      intro e h
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨hc.1 h1, h2⟩
    refine ⟨⟨hs, by rw [he]; exact hc⟩, he, ?_⟩
    obtain ⟨hd, _, ha, hb⟩ := hp
    have hdis : Disjoint (A.powersetCard 3) (B.powersetCard 3) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he hf
      obtain ⟨hA, hcard⟩ := Finset.mem_powersetCard.mp he
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
      exact Finset.disjoint_left.mp hd (hA hv) ((Finset.mem_powersetCard.mp hf).1 hv)
    have hcost : (Base A B).card = Cost := by
      dsimp only [Base, Cost]
      rw [Finset.card_union_of_disjoint hdis, Finset.card_powersetCard, Finset.card_powersetCard,
        ha, hb, two_mul]
    have h1 := Finset.card_sdiff_add_card_inter (Base A B) C
    have h2 := Finset.card_sdiff_add_card_inter C (Base A B)
    rw [Finset.inter_comm] at h2
    dsimp only [H, X]
    omega
  let Swap : Block → V → V → Block := fun A a b => insert b (A.erase a)
  have gain : ∀ A B H X, Split A B H X → ∀ a ∈ A, ∀ b ∈ B, let D := Swap A a b
      let E := Swap B b a
      Part D E ∧ (Base D E \ Pack A B H X).card + Degree H a + Degree H b +
        (Enter A X a b).card + (Enter B X b a).card = H.card + 2*(n-1).choose 2 := by
    intro A B H X hS a ha b hb D E
    obtain ⟨⟨hd, hu, ca, cb⟩, hH, hX⟩ := hS
    have hba := Finset.disjoint_left.mp hd.symm hb
    have hab := Finset.disjoint_left.mp hd ha
    have hne : a ≠ b := by rintro rfl; exact hab hb
    have np : 0 < n := by rw [← ca]; exact Finset.card_pos.mpr ⟨a, ha⟩
    have pd : Disjoint D E := by
      refine Finset.disjoint_left.mpr ?_
      intro v hD hE
      rcases Finset.mem_insert.mp hD with rfl | hD
      · rcases Finset.mem_insert.mp hE with h | h
        · exact hne h.symm
        · exact Finset.notMem_erase _ _ h
      · rcases Finset.mem_insert.mp hE with rfl | h
        · exact Finset.notMem_erase _ _ hD
        · exact Finset.disjoint_left.mp hd (Finset.mem_erase.mp hD).2 (Finset.mem_erase.mp h).2
    have cd : D.card = n := by
      dsimp only [D, Swap]
      rw [Finset.card_insert_of_notMem (fun h => hba (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem ha, ca]
      omega
    have ce : E.card = n := by
      dsimp only [E, Swap]
      rw [Finset.card_insert_of_notMem (fun h => hab (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem hb, cb]
      omega
    have pde : Part D E := by
      refine ⟨pd, ?_, cd, ce⟩
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint pd, cd, ce, Finset.card_univ]
      change Fintype.card (Fin (2*n)) ≤ n + n
      rw [Fintype.card_fin]; omega
    refine ⟨pde, ?_⟩
    let T := Base (A.erase a) (B.erase b)
    have td : Disjoint (A.erase a) (B.erase b) :=
      Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hd
    have sep : ∀ C F : Block, Disjoint C F →
        Disjoint (C.powersetCard 3) (F.powersetCard 3) := by
      intro C F h
      refine Finset.disjoint_left.mpr ?_
      intro x hc hf
      obtain ⟨xc, xc3⟩ := Finset.mem_powersetCard.mp hc
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < x.card by omega)
      exact Finset.disjoint_left.mp h (xc hv) ((Finset.mem_powersetCard.mp hf).1 hv)
    have cT : T.card = 2 * (n-1).choose 3 := by
      dsimp only [T, Base]
      rw [Finset.card_union_of_disjoint (sep _ _ td), Finset.card_powersetCard,
        Finset.card_powersetCard, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb,
        ca, cb, two_mul]
    have cDE : (Base D E).card = 2 * n.choose 3 := by
      dsimp only [Base]
      rw [Finset.card_union_of_disjoint (sep _ _ pd), Finset.card_powersetCard,
        Finset.card_powersetCard, cd, ce, two_mul]
    have tOld : T ⊆ Base A B :=
      Finset.union_subset_union (Finset.powersetCard_mono (Finset.erase_subset _ _))
        (Finset.powersetCard_mono (Finset.erase_subset _ _))
    have tNew : T ⊆ Base D E :=
      Finset.union_subset_union (Finset.powersetCard_mono (Finset.subset_insert _ _))
        (Finset.powersetCard_mono (Finset.subset_insert _ _))
    have no : ∀ e ∈ T, a ∉ e ∧ b ∉ e := by
      intro e he
      rcases Finset.mem_union.mp he with h | h
      · have hsub := (Finset.mem_powersetCard.mp h).1
        exact ⟨fun h' => Finset.notMem_erase _ _ (hsub h'),
          fun h' => hba (Finset.mem_erase.mp (hsub h')).2⟩
      · have hsub := (Finset.mem_powersetCard.mp h).1
        exact ⟨fun h' => hab (Finset.mem_erase.mp (hsub h')).2,
          fun h' => Finset.notMem_erase _ _ (hsub h')⟩
    have both : ∀ e ∈ Base A B, a ∈ e → b ∉ e := by
      intro e he hea heb
      rcases Finset.mem_union.mp he with h | h
      · exact hba ((Finset.mem_powersetCard.mp h).1 heb)
      · exact hab ((Finset.mem_powersetCard.mp h).1 hea)
    have hcH : (T ∩ H).card + Degree H a + Degree H b = H.card := by
      have eq : H = (T ∩ H) ∪ H.filter (fun h => a ∈ h) ∪ H.filter (fun h => b ∈ h) := by
        ext e
        rw [Finset.mem_union, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
        constructor
        · intro he
          by_cases h1 : a ∈ e
          · exact .inl (.inr ⟨he, h1⟩)
          by_cases h2 : b ∈ e
          · exact .inr ⟨he, h2⟩
          refine .inl (.inl ⟨?_, he⟩)
          rcases Finset.mem_union.mp (hH he) with h | h
          · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp h
            exact Finset.mem_union.mpr (.inl (Finset.mem_powersetCard.mpr
              ⟨fun v hv => Finset.mem_erase.mpr ⟨by rintro rfl; exact h1 hv, hsub hv⟩, hcard⟩))
          · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp h
            exact Finset.mem_union.mpr (.inr (Finset.mem_powersetCard.mpr
              ⟨fun v hv => Finset.mem_erase.mpr ⟨by rintro rfl; exact h2 hv, hsub hv⟩, hcard⟩))
        · tauto
      have d1 : Disjoint (T ∩ H) (H.filter fun h => a ∈ h) := by
        refine Finset.disjoint_left.mpr ?_
        intro e he h
        exact (no e (Finset.mem_inter.mp he).1).1 (Finset.mem_filter.mp h).2
      have d2 : Disjoint ((T ∩ H) ∪ H.filter (fun h => a ∈ h)) (H.filter fun h => b ∈ h) := by
        refine Finset.disjoint_left.mpr ?_
        intro e he h
        have hb' := (Finset.mem_filter.mp h).2
        rcases Finset.mem_union.mp he with hi | hi
        · exact (no e (Finset.mem_inter.mp hi).1).2 hb'
        · obtain ⟨hm, ha'⟩ := Finset.mem_filter.mp hi
          exact both e (hH hm) ha' hb'
      dsimp only [Degree]
      rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2, ← eq]
    have keep : ∀ (C F : Block) (u v : V) (e : Block), Disjoint C F → v ∈ F →
        e ∈ Base C F → e ∈ (Swap C u v).powersetCard 3 →
        e ∈ (C.erase u).powersetCard 3 := by
      intro C F u v e d hv he hs
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      refine Finset.mem_powersetCard.mpr ⟨?_, hcard⟩
      rcases Finset.mem_union.mp he with h | h
      · intro w hw
        rcases Finset.mem_insert.mp (hsub hw) with rfl | hw'
        · exact False.elim (Finset.disjoint_left.mp d ((Finset.mem_powersetCard.mp h).1 hw) hv)
        · exact hw'
      · have h1 : e ⊆ ({v} : Block) := by
          intro w hw
          rcases Finset.mem_insert.mp (hsub hw) with rfl | hw'
          · exact Finset.mem_singleton_self _
          · exact False.elim (Finset.disjoint_left.mp d (Finset.mem_erase.mp hw').2
              ((Finset.mem_powersetCard.mp h).1 hw))
        have hh := Finset.card_le_card h1
        rw [Finset.card_singleton] at hh
        omega
    have oldrev : Base A B = Base B A := Finset.union_comm _ _
    have enter : ∀ (C : Block) (u v : V), C.powersetCard 3 ⊆ Base A B →
        Enter C X u v = (Swap C u v).powersetCard 3 ∩ X := by
      intro C u v hC
      ext e
      constructor
      · intro h
        obtain ⟨he, _, hsub⟩ := Finset.mem_filter.mp h
        have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (hX he)).1).2
        refine Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hc⟩, he⟩
        intro w hw
        by_cases hwv : w = v
        · exact Finset.mem_insert.mpr (.inl hwv)
        · exact Finset.mem_insert.mpr (.inr (hsub (Finset.mem_erase.mpr ⟨hwv, hw⟩)))
      · intro h
        obtain ⟨hpow, hx⟩ := Finset.mem_inter.mp h
        obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hpow
        have her : e.erase v ⊆ C.erase u := by
          intro w hw
          obtain ⟨hne', he⟩ := Finset.mem_erase.mp hw
          exact (Finset.mem_insert.mp (hsub he)).resolve_left hne'
        refine Finset.mem_filter.mpr ⟨hx, ?_, her⟩
        by_contra hv
        have hno := (Finset.mem_sdiff.mp (hX hx)).2
        rw [Finset.erase_eq_of_notMem hv] at her
        exact hno (hC (Finset.mem_powersetCard.mpr ⟨her.trans (Finset.erase_subset _ _), hc⟩))
    have ea : Enter A X a b = D.powersetCard 3 ∩ X := enter A a b Finset.subset_union_left
    have eb : Enter B X b a = E.powersetCard 3 ∩ X := enter B b a Finset.subset_union_right
    have eq : Base D E ∩ Pack A B H X = (T \ H) ∪ ((D.powersetCard 3 ∩ X) ∪
        (E.powersetCard 3 ∩ X)) := by
      ext e
      constructor
      · intro h
        obtain ⟨hnew, hp⟩ := Finset.mem_inter.mp h
        rcases Finset.mem_union.mp hp with ho | hx
        · obtain ⟨hold, nh⟩ := Finset.mem_sdiff.mp ho
          refine Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨?_, nh⟩))
          rcases Finset.mem_union.mp hnew with hd' | he'
          · exact Finset.mem_union.mpr (.inl (keep A B a b e hd hb hold hd'))
          · rw [oldrev] at hold
            exact Finset.mem_union.mpr (.inr (keep B A b a e hd.symm ha hold he'))
        · refine Finset.mem_union.mpr (.inr (Finset.mem_union.mpr ?_))
          rcases Finset.mem_union.mp hnew with hd' | he'
          · exact .inl (Finset.mem_inter.mpr ⟨hd', hx⟩)
          · exact .inr (Finset.mem_inter.mpr ⟨he', hx⟩)
      · intro h
        rcases Finset.mem_union.mp h with ht | he
        · obtain ⟨ht', nh⟩ := Finset.mem_sdiff.mp ht
          exact Finset.mem_inter.mpr ⟨tNew ht', Finset.mem_union.mpr
            (.inl (Finset.mem_sdiff.mpr ⟨tOld ht', nh⟩))⟩
        · rcases Finset.mem_union.mp he with he' | he'
          · obtain ⟨hD, hx⟩ := Finset.mem_inter.mp he'
            exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (.inl hD), Finset.mem_union.mpr (.inr hx)⟩
          · obtain ⟨hE, hx⟩ := Finset.mem_inter.mp he'
            exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (.inr hE), Finset.mem_union.mpr (.inr hx)⟩
    have d1 : Disjoint (D.powersetCard 3 ∩ X) (E.powersetCard 3 ∩ X) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (sep _ _ pd)
    have d2 : Disjoint (T \ H) ((D.powersetCard 3 ∩ X) ∪ (E.powersetCard 3 ∩ X)) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he he'
      have hx : e ∈ X := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right he'
      exact (Finset.mem_sdiff.mp (hX hx)).2 (tOld (Finset.mem_sdiff.mp he).1)
    have hnet := Finset.card_sdiff_add_card_inter (Base D E) (Pack A B H X)
    rw [eq, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
        cDE, ← ea, ← eb] at hnet
    have htotal := Finset.card_sdiff_add_card_inter T H
    have hpas : n.choose 3 = (n-1).choose 2 + (n-1).choose 3 := by
      have h := Nat.choose_succ_succ (n-1) 2
      rw [show (n-1).succ = n by omega] at h
      exact h
    omega
  intro A B H X hcore a ha b hb
  obtain ⟨⟨⟨hs, hc⟩, hlt⟩, hmin⟩ := hcore
  have hsub := hs.2.1
  have hn : Disjoint (Base A B \ H) X := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hx
    exact (Finset.mem_sdiff.mp (hs.2.2 hx)).2 (Finset.mem_sdiff.mp he).1
  have cost : (Base A B).card = Cost := by
    obtain ⟨hd, _, cA, cB⟩ := hs.1
    have hs' : Disjoint (A.powersetCard 3) (B.powersetCard 3) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he hf
      obtain ⟨hA, hcard⟩ := Finset.mem_powersetCard.mp he
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
      exact Finset.disjoint_left.mp hd (hA hv) ((Finset.mem_powersetCard.mp hf).1 hv)
    dsimp only [Base, Cost]
    rw [Finset.card_union_of_disjoint hs', Finset.card_powersetCard, Finset.card_powersetCard,
      cA, cB, two_mul]
  have hsmall : (Pack A B H X).card < Cost := by
    dsimp only [Pack]
    rw [Finset.card_union_of_disjoint hn]
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨hp, heq⟩ := gain A B H X hs a ha b hb
  obtain ⟨hl, -, hpay⟩ := defect _ _ _ hp hc
  have hmin' := hmin _ _ _ _ ⟨hl, by omega⟩
  omega
