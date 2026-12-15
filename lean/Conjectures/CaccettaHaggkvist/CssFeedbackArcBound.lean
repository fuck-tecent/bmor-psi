import Mathlib

theorem Conjectures.CaccettaHaggkvist.CssFeedbackArcBound : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
    let NonEdges : Rel → ℕ := fun A => (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
    let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F => F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
    (∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
      ∃ F : Finset (V × V), FeedbackSet A F ∧ 2 * F.card ≤ NonEdges A)) := by
  classical
  intro V _ _ Rel Walk Cycle Arcs NonEdges Acyclic FeedbackSet A hloop h2 h3
  have hno2 : ∀ u v : V, A u v → ¬ A v u := by
    intro u v huv hvu
    have hne : u ≠ v := fun heq => hloop u (heq ▸ huv)
    apply h2
    refine ⟨fun i => if i.val = 0 then u else v, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · simpa using huv
      · simpa using hvu
  have hno3 : ∀ u v w : V, A u v → A v w → ¬ A w u := by
    intro u v w huv hvw hwu
    have hne1 : u ≠ v := fun h => hloop u (h ▸ huv)
    have hne2 : v ≠ w := fun h => hloop v (h ▸ hvw)
    have hne3 : w ≠ u := fun h => hloop w (h ▸ hwu)
    apply h3
    refine ⟨fun i => if i.val = 0 then u else if i.val = 1 then v else w, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · simpa using huv
      · simpa using hvw
      · simpa using hwu
  let NonEdgesSet : Finset V → Finset (V × V) := fun S =>
    Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  have hInd : ∀ (n : ℕ) (S : Finset V), S.card ≤ n →
      ∃ F : Finset (V × V),
        (∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        (∀ v ∈ S, ∀ m, 0 < m → ¬ (∃ f : ℕ → V, f 0 = v ∧ f m = v ∧
          ∀ i < m, f i ∈ S ∧ f (i + 1) ∈ S ∧ A (f i) (f (i + 1)) ∧ (f i, f (i + 1)) ∉ F)) ∧
        2 * F.card ≤ (NonEdgesSet S).card := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hEmp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
      subst hEmp
      refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, fun _ hv => (Finset.notMem_empty _ hv).elim, by simp⟩
    | succ n ih =>
      intro S hS
      by_cases hEmp : S = ∅
      · subst hEmp
        refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, fun _ hv => (Finset.notMem_empty _ hv).elim, by simp⟩
      · have hSNe : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmp
        let StartPairs : V → Finset (V × V) := fun v =>
          Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A v p.1 ∧ A p.1 p.2 ∧ ¬ A v p.2)
        let MidPairs : V → Finset (V × V) := fun v =>
          Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 v ∧ A v p.2 ∧ ¬ A p.1 p.2)
        have hSt1 : ∀ v : V, (StartPairs v).card =
            ∑ x ∈ S, ∑ y ∈ S, if A v x ∧ A x y ∧ ¬ A v y then (1 : ℕ) else 0 := by
          intro v
          dsimp only [StartPairs]
          rw [Finset.card_filter, Fintype.sum_prod_type]
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hx])]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => by simp [hy])]
          refine Finset.sum_congr rfl (fun y hy => by simp [hx, hy])
        have hMid1 : ∀ v : V, (MidPairs v).card =
            ∑ u ∈ S, ∑ w ∈ S, if A u v ∧ A v w ∧ ¬ A u w then (1 : ℕ) else 0 := by
          intro v
          dsimp only [MidPairs]
          rw [Finset.card_filter, Fintype.sum_prod_type]
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => by simp [hu])]
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun w _ hw => by simp [hw])]
          refine Finset.sum_congr rfl (fun w hw => by simp [hu, hw])
        have hSumEq : ∑ v ∈ S, (StartPairs v).card = ∑ v ∈ S, (MidPairs v).card := by
          rw [Finset.sum_congr rfl (fun v _ => hSt1 v), Finset.sum_congr rfl (fun v _ => hMid1 v)]
          exact Finset.sum_comm.symm
        have hv0 : ∃ v₀ ∈ S, (StartPairs v₀).card ≤ (MidPairs v₀).card := by
          by_contra hlt
          push Not at hlt
          obtain ⟨w, hw⟩ := hSNe
          have hStrict := Finset.sum_lt_sum (fun v hv => (hlt v hv).le) ⟨w, hw, hlt w hw⟩
          omega
        obtain ⟨v₀, hv0S, hv0Le⟩ := hv0
        let O : Finset V := S.filter (fun x => A v₀ x)
        let I : Finset V := S.filter (fun u => A u v₀)
        let N : Finset V := (S.erase v₀).filter (fun w => ¬ A v₀ w ∧ ¬ A w v₀)
        have hv0NotO : v₀ ∉ O := fun h => hloop v₀ (Finset.mem_filter.mp h).2
        have hv0NotI : v₀ ∉ I := fun h => hloop v₀ (Finset.mem_filter.mp h).2
        have hv0NotN : v₀ ∉ N := fun h => Finset.notMem_erase v₀ S (Finset.mem_filter.mp h).1
        have hOSub : O ⊆ S.erase v₀ := fun x hx =>
          Finset.mem_erase.mpr ⟨fun heq => hv0NotO (heq ▸ hx), (Finset.mem_filter.mp hx).1⟩
        have hINSub : I ∪ N ⊆ S.erase v₀ := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxI | hxN
          · exact Finset.mem_erase.mpr ⟨fun heq => hv0NotI (heq ▸ hxI), (Finset.mem_filter.mp hxI).1⟩
          · exact (Finset.mem_filter.mp hxN).1
        have hEraseCard : (S.erase v₀).card ≤ n := by
          rw [Finset.card_erase_of_mem hv0S]
          omega
        have hOcard : O.card ≤ n := (Finset.card_le_card hOSub).trans hEraseCard
        have hINcard : (I ∪ N).card ≤ n := (Finset.card_le_card hINSub).trans hEraseCard
        obtain ⟨F1, hF1Sub, hF1Acyc, hF1Card⟩ := ih O hOcard
        obtain ⟨F2, hF2Sub, hF2Acyc, hF2Card⟩ := ih (I ∪ N) hINcard
        let FON : Finset (V × V) :=
          Finset.univ.filter (fun p : V × V => p.1 ∈ O ∧ p.2 ∈ N ∧ A p.1 p.2)
        have hFONSub : FON ⊆ StartPairs v₀ := by
          intro p hp
          obtain ⟨hxO, hyN, hAxy⟩ := (Finset.mem_filter.mp hp).2
          have hxS : p.1 ∈ S := (Finset.mem_filter.mp hxO).1
          have hv0x : A v₀ p.1 := (Finset.mem_filter.mp hxO).2
          have hyS : p.2 ∈ S := Finset.erase_subset v₀ S (Finset.mem_filter.mp hyN).1
          have hnotv0y : ¬ A v₀ p.2 := (Finset.mem_filter.mp hyN).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hyS, hv0x, hAxy, hnotv0y⟩
        have hFONCard : FON.card ≤ (MidPairs v₀).card :=
          (Finset.card_le_card hFONSub).trans hv0Le
        let F : Finset (V × V) := F1 ∪ F2 ∪ FON
        have hFSub : ∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2 := by
          intro p hp
          rcases Finset.mem_union.mp hp with hp12 | hpON
          · rcases Finset.mem_union.mp hp12 with hp1 | hp2
            · obtain ⟨h1, h2, hA⟩ := hF1Sub p hp1
              exact ⟨Finset.erase_subset v₀ S (hOSub h1), Finset.erase_subset v₀ S (hOSub h2), hA⟩
            · obtain ⟨h1, h2, hA⟩ := hF2Sub p hp2
              exact ⟨Finset.erase_subset v₀ S (hINSub h1), Finset.erase_subset v₀ S (hINSub h2), hA⟩
          · obtain ⟨hxO, hyN, hA⟩ := (Finset.mem_filter.mp hpON).2
            exact ⟨(Finset.mem_filter.mp hxO).1, Finset.erase_subset v₀ S (Finset.mem_filter.mp hyN).1, hA⟩
        have hDisjOIN : Disjoint O (I ∪ N) := by
          rw [Finset.disjoint_left]
          intro x hxO hxIN
          have hv0x : A v₀ x := (Finset.mem_filter.mp hxO).2
          rcases Finset.mem_union.mp hxIN with hxI | hxN
          · exact hno2 v₀ x hv0x (Finset.mem_filter.mp hxI).2
          · exact (Finset.mem_filter.mp hxN).2.1 hv0x
        have hClass : ∀ y ∈ S, y = v₀ ∨ y ∈ O ∨ y ∈ I ∪ N := by
          intro y hyS
          by_cases hy0 : y = v₀
          · exact Or.inl hy0
          · right
            by_cases hv0y : A v₀ y
            · exact Or.inl (Finset.mem_filter.mpr ⟨hyS, hv0y⟩)
            · right
              by_cases hyv0 : A y v₀
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyS, hyv0⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy0, hyS⟩, hv0y, hyv0⟩)
        have hSinkO : ∀ x ∈ O, ∀ y ∈ S, A x y → (x, y) ∉ F → y ∈ O := by
          intro x hxO y hyS hxy hnF
          have hv0x : A v₀ x := (Finset.mem_filter.mp hxO).2
          rcases hClass y hyS with hyv0 | hyO | hyIN
          · exact (hno2 v₀ x hv0x (hyv0 ▸ hxy)).elim
          · exact hyO
          · rcases Finset.mem_union.mp hyIN with hyI | hyN
            · exact (hno3 v₀ x y hv0x hxy (Finset.mem_filter.mp hyI).2).elim
            · exfalso
              apply hnF
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxO, hyN, hxy⟩)
        have hFAcyc : ∀ v ∈ S, ∀ m, 0 < m → ¬ (∃ f : ℕ → V, f 0 = v ∧ f m = v ∧
            ∀ i < m, f i ∈ S ∧ f (i + 1) ∈ S ∧ A (f i) (f (i + 1)) ∧ (f i, f (i + 1)) ∉ F) := by
          intro v hvS m hmPos ⟨f, hf0, hfm, hstep⟩
          by_cases hexO : ∃ i < m, f i ∈ O
          · obtain ⟨i₀, hi₀, hfO⟩ := hexO
            have hFrom : ∀ j, i₀ ≤ j → j ≤ m → f j ∈ O := by
              intro j hij hjm
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
              induction d with
              | zero => simpa using hfO
              | succ d ihd =>
                have hm1 : i₀ + d < m := by omega
                have hs := hstep (i₀ + d) hm1
                exact hSinkO (f (i₀ + d)) (ihd (by omega) (by omega)) (f (i₀ + d + 1)) hs.2.1 hs.2.2.1 hs.2.2.2
            have hvO : v ∈ O := hfm ▸ hFrom m (by omega) le_rfl
            have hAllO : ∀ j ≤ m, f j ∈ O := by
              intro j hj
              induction j with
              | zero => simpa [hf0] using hvO
              | succ j ihj =>
                have hs := hstep j (by omega)
                exact hSinkO (f j) (ihj (by omega)) (f (j + 1)) hs.2.1 hs.2.2.1 hs.2.2.2
            apply hF1Acyc v hvO m hmPos
            refine ⟨f, hf0, hfm, ?_⟩
            intro i hi
            have hs := hstep i hi
            refine ⟨hAllO i hi.le, hAllO (i + 1) hi, hs.2.2.1, ?_⟩
            intro hmem
            exact hs.2.2.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))
          · push Not at hexO
            have hNotO : ∀ j ≤ m, f j ∉ O := by
              intro j hj
              by_cases hjm : j = m
              · rw [hjm, hfm, ← hf0]
                exact hexO 0 hmPos
              · exact hexO j (by omega)
            have hAllIN : ∀ j ≤ m, f j ∈ I ∪ N := by
              intro j hj
              have hjS : f j ∈ S := by
                by_cases hjm : j = m
                · rw [hjm, hfm]; exact hvS
                · exact (hstep j (by omega)).1
              rcases hClass (f j) hjS with hj0 | hjO | hjIN
              · exfalso
                by_cases hjm : j < m
                · have hs := hstep j hjm
                  have hnextO : f (j + 1) ∈ O :=
                    Finset.mem_filter.mpr ⟨hs.2.1, by rw [← hj0]; exact hs.2.2.1⟩
                  exact hNotO (j + 1) hjm hnextO
                · have hjeq : j = m := by omega
                  have hv_eq : v = v₀ := by rw [← hfm, ← hjeq, hj0]
                  have hs0 := hstep 0 hmPos
                  have hf1O : f 1 ∈ O :=
                    Finset.mem_filter.mpr ⟨hs0.2.1, by rw [← hv_eq, ← hf0]; exact hs0.2.2.1⟩
                  exact hNotO 1 hmPos hf1O
              · exact (hNotO j hj hjO).elim
              · exact hjIN
            have hvIN : v ∈ I ∪ N := hf0 ▸ hAllIN 0 (Nat.zero_le m)
            apply hF2Acyc v hvIN m hmPos
            refine ⟨f, hf0, hfm, ?_⟩
            intro i hi
            have hs := hstep i hi
            refine ⟨hAllIN i hi.le, hAllIN (i + 1) hi, hs.2.2.1, ?_⟩
            intro hmem
            exact hs.2.2.2 (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
        have hMidSubNE : MidPairs v₀ ⊆ NonEdgesSet S := by
          intro p hp
          obtain ⟨huS, hxS, huv0, hv0x, hnux⟩ := (Finset.mem_filter.mp hp).2
          have huI : p.1 ∈ I := Finset.mem_filter.mpr ⟨huS, huv0⟩
          have hxO : p.2 ∈ O := Finset.mem_filter.mpr ⟨hxS, hv0x⟩
          have hne : p.1 ≠ p.2 := fun h =>
            Finset.disjoint_left.mp hDisjOIN hxO (Finset.mem_union_left _ (h ▸ huI))
          have hnxu : ¬ A p.2 p.1 := hno3 p.1 v₀ p.2 huv0 hv0x
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, hxS, hne, hnux, hnxu⟩
        let MidSwap : Finset (V × V) := (MidPairs v₀).image Prod.swap
        have hSwapSubNE : MidSwap ⊆ NonEdgesSet S := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨h1, h2, hne, hn12, hn21⟩ := (Finset.mem_filter.mp (hMidSubNE hq)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, hne.symm, hn21, hn12⟩
        have hNE1Sub : NonEdgesSet O ⊆ NonEdgesSet S := by
          intro p hp
          obtain ⟨h1, h2, hne, hn12, hn21⟩ := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.erase_subset v₀ S (hOSub h1),
              Finset.erase_subset v₀ S (hOSub h2), hne, hn12, hn21⟩
        have hNE2Sub : NonEdgesSet (I ∪ N) ⊆ NonEdgesSet S := by
          intro p hp
          obtain ⟨h1, h2, hne, hn12, hn21⟩ := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.erase_subset v₀ S (hINSub h1),
              Finset.erase_subset v₀ S (hINSub h2), hne, hn12, hn21⟩
        have hD12 : Disjoint (NonEdgesSet O) (NonEdgesSet (I ∪ N)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact Finset.disjoint_left.mp hDisjOIN
            (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp2).2.1
        have hD12_3 : Disjoint (NonEdgesSet O ∪ NonEdgesSet (I ∪ N)) (MidPairs v₀) := by
          rw [Finset.disjoint_left]
          intro p hp12 hp3
          obtain ⟨huS, hxS, huv0, hv0x, _⟩ := (Finset.mem_filter.mp hp3).2
          have huI : p.1 ∈ I := Finset.mem_filter.mpr ⟨huS, huv0⟩
          have hxO : p.2 ∈ O := Finset.mem_filter.mpr ⟨hxS, hv0x⟩
          rcases Finset.mem_union.mp hp12 with hp1 | hp2
          · exact Finset.disjoint_left.mp hDisjOIN
              (Finset.mem_filter.mp hp1).2.1 (Finset.mem_union_left _ huI)
          · exact Finset.disjoint_left.mp hDisjOIN
              hxO (Finset.mem_filter.mp hp2).2.2.1
        have hD123_4 : Disjoint ((NonEdgesSet O ∪ NonEdgesSet (I ∪ N)) ∪ MidPairs v₀) MidSwap := by
          rw [Finset.disjoint_left]
          intro p hp123 hp4
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp4
          obtain ⟨huS, hxS, huv0, hv0x, _⟩ := (Finset.mem_filter.mp hq).2
          have huI : q.1 ∈ I := Finset.mem_filter.mpr ⟨huS, huv0⟩
          have hxO : q.2 ∈ O := Finset.mem_filter.mpr ⟨hxS, hv0x⟩
          rcases Finset.mem_union.mp hp123 with hp12 | hp3
          · rcases Finset.mem_union.mp hp12 with hp1 | hp2
            · exact Finset.disjoint_left.mp hDisjOIN
                (Finset.mem_filter.mp hp1).2.2.1 (Finset.mem_union_left _ huI)
            · exact Finset.disjoint_left.mp hDisjOIN
                hxO (Finset.mem_filter.mp hp2).2.1
          · obtain ⟨hq2S, _, hqv0, _⟩ := (Finset.mem_filter.mp hp3).2
            exact Finset.disjoint_left.mp hDisjOIN
              hxO (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq2S, hqv0⟩))
        have hAllNESub : (NonEdgesSet O ∪ NonEdgesSet (I ∪ N)) ∪ MidPairs v₀ ∪ MidSwap ⊆ NonEdgesSet S :=
          Finset.union_subset (Finset.union_subset (Finset.union_subset hNE1Sub hNE2Sub) hMidSubNE) hSwapSubNE
        have hCardNE : (NonEdgesSet O).card + (NonEdgesSet (I ∪ N)).card +
            (MidPairs v₀).card + MidSwap.card ≤ (NonEdgesSet S).card := by
          have h1 := Finset.card_le_card hAllNESub
          rw [Finset.card_union_of_disjoint hD123_4, Finset.card_union_of_disjoint hD12_3,
            Finset.card_union_of_disjoint hD12] at h1
          exact h1
        have hSwapCard : MidSwap.card = (MidPairs v₀).card :=
          Finset.card_image_of_injective _ Prod.swap_injective
        have hFCardLe : F.card ≤ F1.card + F2.card + FON.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        refine ⟨F, hFSub, hFAcyc, ?_⟩
        omega
  obtain ⟨F, hFSub, hFAcyc, hFCard⟩ := hInd (Fintype.card V) Finset.univ le_rfl
  refine ⟨F, ⟨fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFSub p hp).2.2⟩, ?_⟩, ?_⟩
  · intro v m hm ⟨f, hf0, hfm, hstep⟩
    exact hFAcyc v (Finset.mem_univ v) m hm
      ⟨f, hf0, hfm, fun i hi => ⟨Finset.mem_univ _, Finset.mem_univ _, (hstep i hi).1, (hstep i hi).2⟩⟩
  · refine hFCard.trans (Finset.card_le_card ?_)
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2.2⟩