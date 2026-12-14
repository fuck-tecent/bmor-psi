import Mathlib

private theorem restore : (by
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
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    (∀ A B H X, Legal A B H X → ∀ D ⊆ H, Legal A B D (Neigh A B X D))) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal First Second Opp Adj Neigh
    A B H X legal D sub
  have nx : Neigh A B X D ⊆ X := by
    intro e he
    obtain ⟨h, _, use⟩ := Finset.mem_biUnion.mp he
    rcases Finset.mem_union.mp use with l | r
    · exact (Finset.mem_filter.mp l).1
    · exact (Finset.mem_filter.mp r).1
  have hd := legal.1.1.1
  have pieces (S : Block) (c d : Block) (hcd : Disjoint c d) (full : c ∪ d = Finset.univ) :
      (S ∩ c ∪ S ∩ d = S) ∧ (S ∩ c).card + (S ∩ d).card = S.card := by
    have h : S ∩ c ∪ S ∩ d = S := by
      rw [← Finset.inter_union_distrib_left, full, Finset.inter_univ]
    exact ⟨h, (Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
      Finset.inter_subset_right hcd)).symm.trans (congrArg Finset.card h)⟩
  refine ⟨⟨legal.1.1, sub.trans legal.1.2.1, nx.trans legal.1.2.2⟩, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h).1 with a | b
      · exact Finset.powersetCard_mono (Finset.subset_univ A) a
      · exact Finset.powersetCard_mono (Finset.subset_univ B) b
    · exact (Finset.mem_sdiff.mp (legal.1.2.2 (nx h))).1
  intro S hS
  obtain ⟨x, packed, xs⟩ := legal.2.2 S hS
  rcases Finset.mem_union.mp packed with old | hx
  · obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp old
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, fun a => hn (sub a)⟩), xs⟩
  obtain ⟨allx, notbase⟩ := Finset.mem_sdiff.mp (legal.1.2.2 hx)
  have xc := (Finset.mem_powersetCard.mp allx).2
  have sf := (Finset.mem_powersetCard.mp hS).2
  have balance := (pieces S A B hd legal.1.1.2.1).2
  have major (c d : Block) (hcd : Disjoint c d) (full : c ∪ d = Finset.univ)
      (included : c.powersetCard 3 ⊆ Base A B)
      (hop : ∀ h ∈ c.powersetCard 3, Opp A B h = d)
      (big : 3 ≤ (S ∩ c).card) :
      ∃ e ∈ Pack A B D (Neigh A B X D), e ⊆ S := by
    obtain ⟨decomp, counts⟩ := pieces x c d hcd full
    have small : (x ∩ c).card < 3 := by
      by_contra! large
      have contained := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left : x ∩ c ⊆ x) (by omega)
      exact notbase (included (Finset.mem_powersetCard.mpr
        ⟨Finset.inter_eq_left.mp contained, xc⟩))
    have fit : x ∩ c ⊆ S ∩ c := Finset.inter_subset_inter xs (Finset.Subset.refl _)
    obtain ⟨h, hin, hsub, h3⟩ := Finset.exists_subsuperset_card_eq fit small.le big
    have hmem : h ∈ c.powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨hsub.trans Finset.inter_subset_right, h3⟩
    by_cases hD : h ∈ D
    · refine ⟨x, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, hD, ?_⟩), xs⟩
      dsimp only [Adj]
      rw [hop h hmem]
      have cd := (pieces S c d hcd full).2
      have subd : x ∩ d ⊆ S ∩ d := Finset.inter_subset_inter xs (Finset.Subset.refl _)
      have bound := Finset.card_le_card subd
      rcases (show (x ∩ c).card = 2 ∨ (x ∩ c).card = 1 by omega) with hc | hc
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (x ∩ d).card = 1 by omega)
        have hm : b ∈ x ∩ d := by rw [hb]; exact Finset.mem_singleton_self _
        rw [hb, Finset.union_singleton] at decomp
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hx, b, (Finset.mem_inter.mp hm).2, x ∩ c,
            Finset.mem_powersetCard.mpr ⟨hin, hc⟩, decomp.symm⟩)
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        have hm : a ∈ x ∩ c := by rw [ha]; exact Finset.mem_singleton_self _
        rw [ha, Finset.singleton_union] at decomp
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hx, a, hin hm, x ∩ d,
            Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by omega⟩, decomp.symm⟩)
    · exact ⟨h, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨included hmem, hD⟩),
        hsub.trans Finset.inter_subset_left⟩
  rcases (show 3 ≤ (S ∩ A).card ∨ 3 ≤ (S ∩ B).card by omega) with h | h
  · exact major A B hd legal.1.1.2.1 Finset.subset_union_left
      (fun _ hh => ite_eq_left (Finset.mem_powersetCard.mp hh).1) h
  · refine major B A hd.symm ((Finset.union_comm B A).trans legal.1.1.2.1)
      Finset.subset_union_right ?_ h
    intro a ha
    obtain ⟨subB, c3⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < a.card by omega)
    exact ite_eq_right (fun subA => Finset.disjoint_left.mp hd (subA hz) (subB hz))

private theorem hallLower : (by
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
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    (∀ A B H X, Core A B H X → Hall A B H X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Fail Core First Second Opp Adj Neigh
    Hall A B H X core D sub proper
  by_contra! low
  have valid : Legal A B D (Neigh A B X D) := restore n A B H X core.1.1 D sub
  have le := core.2 A B D (Neigh A B X D) ⟨valid, low⟩
  exact proper (Finset.eq_of_subset_of_card_le sub le)

private theorem unitDefect : (by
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
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    (∀ A B H X, Core A B H X → Exact A B H X ∧ ∀ h ∈ H, Neigh A B X (H.erase h) = X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Fail Core First Second Opp Adj Neigh
    Hall Exact A B H X core
  have hall : Hall A B H X := hallLower n A B H X core
  have small := core.1.2
  have each (h : Block) (hh : h ∈ H) :
      Neigh A B X (H.erase h) = X ∧ H.card = X.card + 1 := by
    have ne : H.erase h ≠ H := by
      intro eq
      exact Finset.notMem_erase h H (eq.symm ▸ hh)
    have lower := hall (H.erase h) (Finset.erase_subset _ _) ne
    rw [Finset.card_erase_of_mem hh] at lower
    have sub : Neigh A B X (H.erase h) ⊆ X := by
      intro e he
      obtain ⟨g, _, adj⟩ := Finset.mem_biUnion.mp he
      rcases Finset.mem_union.mp adj with h₁ | h₂
      · exact (Finset.mem_filter.mp h₁).1
      · exact (Finset.mem_filter.mp h₂).1
    have le := Finset.card_le_card sub
    exact ⟨Finset.eq_of_subset_of_card_le sub (by omega), by omega⟩
  obtain ⟨h, hh⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  exact ⟨⟨hall, (each h hh).2⟩, fun a ha => (each a ha).1⟩


private theorem reverseTight : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Back : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => H.filter (fun h => (Adj A B X h ∩ Y).Nonempty)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Tight : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Back A B H X Y).card
    (∀ A B H X, Exact A B H X → Neigh A B X H = X → Tight A B H X)) := by
  classical
  intro n V Block Fam First Second Opp Adj Neigh Back Hall Exact Tight A B H X exactH full Y sub ne
  let J := Back A B H X Y
  have jh : J ⊆ H := Finset.filter_subset _ _
  obtain ⟨x, hx⟩ := ne
  obtain ⟨i, hi, ix⟩ := Finset.mem_biUnion.mp (show x ∈ Neigh A B X H by rw [full]; exact sub hx)
  have mem : i ∈ J := Finset.mem_filter.mpr ⟨hi, x, Finset.mem_inter.mpr ⟨ix, hx⟩⟩
  have proper : H \ J ≠ H := by
    intro eq
    exact (Finset.mem_sdiff.mp (show i ∈ H \ J by rw [eq]; exact hi)).2 mem
  have upper : Neigh A B X (H \ J) ⊆ X \ Y := by
    intro y hy
    obtain ⟨j, hj, jy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨jH, jn⟩ := Finset.mem_sdiff.mp hj
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [← full]
      exact Finset.mem_biUnion.mpr ⟨j, jH, jy⟩
    · intro hY
      exact jn (Finset.mem_filter.mpr ⟨jH, y, Finset.mem_inter.mpr ⟨jy, hY⟩⟩)
  have le := (exactH.1 _ Finset.sdiff_subset proper).trans (Finset.card_le_card upper)
  have hs := Finset.card_sdiff_add_card_eq_card jh
  have xs := Finset.card_sdiff_add_card_eq_card sub
  have delta := exactH.2
  change Y.card < J.card
  omega


private theorem connected : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Touch : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D.Nonempty → D ≠ H → (Neigh A B X D ∩ Neigh A B X (H \ D)).Nonempty
    (∀ A B H X, Exact A B H X → Touch A B H X)) := by
  classical
  intro n V Block Fam First Second Opp Adj Neigh Hall Exact Touch A B H X exactH D sub ne proper
  have below : ∀ U, Neigh A B X U ⊆ X := by
    intro U x hx
    obtain ⟨_, _, adj⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp adj with l | r
    · exact (Finset.mem_filter.mp l).1
    exact (Finset.mem_filter.mp r).1
  obtain ⟨i, hi⟩ := ne
  have other : H \ D ≠ H := by
    intro eq
    exact (Finset.mem_sdiff.mp (show i ∈ H \ D by rw [eq]; exact sub hi)).2 hi
  have h1 := exactH.1 D sub proper
  have h2 := exactH.1 _ Finset.sdiff_subset other
  have sum := Finset.card_sdiff_add_card_eq_card sub
  have delta := exactH.2
  by_contra bad
  have d : Disjoint (Neigh A B X D) (Neigh A B X (H \ D)) :=
    Finset.disjoint_left.mpr fun x hx hy => bad ⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
  have le := Finset.card_le_card (Finset.union_subset (below D) (below (H \ D)))
  rw [Finset.card_union_of_disjoint d] at le
  omega


private theorem matchAll : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Anchor : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, ∃ f : Block → Block, Set.BijOn f (↑(H.erase h)) (↑X) ∧ ∀ g ∈ H.erase h, f g ∈ Adj A B X g
    (∀ A B H X, Exact A B H X → Anchor A B H X)) := by
  classical
  intro n V Block Fam First Second Opp Adj Neigh Hall Exact Anchor A B H X exactH h hh
  let T := H.erase h
  let N := fun i : ↥T => Adj A B X i.1
  have good : ∀ S : Finset ↥T, S.card ≤ (S.biUnion N).card := by
    intro S
    let D := S.image Subtype.val
    have sub : D ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have de : D ≠ H := by
      intro eq
      exact Finset.notMem_erase h H (sub (eq.symm ▸ hh))
    have eqc : D.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have incl : Neigh A B X D ⊆ S.biUnion N := by
      intro y hy
      obtain ⟨g, hg, hgy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_biUnion.mpr ⟨i, hi, hgy⟩
    rw [← eqc]
    exact (exactH.1 D (sub.trans (Finset.erase_subset _ _)) de).trans (Finset.card_le_card incl)
  obtain ⟨m, mi, mm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp good
  let f : Block → Block := fun i => if hi : i ∈ T then m ⟨i, hi⟩ else i
  have onT : ∀ i (hi : i ∈ T), f i = m ⟨i, hi⟩ := by
    intro i hi
    simp [f, hi]
  have adj : ∀ i ∈ T, f i ∈ Adj A B X i := by
    intro i hi
    rw [onT i hi]
    exact mm ⟨i, hi⟩
  have maps : Set.MapsTo f (↑T) (↑X) := by
    intro i hi
    rcases Finset.mem_union.mp (adj i hi) with a | b
    · exact (Finset.mem_filter.mp a).1
    exact (Finset.mem_filter.mp b).1
  have inj : Set.InjOn f (↑T) := by
    intro i hi j hj eq
    rw [onT i hi, onT j hj] at eq
    exact congrArg Subtype.val (mi eq)
  have full : T.image f = X := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact maps hi
    · rw [Finset.card_image_of_injOn inj]
      change X.card ≤ (H.erase h).card
      rw [Finset.card_erase_of_mem hh, exactH.2]
      omega
  have sur : Set.SurjOn f (↑T) (↑X) := by
    intro x hx
    exact Finset.mem_image.mp (show x ∈ T.image f by rw [full]; exact hx)
  exact ⟨f, ⟨maps, inj, sur⟩, adj⟩

private theorem alternate : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Reach : Block → Block → Fam → Fam → Block → (Block → Block) → Block → Prop := fun A B H X root f => Relation.ReflTransGen (fun i j => i ∈ H ∧ j ∈ H.erase root ∧ f j ∈ Adj A B X i) root
    let Augment : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, ∃ f : Block → Block, Set.BijOn f (↑(H.erase h)) (↑X) ∧ (∀ g ∈ H.erase h, f g ∈ Adj A B X g) ∧ ∀ g ∈ H, Reach A B H X h f g
    (∀ A B H X, Exact A B H X → Augment A B H X)) := by
  classical
  intro n V Block Fam First Second Opp Adj Neigh Hall Exact Reach Augment A B H X exactH h hh
  obtain ⟨f, bij, adj⟩ := matchAll n A B H X exactH h hh
  refine ⟨f, bij, adj, ?_⟩
  let D := H.filter (Reach A B H X h f)
  have root : h ∈ D := Finset.mem_filter.mpr ⟨hh, Relation.ReflTransGen.refl⟩
  have sub : D ⊆ H := Finset.filter_subset _ _
  have all : D = H := by
    by_contra bad
    have lower := exactH.1 D sub bad
    have cover : Neigh A B X D ⊆ (D.erase h).image f := by
      intro x hx
      obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨ih, ir⟩ := Finset.mem_filter.mp hi
      have xX : x ∈ X := by
        rcases Finset.mem_union.mp hix with a | b
        · exact (Finset.mem_filter.mp a).1
        exact (Finset.mem_filter.mp b).1
      obtain ⟨j, hj, eq⟩ := bij.2.2 xX
      obtain ⟨jne, jh⟩ := Finset.mem_erase.mp hj
      have jr : Reach A B H X h f j := Relation.ReflTransGen.tail ir
        ⟨ih, hj, by rw [eq]; exact hix⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr
        ⟨jne, Finset.mem_filter.mpr ⟨jh, jr⟩⟩, eq⟩
    have le := lower.trans ((Finset.card_le_card cover).trans Finset.card_image_le)
    exact (not_le.mpr (Finset.card_lt_card (Finset.erase_ssubset root))) le
  intro g hg
  exact (Finset.mem_filter.mp (show g ∈ D by rw [all]; exact hg)).2

theorem Conjectures.TuranHypergraphs.CriticalIncidenceSystem : (by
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
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Back : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => H.filter (fun h => (Adj A B X h ∩ Y).Nonempty)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Tight : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Back A B H X Y).card
    let Touch : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D.Nonempty → D ≠ H → (Neigh A B X D ∩ Neigh A B X (H \ D)).Nonempty
    let Reach : Block → Block → Fam → Fam → Block → (Block → Block) → Block → Prop := fun A B H X root f => Relation.ReflTransGen (fun i j => i ∈ H ∧ j ∈ H.erase root ∧ f j ∈ Adj A B X i) root
    let Augment : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, ∃ f : Block → Block, Set.BijOn f (↑(H.erase h)) (↑X) ∧ (∀ g ∈ H.erase h, f g ∈ Adj A B X g) ∧ ∀ g ∈ H, Reach A B H X h f g
    let Incidence : Block → Block → Fam → Fam → Prop := fun A B H X => Exact A B H X ∧ Tight A B H X ∧ Touch A B H X ∧ Augment A B H X
    (∀ A B H X, Core A B H X → Incidence A B H X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Fail Core First Second Opp Adj
    Neigh Back Hall Exact Tight Touch Reach Augment Incidence A B H X core
  obtain ⟨ex, erase⟩ := unitDefect n A B H X core
  have delta : H.card = X.card + 1 := ex.2
  obtain ⟨h, hh⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  have full : Neigh A B X H = X := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨i, _, mem⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp mem with a | b
      · exact (Finset.mem_filter.mp a).1
      exact (Finset.mem_filter.mp b).1
    · intro x hx
      have eq : Neigh A B X (H.erase h) = X := erase h hh
      have sub : x ∈ Neigh A B X (H.erase h) := by rw [eq]; exact hx
      obtain ⟨i, hi, mem⟩ := Finset.mem_biUnion.mp sub
      exact Finset.mem_biUnion.mpr ⟨i, (Finset.mem_erase.mp hi).2, mem⟩
  exact ⟨ex, reverseTight n A B H X ex full, connected n A B H X ex, alternate n A B H X ex⟩
