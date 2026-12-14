import Mathlib

theorem Conjectures.ListEdgeColouring.PuncturedEndpointPalettes : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Pal : SetE → Color → V → Finset ℕ := fun T c v => (Star T v).image c
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Rim : SetE → E → Color → V → Finset ℕ := fun S e c u => Pal (S.erase e) c u
    let Twin : SetE → Lists → E → Color → V → V → Prop := fun S L e c u v => Rim S e c u ∪ Rim S e c v = L e ∧ (Rim S e c u \ Rim S e c v).card = 1 ∧ (Rim S e c v \ Rim S e c u).card = 1
    (Loop → ∀ S k L, Core S k L → Rigid S L → ∀ e c, Near S L e c → ∀ u v, ends e = s(u,v) → Twin S L e c u v ∧ (Rim S e c u).card + 1 = k ∧ (Rim S e c v).card + 1 = k ∧ (Rim S e c u ∩ Rim S e c v).card + 2 = k)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy First
    Best Core Link Star Near Block Moves Pal Rigid Rim Twin hl S k L hcore hrigid e c hnear u v he
  let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
  let Full : SetE → ℕ → E → Prop := fun S k e =>
    (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
  have hbad := hcore.1
  have hex := hbad.2.1
  have hno := hbad.2.2
  have bound : ∀ a ∈ L e, 1 ≤ (Block S c e a).card ∧ (Block S c e a).card ≤ 2 := by
    intro a ha
    have symm : ∀ {f g}, Adj f g → Adj g f := by
      rintro f g ⟨hne, v, hvf, hvg⟩
      exact ⟨hne.symm, v, hvg, hvf⟩
    have extend : ∀ d : Color, Fits (S.erase e) L d →
        (∀ f ∈ S, Adj e f → d f ≠ a) → Sol S L := by
      intro d hd hfree
      refine ⟨fun f => if f = e then a else d f, ?_, ?_⟩
      · intro f hf g hg hfg
        dsimp only
        by_cases hfe : f = e
        · subst f
          rw [ite_eq_left rfl, ite_eq_right hfg.1.symm]
          exact (hfree g hg hfg).symm
        by_cases hge : g = e
        · subst g
          rw [ite_eq_right hfe, ite_eq_left rfl]
          exact hfree f hf (symm hfg)
        rw [ite_eq_right hfe, ite_eq_right hge]
        exact hd.1 f (Finset.mem_erase.mpr ⟨hfe, hf⟩) g (Finset.mem_erase.mpr ⟨hge, hg⟩) hfg
      · intro f hf
        dsimp only
        by_cases hfe : f = e
        · subst f; rw [ite_eq_left rfl]; exact ha
        · rw [ite_eq_right hfe]
          exact hd.2 f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
    let B := Block S c e a
    constructor
    · apply Finset.one_le_card.mpr
      by_contra hn
      apply hno
      refine extend c hnear.2 ?_
      intro f hf hfe heq
      exact hn ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf, hfe⟩, heq⟩⟩
    · let At : V → SetE := fun v => B.filter (fun f => v ∈ ends f)
      have off : ∀ f ∈ B, f ∈ S.erase e := by
        intro f hf
        obtain ⟨hs, hadj⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hf).1
        exact Finset.mem_erase.mpr ⟨hadj.1.symm, hs⟩
      have one : ∀ v, (At v).card ≤ 1 := by
        intro v
        refine Finset.card_le_one.mpr ?_
        intro f hf g hg
        obtain ⟨hbf, hvf⟩ := Finset.mem_filter.mp hf
        obtain ⟨hbg, hvg⟩ := Finset.mem_filter.mp hg
        by_contra hfg
        have hc := hnear.2.1 f (off f hbf) g (off g hbg) ⟨hfg, v, hvf, hvg⟩
        exact hc ((Finset.mem_filter.mp hbf).2.trans (Finset.mem_filter.mp hbg).2.symm)
      have hend : ∃ u v : V, ends e = Sym2.mk u v := by
        exact Sym2.inductionOn (f := fun i => ∃ u v, i = Sym2.mk u v) (ends e)
          (fun u v => ⟨u, v, rfl⟩)
      obtain ⟨u, v, he⟩ := hend
      have sub : B ⊆ At u ∪ At v := by
        intro f hf
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        obtain ⟨w, hwe, hwf⟩ := hadj.2
        rw [he] at hwe
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hf, hwf⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hf, hwf⟩))
      exact (Finset.card_le_card sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (one u) (one v)))
  have balance : (Moves S L e c).card + ((Link S e).filter (fun f => c f ∈ L e)).card = 2*k := by
    have count : (∑ a ∈ L e, (Block S c e a).card) =
        ((Link S e).filter (fun f => c f ∈ L e)).card := by
      exact Finset.sum_card_fiberwise_eq_card_filter _ _ _
    change ((L e).filter (fun a => (Block S c e a).card = 1)).card + _ = _
    rw [← count, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _a ∈ L e, 2 := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        obtain ⟨h1, h2⟩ := bound a ha
        split <;> omega
      _ = 2 * k := by rw [Finset.sum_const, smul_eq_mul, hex e hnear.1, mul_comm]
  have ordinary : (∀ u, (Star S u).card ≤ k) ∧ ∀ g ∈ S, (Link S g).card + 2 ≤ 2*k ∧
      ((Link S g).card + 2 = 2*k ↔ Full S k g) := by
    have hplain := hbad.1
    have star : ∀ u, (Star S u).card ≤ k := by
      intro u
      obtain ⟨c, hproper, hcard⟩ := hplain
      have hi : Set.InjOn c ↑(Star S u) := by
        intro f hf g hg heq
        obtain ⟨hfs, hfu⟩ := Finset.mem_filter.mp hf
        obtain ⟨hgs, hgu⟩ := Finset.mem_filter.mp hg
        by_contra hne
        exact hproper f hfs g hgs ⟨hne, u, hfu, hgu⟩ heq
      rw [← Finset.card_image_of_injOn hi]
      exact (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))).trans hcard
    refine ⟨star, ?_⟩
    intro e he
    have hends : ∃ u v : V, ends e = Sym2.mk u v :=
      Sym2.inductionOn (f := fun t => ∃ u v, t = Sym2.mk u v) (ends e)
        (fun u v => ⟨u, v, rfl⟩)
    obtain ⟨u, v, hv⟩ := hends
    have hdegree : (Link S e).card + (Par S e).card + 1 =
        (Star S u).card + (Star S v).card := by
      have h1 : u ∈ ends e := by rw [hv]; exact Sym2.mem_mk_left _ _
      have h2 : v ∈ ends e := by rw [hv]; exact Sym2.mem_mk_right _ _
      have hne : u ≠ v := fun h => hl e (hv.symm ▸ (Sym2.mk_isDiag_iff.mpr h))
      have hcap : Star S u ∩ Star S v = Par S e := by
        ext f
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hf, hu⟩, _, hv'⟩
          exact ⟨hf, Sym2.eq_of_ne_mem hne hu hv' h1 h2⟩
        · rintro ⟨hf, eq⟩
          rw [eq]
          exact ⟨⟨hf, h1⟩, hf, h2⟩
      have hcup : Star S u ∪ Star S v = insert e (Link S e) := by
        ext f
        rw [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        constructor
        · intro h
          by_cases heq : f = e
          · exact Or.inl heq
          right
          rcases h with ⟨hf, hu⟩ | ⟨hf, hv'⟩
          · exact ⟨hf, Ne.symm heq, u, h1, hu⟩
          · exact ⟨hf, Ne.symm heq, v, h2, hv'⟩
        · rintro (rfl | ⟨hf, _, x, hx, hxf⟩)
          · exact Or.inl ⟨he, h1⟩
          · rw [hv] at hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Or.inl ⟨hf, hxf⟩
            · exact Or.inr ⟨hf, hxf⟩
      have hn : e ∉ Link S e := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have h := Finset.card_union_add_card_inter (Star S u) (Star S v)
      rw [hcap, hcup, Finset.card_insert_of_notMem hn] at h
      omega
    have hpar : 1 ≤ (Par S e).card :=
      Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    have hu := star u
    have hv' := star v
    refine ⟨by omega, ?_⟩
    constructor
    · intro h
      refine ⟨by omega, ?_⟩
      intro w hw
      rw [hv] at hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> omega
    · rintro ⟨hp, hfull⟩
      have h1 := hfull u (by rw [hv]; exact Sym2.mem_mk_left _ _)
      have h2 := hfull v (by rw [hv]; exact Sym2.mem_mk_right _ _)
      omega
  obtain ⟨hd, hiff⟩ := ordinary.2 e hnear.1
  have hsub := Finset.filter_subset (fun f => c f ∈ L e) (Link S e)
  have hle := Finset.card_le_card hsub
  have hr := hrigid e c hnear
  have full := hiff.mp (by omega)
  have relevant : ∀ f ∈ Link S e, c f ∈ L e := by
    intro f hf
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq] at hf
    exact (Finset.mem_filter.mp hf).2
  have rimcard : ∀ w ∈ ends e, (Rim S e c w).card + 1 = k := by
    intro w hw
    have hi : Set.InjOn c ↑(Star (S.erase e) w) := by
      intro f hf g hg hfg
      obtain ⟨hfs, hfw⟩ := Finset.mem_filter.mp hf
      obtain ⟨hgs, hgw⟩ := Finset.mem_filter.mp hg
      by_contra hne
      exact hnear.2.1 f hfs g hgs ⟨hne, w, hfw, hgw⟩ hfg
    have hstar : Star (S.erase e) w = (Star S w).erase e := by
      ext f
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, Finset.mem_filter]
      tauto
    have hew : e ∈ Star S w := Finset.mem_filter.mpr ⟨hnear.1, hw⟩
    dsimp only [Rim, Pal]
    rw [Finset.card_image_of_injOn hi, hstar, Finset.card_erase_add_one hew]
    exact full.2 w hw
  have hue : u ∈ ends e := by rw [he]; exact Sym2.mem_mk_left _ _
  have hve : v ∈ ends e := by rw [he]; exact Sym2.mem_mk_right _ _
  have contained : ∀ w ∈ ends e, Rim S e c w ⊆ L e := by
    intro w hw a ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hfs, hfw⟩ := Finset.mem_filter.mp hf
    obtain ⟨hne, hfs'⟩ := Finset.mem_erase.mp hfs
    exact relevant f (Finset.mem_filter.mpr ⟨hfs', hne.symm, w, hw, hfw⟩)
  have heq : Rim S e c u ∪ Rim S e c v = L e := by
    refine Finset.Subset.antisymm (Finset.union_subset (contained u hue) (contained v hve)) ?_
    intro a ha
    obtain ⟨f, hf⟩ := Finset.one_le_card.mp (bound a ha).1
    obtain ⟨hlink, hcf⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfs, hne, w, hwe, hwf⟩ := Finset.mem_filter.mp hlink
    have hmem : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hne.symm, hfs⟩
    rw [he] at hwe
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨f, Finset.mem_filter.mpr ⟨hmem, hwf⟩, hcf⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨f, Finset.mem_filter.mpr ⟨hmem, hwf⟩, hcf⟩))
  have hu := rimcard u hue
  have hv := rimcard v hve
  have hboth := Finset.card_union_add_card_inter (Rim S e c u) (Rim S e c v)
  rw [heq, hex e hnear.1] at hboth
  have hleft := Finset.card_sdiff_add_card_inter (Rim S e c u) (Rim S e c v)
  have hright := Finset.card_sdiff_add_card_inter (Rim S e c v) (Rim S e c u)
  rw [Finset.inter_comm] at hright
  exact ⟨⟨heq, by omega, by omega⟩, hu, hv, by omega⟩
