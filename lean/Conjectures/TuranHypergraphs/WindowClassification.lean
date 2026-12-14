import Mathlib

theorem Conjectures.TuranHypergraphs.WindowClassification : (by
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
    let Either : Block → Block → (Block → Block → Prop) → Prop := fun A B P => P A B ∧ P B A
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Monochrome : Block → Fam → Prop := fun A H => ∀ S ∈ A.powersetCard 5, ¬ S.powersetCard 3 ⊆ H
    let Four : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ∈ A.powersetCard 4, D.powersetCard 3 ⊆ H → ∀ b ∈ B, ∃ p ∈ D.powersetCard 2, insert b p ∈ X
    let Three : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, h ⊆ A → ∀ q ∈ B.powersetCard 2, (Inside X (h ∪ q)).Nonempty
    let Faces : Block → Block → Fam → Fam → Prop := fun A B H X => Either A B (fun D E => Monochrome D H ∧ Four D E H X ∧ Three D E H X)
    (∀ A B H X, Split A B H X → (Cover (Pack A B H X) ↔ Faces A B H X))) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Either Inside Monochrome Four Three Faces
    A B H X hs
  obtain ⟨⟨hd, hu, _, _⟩, hH, hX⟩ := hs
  have threeH : ∀ h ∈ H, h.card = 3 := by
    intro h hh
    rcases Finset.mem_union.mp (hH hh) with hh' | hh'
    · exact (Finset.mem_powersetCard.mp hh').2
    · exact (Finset.mem_powersetCard.mp hh').2
  have threeX : ∀ e ∈ X, e.card = 3 := fun e he =>
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (hX he)).1).2
  have rev : Base B A = Base A B := Finset.union_comm _ _
  constructor
  · intro hc
    have direction : ∀ C D : Block, Disjoint C D → Base C D = Base A B →
        Monochrome C H ∧ Four C D H X ∧ Three C D H X := by
      intro C D hcd heq
      have forbid : ∀ e ∈ X, ¬ e ⊆ C := by
        intro e hex hsub
        have hno := (Finset.mem_sdiff.mp (hX hex)).2
        rw [← heq] at hno
        exact hno (Finset.mem_union.mpr (.inl (Finset.mem_powersetCard.mpr
          ⟨hsub, threeX e hex⟩)))
      have pick : ∀ d q : Block, d ⊆ C → q ⊆ D → d.card + q.card = 5 → q.card ≤ 2 →
          d.powersetCard 3 ⊆ H → ∃ e ∈ X, e ⊆ d ∪ q := by
        intro d q hdc hqd h5 h2 hall
        have hwin : d ∪ q ∈ Wins := by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_union_of_disjoint (Disjoint.mono hdc hqd hcd), h5]
        obtain ⟨e, he, hew⟩ := hc.2 _ hwin
        rcases Finset.mem_union.mp he with hi | hx
        · obtain ⟨hint, hnh⟩ := Finset.mem_sdiff.mp hi
          rw [← heq] at hint
          rcases Finset.mem_union.mp hint with hC | hD
          · obtain ⟨hsub, h3⟩ := Finset.mem_powersetCard.mp hC
            exfalso
            refine hnh (hall (Finset.mem_powersetCard.mpr ⟨?_, h3⟩))
            intro v hv
            exact (Finset.mem_union.mp (hew hv)).resolve_right
              (fun hq => Finset.disjoint_left.mp hcd (hsub hv) (hqd hq))
          · obtain ⟨hsub, h3⟩ := Finset.mem_powersetCard.mp hD
            have heq' : e ⊆ q := by
              intro v hv
              exact (Finset.mem_union.mp (hew hv)).resolve_left
                (fun hd' => Finset.disjoint_left.mp hcd (hdc hd') (hsub hv))
            have := Finset.card_le_card heq'
            omega
        · exact ⟨e, hx, hew⟩
      refine ⟨?_, ?_, ?_⟩
      · intro d hd' hall
        obtain ⟨hsub, h5⟩ := Finset.mem_powersetCard.mp hd'
        obtain ⟨e, hex, hes⟩ := pick d ∅ hsub (Finset.empty_subset _)
          (by rw [Finset.card_empty, h5]) (by rw [Finset.card_empty]; decide) hall
        rw [Finset.union_empty] at hes
        exact forbid e hex (hes.trans hsub)
      · intro d hd' hall b hb
        obtain ⟨hsub, h4⟩ := Finset.mem_powersetCard.mp hd'
        obtain ⟨e, hex, hes⟩ := pick d {b} hsub (Finset.singleton_subset_iff.mpr hb)
          (by rw [Finset.card_singleton, h4]) (by rw [Finset.card_singleton]; decide) hall
        have her : e.erase b ⊆ d := by
          intro v hv
          obtain ⟨hvb, hve⟩ := Finset.mem_erase.mp hv
          exact (Finset.mem_union.mp (hes hve)).resolve_right
            (fun hv' => hvb (Finset.mem_singleton.mp hv'))
        have hbe : b ∈ e := by
          by_contra h
          rw [Finset.erase_eq_of_notMem h] at her
          exact forbid e hex (her.trans hsub)
        refine ⟨e.erase b, Finset.mem_powersetCard.mpr ⟨her, ?_⟩, ?_⟩
        · rw [Finset.card_erase_of_mem hbe, threeX e hex]
        · rw [Finset.insert_erase hbe]; exact hex
      · intro h hh hsub q hq
        obtain ⟨hqd, h2⟩ := Finset.mem_powersetCard.mp hq
        have h3 := threeH h hh
        have hall : h.powersetCard 3 ⊆ H := by
          intro e he
          obtain ⟨hes, he3⟩ := Finset.mem_powersetCard.mp he
          rw [Finset.eq_of_subset_of_card_le hes (by omega)]
          exact hh
        obtain ⟨e, hex, hew⟩ := pick h q hsub hqd (by omega) h2.le hall
        exact ⟨e, Finset.mem_filter.mpr ⟨hex, hew⟩⟩
    exact ⟨direction A B hd rfl, direction B A hd.symm rev⟩
  · intro hf
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with h | h
      · have hi := (Finset.mem_sdiff.mp h).1
        rcases Finset.mem_union.mp hi with h' | h'
        · exact Finset.powersetCard_mono (Finset.subset_univ A) h'
        · exact Finset.powersetCard_mono (Finset.subset_univ B) h'
      · exact (Finset.mem_sdiff.mp (hX h)).1
    intro S hS
    have cS := (Finset.mem_powersetCard.mp hS).2
    have hun : S ∩ A ∪ S ∩ B = S := by
      rw [← Finset.inter_union_distrib_left, hu, Finset.inter_univ]
    have hsum : (S ∩ A).card + (S ∩ B).card = 5 := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
        Finset.inter_subset_right hd), hun, cS]
    have major : ∀ C D : Block, Base C D = Base A B →
        (Monochrome C H ∧ Four C D H X ∧ Three C D H X) →
        (S ∩ C).card + (S ∩ D).card = 5 → 3 ≤ (S ∩ C).card →
        ∃ e ∈ Pack A B H X, e ⊆ S := by
      intro C D heq hd' h5 h3
      by_cases hall : (S ∩ C).powersetCard 3 ⊆ H
      · rcases show (S ∩ C).card = 5 ∨ (S ∩ C).card = 4 ∨ (S ∩ C).card = 3 by omega with
          h | h | h
        · exact False.elim (hd'.1 _ (Finset.mem_powersetCard.mpr
            ⟨Finset.inter_subset_right, h⟩) hall)
        · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (S ∩ D).card = 1 by omega)
          have hmem : b ∈ S ∩ D := by rw [hb]; exact Finset.mem_singleton_self _
          obtain ⟨hbs, hbd⟩ := Finset.mem_inter.mp hmem
          obtain ⟨p, hp, he⟩ := hd'.2.1 _ (Finset.mem_powersetCard.mpr
            ⟨Finset.inter_subset_right, h⟩) hall b hbd
          exact ⟨insert b p, Finset.mem_union.mpr (.inr he), Finset.insert_subset hbs
            ((Finset.mem_powersetCard.mp hp).1.trans Finset.inter_subset_left)⟩
        · have hh := hall (Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, h⟩)
          obtain ⟨e, he⟩ := hd'.2.2 _ hh Finset.inter_subset_right (S ∩ D)
            (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by omega⟩)
          obtain ⟨hex, hes⟩ := Finset.mem_filter.mp he
          exact ⟨e, Finset.mem_union.mpr (.inr hex), hes.trans
            (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)⟩
      · obtain ⟨e, he, hne⟩ := Finset.not_subset.mp hall
        obtain ⟨hes, he3⟩ := Finset.mem_powersetCard.mp he
        refine ⟨e, Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨?_, hne⟩)),
          hes.trans Finset.inter_subset_left⟩
        rw [← heq]
        exact Finset.mem_union.mpr (.inl (Finset.mem_powersetCard.mpr
          ⟨hes.trans Finset.inter_subset_right, he3⟩))
    rcases show 3 ≤ (S ∩ A).card ∨ 3 ≤ (S ∩ B).card by omega with ha | hb
    · exact major A B rfl hf.1 hsum ha
    · exact major B A rev hf.2 (by omega) hb
