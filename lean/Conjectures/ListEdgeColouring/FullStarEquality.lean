import Mathlib

theorem Conjectures.ListEdgeColouring.FullStarEquality : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    (Loop → ∀ S k, Plain S k → (∀ u, (Star S u).card ≤ k) ∧ ∀ e ∈ S, (Link S e).card + 2 ≤ 2*k ∧ ((Link S e).card + 2 = 2*k ↔ Full S k e))) := by
  classical
  intro V E _ ends SetE Color Loop Adj Proper Plain Link Star Par Full hl S k hplain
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
