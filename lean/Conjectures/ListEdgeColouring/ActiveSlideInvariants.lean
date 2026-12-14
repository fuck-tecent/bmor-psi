import Mathlib

theorem Conjectures.ListEdgeColouring.ActiveSlideInvariants : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    (∀ S L e c f d, Slide S L e c f d → Near S L f d ∧ Hist S e c f d ∧ ∃ b, Slide S L f d e b ∧ Set.EqOn b c (↑(S.erase e) : Set E))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Class Link Near Block Shift Slide Hist S L e c f d slide
  have transfer (a : ℕ) (near : Near S L e c) (ha : a ∈ L e) (hf : Block S c e a = {f}) :
      Slide S L e c f (Shift c e a) ∧ Near S L f (Shift c e a) ∧ a ∈ L f ∧
      Block S (Shift c e a) f a = {e} := by
    have adj_symm {u v : E} (h : Adj u v) : Adj v u := by
      obtain ⟨hn, w, hu, hv⟩ := h
      exact ⟨hn.symm, w, hv, hu⟩
    have single : f ∈ Block S c e a := by rw [hf]; exact Finset.mem_singleton_self _
    obtain ⟨hl, hfa⟩ := Finset.mem_filter.mp single
    obtain ⟨fs, ef⟩ := Finset.mem_filter.mp hl
    have fe : f ∈ S.erase e := Finset.mem_erase.mpr ⟨ef.1.symm, fs⟩
    have shift_e : Shift c e a e = a := Function.update_self _ _ _
    have shift_x {x : E} (hne : x ≠ e) : Shift c e a x = c x :=
      Function.update_of_ne hne _ _
    have distinct (x : E) (hx : x ∈ S.erase f) (h : Adj e x) :
        Shift c e a e ≠ Shift c e a x := by
      rw [shift_e, shift_x h.1.symm]
      intro heq
      have hm : x ∈ Block S c e a := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_erase.mp hx).2, h⟩, heq.symm⟩
      rw [hf] at hm
      exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp hm)
    refine ⟨⟨near, hfa.symm ▸ ha, by rw [hfa, hf], by rw [hfa]⟩,
      ⟨fs, ?_, ?_⟩, hfa ▸ near.2.2 f fe, ?_⟩
    · intro x hx y hy adj
      by_cases hxe : x = e
      · subst x
        exact distinct y hy adj
      by_cases hye : y = e
      · subst y
        exact (distinct x hx (adj_symm adj)).symm
      rw [shift_x hxe, shift_x hye]
      exact near.2.1 x (Finset.mem_erase.mpr ⟨hxe, (Finset.mem_erase.mp hx).2⟩)
        y (Finset.mem_erase.mpr ⟨hye, (Finset.mem_erase.mp hy).2⟩) adj
    · intro x hx
      by_cases he : x = e
      · subst x
        rwa [shift_e]
      rw [shift_x he]
      exact near.2.2 x (Finset.mem_erase.mpr ⟨he, (Finset.mem_erase.mp hx).2⟩)
    · ext x
      rw [Finset.mem_singleton]
      constructor
      · intro hm
        obtain ⟨hlink, hx⟩ := Finset.mem_filter.mp hm
        obtain ⟨hxs, hfx⟩ := Finset.mem_filter.mp hlink
        by_contra hne
        rw [shift_x hne] at hx
        exact near.2.1 f fe x (Finset.mem_erase.mpr ⟨hne, hxs⟩) hfx (hfa.trans hx.symm)
      · rintro rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨near.1, adj_symm ef⟩, shift_e⟩
  obtain ⟨near, ha, block, rfl⟩ := slide
  obtain ⟨_, nnew, hlf, rev⟩ := transfer (c f) near ha block
  have mem : f ∈ Block S c e (c f) := by rw [block]; exact Finset.mem_singleton_self _
  have hfe := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.1.symm
  let d := Shift c e (c f)
  have de : d e = c f := Function.update_self _ _ _
  have dx {x : E} (hx : x ≠ e) : d x = c x := Function.update_of_ne hx _ _
  have bf : d e ∈ L f := by rw [de]; exact hlf
  have br : Block S d f (d e) = {e} := by rw [de]; exact rev
  refine ⟨nnew, ?_, Shift d f (d e), ⟨nnew, bf, br, rfl⟩, ?_⟩
  · intro a
    let U := Class S d a
    have left : Class (S.erase e) c a = U.erase e := by
      ext x
      by_cases h : x = e
      · subst x
        simp [Class]
      · simp [Class, U, h, dx h]
    have right : Class (S.erase f) d a = U.erase f := by
      ext x
      simp [Class, U, and_assoc]
    have hm : e ∈ U ↔ f ∈ U := by
      unfold U Class
      rw [Finset.mem_filter, Finset.mem_filter, de, dx hfe, and_iff_right near.1,
        and_iff_right nnew.1]
    change (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    rw [left, right]
    by_cases h : e ∈ U
    · rw [Finset.card_erase_of_mem h, Finset.card_erase_of_mem (hm.mp h)]
    · rw [Finset.erase_eq_of_notMem h, Finset.erase_eq_of_notMem (mt hm.mpr h)]
  · intro x hx
    have hx' := (Finset.mem_erase.mp hx).1
    by_cases h : x = f
    · subst x
      exact (Function.update_self _ _ _).trans de
    · exact (Function.update_of_ne h _ _).trans (dx hx')

