import Mathlib

theorem Conjectures.ListEdgeColouring.OneHoleTransfer : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    (∀ S L e c, Near S L e c → ∀ a ∈ L e, ∀ f, Block S c e a = {f} → Slide S L e c f (Shift c e a) ∧ Near S L f (Shift c e a) ∧ a ∈ L f ∧ Block S (Shift c e a) f a = {e})) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Link Near Block Shift Slide S L e c near a ha f hf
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

