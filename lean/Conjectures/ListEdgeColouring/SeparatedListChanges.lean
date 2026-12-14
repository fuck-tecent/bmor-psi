import Mathlib

theorem Conjectures.ListEdgeColouring.SeparatedListChanges : (by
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
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Untouched : SetE → Lists → E → Color → Prop := fun S L e c => ∃ f, Slide S L e c f (Shift c e (c f)) ∧ L f = L e
    let Dormant : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → Untouched S L e c
    let Calm : SetE → Lists → Prop := fun S L => ∀ e c f d g b, Slide S L e c f d → Slide S L f d g b → e ≠ g → L e = L f ∨ L f = L g
    (∀ S L, Rigid S L → Dormant S L → Calm S L ∧ ∀ m p z, Walk S L m p z → 2*((Finset.range m).filter (fun i => L (p i) ≠ L (p (i+1)))).card ≤ m+1)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Link Near Block Moves Shift Rigid Slide Walk
    Untouched Dormant Calm S L hrigid hdorm
  have symm : ∀ {f g}, Adj f g → Adj g f := by
    rintro f g ⟨hne, v, hvf, hvg⟩
    exact ⟨hne.symm, v, hvg, hvf⟩
  have calm : Calm S L := by
    intro e c f d g b h1 h2 heg
    have old := h1.1
    have middle := h2.1
    have hde : d e = c f := by rw [h1.2.2.2]; exact Function.update_self _ _ _
    have hblock : f ∈ Block S c e (c f) := by
      rw [h1.2.2.1]; exact Finset.mem_singleton_self _
    obtain ⟨hfs, hefa⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hblock).1
    have hfer : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hefa.1.symm, hfs⟩
    have reverses : Block S d f (d e) = {e} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hlink, heq⟩
        obtain ⟨hjs, hfj⟩ := Finset.mem_filter.mp hlink
        by_contra hje
        have hj : j ∈ S.erase e := Finset.mem_erase.mpr ⟨hje, hjs⟩
        have hdj : d j = c j := by rw [h1.2.2.2]; exact Function.update_of_ne hje _ _
        exact old.2.1 f hfer j hj hfj (hde.symm.trans (heq.symm.trans hdj))
      · rintro rfl
        exact ⟨Finset.mem_filter.mpr ⟨old.1, symm hefa⟩, rfl⟩
    have rev : Slide S L f d e (Shift d f (d e)) :=
      ⟨middle, by rw [hde]; exact old.2.2 f hfer, reverses, rfl⟩
    have move : ∀ x y, Slide S L f d x y → d x ∈ Moves S L f d := by
      intro x y h
      exact Finset.mem_filter.mpr ⟨h.2.1, by rw [h.2.2.1, Finset.card_singleton]⟩
    have uniq : ∀ x y j z, Slide S L f d x y → Slide S L f d j z → d x = d j → x = j := by
      intro x y j z hx hj heq
      have hh := hx.2.2.1
      rw [heq, hj.2.2.1, Finset.singleton_inj] at hh
      exact hh.symm
    have hne : d e ≠ d g := fun h => heg (uniq e _ g _ rev h2 h)
    have hsub : ({d e, d g} : Finset ℕ) ⊆ Moves S L f d :=
      Finset.insert_subset (move e _ rev) (Finset.singleton_subset_iff.mpr (move g _ h2))
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [hrigid f d middle, Finset.card_pair hne])
    obtain ⟨r, hr, hrl⟩ := hdorm f d middle
    have hmr := move r _ hr
    rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hmr
    rcases hmr with h | h
    · rw [uniq r _ e _ hr rev h] at hrl
      exact .inl hrl
    · rw [uniq r _ g _ hr h2 h] at hrl
      exact .inr hrl.symm
  refine ⟨calm, ?_⟩
  intro m p z hw
  let T := (Finset.range m).filter (fun i => L (p i) ≠ L (p (i+1)))
  have sep : Disjoint T (T.image Nat.succ) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
    obtain ⟨him, hne⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjm, hne'⟩ := Finset.mem_filter.mp hj
    have hlt := Finset.mem_range.mp him
    have hlt' := Finset.mem_range.mp hjm
    have h := calm _ _ _ _ _ _ (hw.2.1 i hlt) (hw.2.1 (i+1) hlt') (hw.2.2 i (by omega))
    exact h.elim hne hne'
  have bound : T ∪ T.image Nat.succ ⊆ Finset.range (m+1) := by
    intro j hj
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hj with hj' | hj'
    · have := Finset.mem_range.mp (Finset.mem_filter.mp hj').1
      omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      omega
  have result := Finset.card_le_card bound
  rw [Finset.card_union_of_disjoint sep, Finset.card_image_of_injective _ Nat.succ_injective,
    Finset.card_range, ← two_mul] at result
  exact result
