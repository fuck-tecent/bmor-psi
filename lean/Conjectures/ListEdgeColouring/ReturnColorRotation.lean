import Mathlib

theorem Conjectures.ListEdgeColouring.ReturnColorRotation : (by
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
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    (∀ S L m p z, Ring S L m p z → Hist S (p 0) (z 0) (p 0) (z m) ∧ (∀ i, 0 < i → i+1 < m → z m (p i) = z 0 (p (i+1))) ∧ z m (p (m-1)) = z 0 (p 1) ∧ z m (p 1) ≠ z 0 (p 1))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Class Link Near Block Shift Slide Hist Walk Ring S L m p z ring
  have slide_aux {e f : E} {c d : Color} (slide : Slide S L e c f d) :
      Near S L f d ∧ Hist S e c f d ∧ ∃ b, Slide S L f d e b ∧ Set.EqOn b c (↑(S.erase e) : Set E) := by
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
  obtain ⟨⟨near,step,_⟩,big,close,inj⟩ := ring
  have different {i j : ℕ} (hi : i < m) (hj : j < m) (h : i ≠ j) : p i ≠ p j :=
    fun eq => h (inj hi hj eq)
  have stable (i r s : ℕ) (hi : i < m) (hrs : r ≤ s) (hs : s ≤ m)
      (avoid : i < r ∨ s ≤ i) : z s (p i) = z r (p i) := by
    induction s, hrs using Nat.le_induction with
    | base => rfl
    | succ s hrs ih =>
      have hne := different hi (show s < m by omega) (show i ≠ s by omega)
      rw [(step s (by omega)).2.2.2]
      exact (Function.update_of_ne hne _ _).trans (ih (by omega) (by omega))
  have changed (i : ℕ) (hi : i < m) : z (i+1) (p i) = z i (p (i+1)) := by
    rw [(step i hi).2.2.2]
    exact Function.update_self _ _ _
  have middle (i : ℕ) (_hi : 0 < i) (hj : i+1 < m) : z m (p i) = z 0 (p (i+1)) := by
    rw [stable i (i+1) m (by omega) hj.le le_rfl (by omega), changed i (by omega)]
    exact stable (i+1) 0 i hj (Nat.zero_le _) (by omega) (by omega)
  refine ⟨?_,middle,?_,?_⟩
  · have hist (n : ℕ) (hn : n ≤ m) : Hist S (p 0) (z 0) (p n) (z n) := by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro a
        exact (ih (by omega) a).trans ((slide_aux (step n (by omega))).2.1 a)
    have result := hist m le_rfl
    rw [close] at result
    exact result
  · have last := changed (m-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), close] at last
    rw [last, stable 0 1 (m-1) (by omega) (by omega) (by omega) (by omega)]
    exact changed 0 (by omega)
  · rw [middle 1 (by decide) (by omega)]
    have mem : p 2 ∈ Block S (z 1) (p 1) (z 1 (p 2)) := by
      have eq := (step 1 (by omega)).2.2.1
      exact eq.symm ▸ Finset.mem_singleton_self _
    have adj := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2
    have he (i : ℕ) (hi : i < m) (h : i ≠ 0) : p i ∈ S.erase (p 0) :=
      Finset.mem_erase.mpr ⟨different hi (by omega) h, (near i hi.le).1⟩
    exact ((near 0 (by omega)).2.1 _ (he 1 (by omega) (by decide)) _
      (he 2 (by omega) (by decide)) adj).symm

