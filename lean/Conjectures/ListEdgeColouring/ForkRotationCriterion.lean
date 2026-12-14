import Mathlib

theorem Conjectures.ListEdgeColouring.ForkRotationCriterion : (by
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
    let Fork : SetE → Lists → E → Color → V → E → E → Prop := fun S L e c u f g => f ≠ g ∧ u ∈ ends e ∧ u ∈ ends f ∧ u ∈ ends g ∧ Slide S L e c f (Shift c e (c f)) ∧ Slide S L e c g (Shift c e (c g))
    let Accept : SetE → Lists → E → Color → E → E → Prop := fun S L e c f g => c g ∈ L f ∧ Block (S.erase e) c f (c g) = {g}
    let Rotate : SetE → Lists → E → Color → E → E → Prop := fun S L e c f g => ∃ d b a, Slide S L e c f d ∧ Slide S L f d g b ∧ Slide S L g b e a ∧ Near S L e a ∧ a f = c g ∧ a g = c f ∧ Hist S e c e a
    (∀ S L e c u f g, Fork S L e c u f g → (Rotate S L e c f g ↔ Accept S L e c f g ∧ Accept S L e c g f))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Class Link Near Block Shift Slide Hist Fork Accept Rotate S L e c u f g fork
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
  obtain ⟨fg,ue,uf,ug,sf,sg⟩ := fork
  let d := Shift c e (c f)
  let b := Shift d f (c g)
  have adjfg : Adj f g := ⟨fg,u,uf,ug⟩
  have adjgf : Adj g f := ⟨fg.symm,u,ug,uf⟩
  have fe : f ∈ S.erase e := by
    have h : f ∈ Block S c e (c f) := by rw [sf.2.2.1]; exact Finset.mem_singleton_self _
    obtain ⟨fs,adj⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
    exact Finset.mem_erase.mpr ⟨adj.1.symm,fs⟩
  have ge : g ∈ S.erase e := by
    have h : g ∈ Block S c e (c g) := by rw [sg.2.2.1]; exact Finset.mem_singleton_self _
    obtain ⟨gs,adj⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
    exact Finset.mem_erase.mpr ⟨adj.1.symm,gs⟩
  have hfe := (Finset.mem_erase.mp fe).1
  have hge := (Finset.mem_erase.mp ge).1
  have diff := sf.1.2.1 f fe g ge adjfg
  have de : d e = c f := Function.update_self _ _ _
  have dx {x : E} (hx : x ≠ e) : d x = c x := Function.update_of_ne hx _ _
  have dg := dx hge
  have bf : b f = c g := Function.update_self _ _ _
  have bx {x : E} (hx : x ≠ f) : b x = d x := Function.update_of_ne hx _ _
  have be : b e = c f := (bx hfe.symm).trans de
  have first : Block S d f (c g) = Block (S.erase e) c f (c g) := by
    ext x
    unfold Block Link
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_erase]
    by_cases xe : x = e
    · subst x
      simp [de, diff]
    · simp [dx xe, xe]
  have second : Block S b g (c f) = {e} ↔ Block (S.erase e) c g (c f) = {f} := by
    constructor
    · intro eq
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro mem
        obtain ⟨hx,hxc⟩ := Finset.mem_filter.mp mem
        obtain ⟨hx',adj⟩ := Finset.mem_filter.mp hx
        obtain ⟨xe,xs⟩ := Finset.mem_erase.mp hx'
        by_contra xf
        have hit : x ∈ Block S b g (c f) := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨xs,adj⟩, (bx xf).trans ((dx xe).trans hxc)⟩
        rw [eq] at hit
        exact xe (Finset.mem_singleton.mp hit)
      · rintro rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨fe,adjgf⟩,rfl⟩
    · intro eq
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro mem
        obtain ⟨hx,hxc⟩ := Finset.mem_filter.mp mem
        obtain ⟨xs,adj⟩ := Finset.mem_filter.mp hx
        by_contra xe
        have xf : x ≠ f := by
          rintro rfl
          exact diff (hxc.symm.trans bf)
        have hit : x ∈ Block (S.erase e) c g (c f) := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨xe,xs⟩,adj⟩,
            ((bx xf).trans (dx xe)).symm.trans hxc⟩
        rw [eq] at hit
        exact xf (Finset.mem_singleton.mp hit)
      · rintro rfl
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨sf.1.1, ⟨hge,u,ug,ue⟩⟩,be⟩
  constructor
  · rintro ⟨d',b',a',h1,h2,h3,_⟩
    have dd : d' = d := h1.2.2.2
    rw [dd] at h2
    have bb : b' = b := by rw [h2.2.2.2, dg]
    rw [bb] at h3
    have acc := h2.2.1
    have loc := h2.2.2.1
    have acc' := h3.2.1
    have loc' := h3.2.2.1
    rw [dg] at acc
    rw [dg, first] at loc
    rw [be] at acc' loc'
    exact ⟨⟨acc,loc⟩,⟨acc',second.mp loc'⟩⟩
  · rintro ⟨⟨ac,hc⟩,⟨ac',hc'⟩⟩
    obtain ⟨nd,hd,_⟩ := slide_aux sf
    have h2 : Slide S L f d g b :=
      ⟨nd, by rw [dg]; exact ac, by rw [dg, first]; exact hc, by rw [dg]⟩
    obtain ⟨nb,hb,_⟩ := slide_aux h2
    let a := Shift b g (c f)
    have h3 : Slide S L g b e a :=
      ⟨nb, by rw [be]; exact ac', by rw [be]; exact second.mpr hc', by rw [be]⟩
    obtain ⟨na,ha,_⟩ := slide_aux h3
    refine ⟨d,b,a,sf,h2,h3,na,?_,?_,fun i => (hd i).trans ((hb i).trans (ha i))⟩
    · exact (Function.update_of_ne fg _ _).trans bf
    · exact Function.update_self _ _ _

