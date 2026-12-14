import Mathlib

private theorem auxMobilityFloor : (by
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
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    (Loop → ∀ S k L e c, Bad S k L → Near S L e c → 2 ≤ (Moves S L e c).card ∧ ((Moves S L e c).card = 2 ↔ Full S k e ∧ ∀ f ∈ Link S e, c f ∈ L e))) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Link Star Near
    Block Moves Par Full hl S k L e c hbad hnear
  have balance : (Moves S L e c).card + ((Link S e).filter (fun f => c f ∈ L e)).card = 2*k := by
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
  refine ⟨by omega, ?_⟩
  constructor
  · intro h
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨hiff.mp (by omega), ?_⟩
    intro f hf
    rw [← heq] at hf
    exact (Finset.mem_filter.mp hf).2
  · rintro ⟨hfull, hall⟩
    have heq := hiff.mpr hfull
    rw [Finset.filter_true_of_mem hall] at balance
    omega


private theorem auxOneHoleTransfer : (by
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



private theorem extendWalk : (by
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
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    (Loop → ∀ S k L, Bad S k L → ∀ e c, Near S L e c → ∀ m : ℕ, ∃ p z, Walk S L m p z ∧ p 0 = e ∧ z 0 = c)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Link Near Block Shift Slide Walk hl S k L bad e c he m
  induction m with
  | zero =>
    refine ⟨fun _ => e, fun _ => c, ⟨fun _ _ => he, ?_, ?_⟩, rfl, rfl⟩
    · intro _ h
      omega
    · intro _ h
      omega
  | succ m ih =>
    obtain ⟨p, z, w, hp, hz⟩ := ih
    have hn := w.1 m le_rfl
    let A := (L (p m)).filter (fun a => (Block S (z m) (p m) a).card = 1)
    have hA : 1 < A.card := (auxMobilityFloor V E ends hl S k L (p m) (z m) bad hn).1
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hA
    obtain ⟨a, ha, avoid⟩ : ∃ a ∈ A, a ≠ z m (p (m - 1)) := by
      by_cases h : b = z m (p (m - 1))
      · exact ⟨d, hd, fun q => hbd (h.trans q.symm)⟩
      · exact ⟨b, hb, h⟩
    obtain ⟨haL, hb1⟩ := Finset.mem_filter.mp ha
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hb1
    have hmf : f ∈ Block S (z m) (p m) a := by rw [hf]; exact Finset.mem_singleton_self f
    have hne : p (m-1) ≠ f := by
      intro eq
      apply avoid
      rw [eq]
      exact (Finset.mem_filter.mp hmf).2.symm
    obtain ⟨slide, near, _⟩ := auxOneHoleTransfer V E ends S L (p m) (z m) hn a haL f hf
    refine ⟨Function.update p (m+1) f, Function.update z (m+1) (Shift (z m) (p m) a), ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i h
        by_cases hi : i = m+1
        · subst i
          simpa only [Function.update_self] using near
        · simp only [Function.update_of_ne hi]
          exact w.1 i (by omega)
      · intro i h
        have hi : i ≠ m+1 := by omega
        rw [Function.update_of_ne hi, Function.update_of_ne hi]
        by_cases hit : i = m
        · subst i
          simpa only [Function.update_self] using slide
        · have ht : i+1 ≠ m+1 := by omega
          simp only [Function.update_of_ne ht]
          exact w.2.1 i (by omega)
      · intro i h
        have hi : i ≠ m+1 := by omega
        rw [Function.update_of_ne hi]
        by_cases ht : i+2 = m+1
        · rw [ht, Function.update_self, show i = m-1 by omega]
          exact hne
        · rw [Function.update_of_ne ht]
          exact w.2.2 i (by omega)
    · simpa only [Function.update_of_ne (show 0 ≠ m+1 by omega)] using hp
    · simpa only [Function.update_of_ne (show 0 ≠ m+1 by omega)] using hz

private theorem auxSimpleReturnSegment : (by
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
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    (Loop → ∀ S k L, Core S k L → ∃ m p z, Ring S L m p z ∧ m ≤ S.card)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Link Near Block Shift Slide Walk Ring
    hloop S k L hcore
  obtain ⟨c, pc, cc⟩ := hcore.1.1
  have hne : S.Nonempty := by
    by_contra hn
    exact hcore.1.2.2 ⟨c, pc, fun e he => (hn ⟨e, he⟩).elim⟩
  obtain ⟨e, he⟩ := hne
  have hsub : S.erase e ⊆ S := Finset.erase_subset _ _
  have hdel : Sol (S.erase e) L := by
    by_contra h
    exact hcore.2.1 (S.erase e) k L (.inr ⟨rfl, Finset.card_erase_lt_of_mem he⟩)
      ⟨⟨c, fun f hf g hg => pc f (hsub hf) g (hsub hg),
        le_trans (Finset.card_le_card (Finset.image_subset_image hsub)) cc⟩,
        fun f hf => hcore.1.2.1 f (hsub hf), h⟩
  obtain ⟨d, hd⟩ := hdel
  obtain ⟨p, z, hw, _, _⟩ := extendWalk V E ends hloop S k L hcore.1 e d ⟨he, hd⟩ S.card
  have step : ∀ i < S.card, p i ≠ p (i+1) := by
    intro i hi
    have slide := hw.2.1 i hi
    have hmem : p (i+1) ∈ Block S (z i) (p i) (z i (p (i+1))) := by
      have hblock : Block S (z i) (p i) (z i (p (i+1))) = {p (i+1)} := slide.2.2.1
      rw [hblock]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.1
  let Rep : ℕ → Prop := fun n => n ≤ S.card ∧ ∃ i < n, p i = p n
  have repeated : ∃ n, Rep n := by
    by_contra h
    have hmaps : ∀ i ∈ Finset.range (S.card+1), p i ∈ S := by
      intro i hi
      exact (hw.1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
    have hinj : Set.InjOn p ↑(Finset.range (S.card+1)) := by
      intro i hi j hj hij
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (h ⟨j, hj', i, lt, hij⟩).elim
      · exact eq
      · exact (h ⟨i, hi', j, gt, hij.symm⟩).elim
    have hbad := Finset.card_le_card_of_injOn p hmaps hinj
    rw [Finset.card_range] at hbad
    omega
  let n := Nat.find repeated
  have hrep : Rep n := Nat.find_spec repeated
  obtain ⟨hn, i, hi, hpi⟩ := hrep
  have early : ∀ r < n, ∀ s < n, p r = p s → r = s := by
    intro r hr s hs hrs
    rcases lt_trichotomy r s with lt | eq | gt
    · exact (Nat.find_min repeated hs ⟨hs.le.trans hn, r, lt, hrs⟩).elim
    · exact eq
    · exact (Nat.find_min repeated hr ⟨hr.le.trans hn, s, gt, hrs.symm⟩).elim
  let m := n - i
  have hlen : 3 ≤ m := by
    by_contra h
    have hcases : n = i+1 ∨ n = i+2 := by omega
    rcases hcases with h1 | h2
    · exact step i (by omega) (h1 ▸ hpi)
    · exact hw.2.2 i (by omega) (h2 ▸ hpi)
  refine ⟨m, (fun j => p (i+j)), (fun j => z (i+j)), ⟨⟨?_, ?_, ?_⟩, hlen, ?_, ?_⟩, by omega⟩
  · intro j hj
    exact hw.1 (i+j) (by omega)
  · intro j hj
    exact hw.2.1 (i+j) (by omega)
  · intro j hj
    exact hw.2.2 (i+j) (by omega)
  · dsimp only
    rw [show i + m = n by omega, Nat.add_zero]
    exact hpi.symm
  · intro r hr s hs hrs
    change r < m at hr
    change s < m at hs
    exact Nat.add_left_cancel (early (i+r) (by omega) (i+s) (by omega) hrs)

private theorem auxReturnColorRotation : (by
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

theorem Conjectures.ListEdgeColouring.RotatingHoleWitness : (by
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
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    let Orbit : SetE → Lists → Prop := fun S L => ∃ (m : ℕ) (p : ℕ → E) (z : ℕ → Color), Ring S L m p z ∧ Hist S (p 0) (z 0) (p 0) (z m) ∧ (∀ i, 0 < i → i+1 < m → z m (p i) = z 0 (p (i+1))) ∧ z m (p (m-1)) = z 0 (p 1) ∧ (∀ i, 0 < i → i < m → z m (p i) ≠ z 0 (p i)) ∧ z 0 (p 1) ∈ L (p 0) ∩ L (p 1) ∩ L (p (m-1))
    (Loop → ∀ S k L, Core S k L → Orbit S L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Class Link Near Block Shift Slide Hist Walk Ring Orbit hl S k L core
  obtain ⟨m, p, z, ring, _⟩ := auxSimpleReturnSegment V E ends hl S k L core
  change Ring S L m p z at ring
  obtain ⟨hist, rotate, last, _⟩ := auxReturnColorRotation V E ends S L m p z ring
  obtain ⟨walk, hm, ret, inj⟩ := ring
  have hi : ∀ i, 0 < i → i < m → p i ∈ S.erase (p 0) := by
    intro i hi him
    refine Finset.mem_erase.mpr ⟨?_, (walk.1 i him.le).1⟩
    intro eq
    have : i = 0 := inj (show i < m from him) (show 0 < m by omega) eq
    omega
  have adj : ∀ i, i < m → Adj (p i) (p (i+1)) := by
    intro i h
    have link : p (i+1) ∈ Block S (z i) (p i) (z i (p (i+1))) := by
      rw [(walk.2.1 i h).2.2.1]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp link).1).2
  have ne : ∀ i, 0 < i → i < m → z m (p i) ≠ z 0 (p i) := by
    intro i hpos him
    by_cases h : i+1 < m
    · rw [rotate i hpos h]
      exact ((walk.1 0 (Nat.zero_le _)).2.1 _ (hi i hpos him) _ (hi (i+1) (by omega) h) (adj i him)).symm
    · have hlast : i = m-1 := by omega
      have hnext : i+1 = m := by omega
      have ai := adj i him
      rw [hnext, ret] at ai
      rw [show z m (p i) = z 0 (p 1) by rw [hlast, last]]
      intro eq
      have back : Adj (p 0) (p i) := by
        obtain ⟨ha, v, hv, hv'⟩ := ai
        exact ⟨ha.symm, v, hv', hv⟩
      have mem : p i ∈ Block S (z 0) (p 0) (z 0 (p 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(walk.1 i him.le).1, back⟩, eq.symm⟩
      rw [(walk.2.1 0 (by omega)).2.2.1] at mem
      have eq1 : p i = p 1 := Finset.mem_singleton.mp mem
      have : i = 1 := inj (show i < m from him) (show 1 < m by omega) eq1
      omega
  have h0 : z 0 (p 1) ∈ L (p 0) := (walk.2.1 0 (by omega)).2.1
  have h1 : z 0 (p 1) ∈ L (p 1) := (walk.1 0 (Nat.zero_le _)).2.2 _ (hi 1 (by omega) (by omega))
  have hlast : z 0 (p 1) ∈ L (p (m-1)) := by
    rw [← last]
    apply (walk.1 m le_rfl).2.2
    rw [ret]
    exact hi (m-1) (by omega) (by omega)
  exact ⟨m, p, z, ⟨walk, hm, ret, inj⟩, hist, rotate, last, ne, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0,h1⟩, hlast⟩⟩
