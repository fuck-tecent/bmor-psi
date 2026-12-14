import Mathlib

theorem Conjectures.ListEdgeColouring.UnchangedListChoice : (by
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
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Untouched : SetE → Lists → E → Color → Prop := fun S L e c => ∃ f, Slide S L e c f (Shift c e (c f)) ∧ L f = L e
    let Dormant : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → Untouched S L e c
    (Loop → ∀ S k L, Core S k L → Rigid S L → ¬ ShortLink S L → Dormant S L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy First
    Best Core Link Shared Only Near Block Moves Shift Rigid ShortLink Slide Untouched Dormant
    hl S k L hcore hrigid hshort
  let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
  let Pal : SetE → Color → V → Finset ℕ := fun T c v => (Star T v).image c
  let Rim : SetE → E → Color → V → Finset ℕ := fun S e c u => Pal (S.erase e) c u
  let Arm : SetE → Lists → E → Color → V → V → E → Prop := fun S L e c u v f =>
    f ∈ S.erase e ∧ u ∈ ends f ∧ c f ∈ Rim S e c u \ Rim S e c v ∧
      Slide S L e c f (Shift c e (c f))
  have info : ∀ e c, Near S L e c → (∀ w ∈ ends e, (Star S w).card = k) ∧
      (∀ f ∈ Link S e, c f ∈ L e) ∧
      (∀ a ∈ L e, 1 ≤ (Block S c e a).card ∧ (Block S c e a).card ≤ 2) := by
    intro e c hnear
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
    exact ⟨full.2, relevant, bound⟩
  have hex := hcore.1.2.1
  have symm : ∀ {f g}, Adj f g → Adj g f := by
    rintro f g ⟨hne, v, hvf, hvg⟩
    exact ⟨hne.symm, v, hvg, hvf⟩
  have update : ∀ e c f d, Slide S L e c f d → Near S L f d := by
    intro e c f d hs
    obtain ⟨hn, hlst, heq, rfl⟩ := hs
    have hb : f ∈ Block S c e (c f) := by rw [heq]; exact Finset.mem_singleton_self _
    have hfS := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    have free : ∀ g ∈ S.erase f, Adj e g → c f ≠ c g := by
      intro g hg hg' hcol
      obtain ⟨hne, hgs⟩ := Finset.mem_erase.mp hg
      have hbg : g ∈ Block S c e (c f) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hgs, hg'⟩, hcol.symm⟩
      rw [heq] at hbg
      exact hne (Finset.mem_singleton.mp hbg)
    refine ⟨hfS, ?_, ?_⟩
    · intro g hg j hj hadj
      dsimp only [Shift]
      by_cases hge : g = e
      · subst g
        rw [Function.update_self, Function.update_of_ne hadj.1.symm]
        exact free j hj hadj
      by_cases hje : j = e
      · subst j
        rw [Function.update_self, Function.update_of_ne hge]
        exact (free g hg (symm hadj)).symm
      rw [Function.update_of_ne hge, Function.update_of_ne hje]
      exact hn.2.1 g (Finset.mem_erase.mpr ⟨hge, (Finset.mem_erase.mp hg).2⟩)
        j (Finset.mem_erase.mpr ⟨hje, (Finset.mem_erase.mp hj).2⟩) hadj
    · intro g hg
      dsimp only [Shift]
      by_cases hge : g = e
      · subst g; rw [Function.update_self]; exact hlst
      · rw [Function.update_of_ne hge]
        exact hn.2.2 g (Finset.mem_erase.mpr ⟨hge, (Finset.mem_erase.mp hg).2⟩)
  have localRim : ∀ e c, Near S L e c → ∀ r ∈ ends e, Rim S e c r ⊆ L e := by
    intro e c hn r hre a ha
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hgs, hrg⟩ := Finset.mem_filter.mp hg
    obtain ⟨hne, hgs'⟩ := Finset.mem_erase.mp hgs
    exact (info e c hn).2.1 g (Finset.mem_filter.mpr ⟨hgs', hne.symm, r, hre, hrg⟩)
  have remote : ∀ e c f d, Near S L e c → Near S L f d → d e ∈ L e →
      (∀ g, g ≠ e → g ≠ f → c g = d g) →
      ∀ r ∈ ends e, r ∉ ends f → Rim S f d r = L e := by
    intro e c f d he hf hde agree r hre hrf
    have star : Star (S.erase f) r = Star S r := by
      ext g
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · rintro ⟨hgs, hrg⟩
        exact ⟨⟨by rintro rfl; exact hrf hrg, hgs⟩, hrg⟩
    have inj : Set.InjOn d ↑(Star (S.erase f) r) := by
      intro g hg j hj heq
      obtain ⟨hgs, hrg⟩ := Finset.mem_filter.mp hg
      obtain ⟨hjs, hrj⟩ := Finset.mem_filter.mp hj
      by_contra hne
      exact hf.2.1 g hgs j hjs ⟨hne, r, hrg, hrj⟩ heq
    have hcard : (Rim S f d r).card = k := by
      dsimp only [Rim, Pal]
      rw [Finset.card_image_of_injOn inj, star]
      exact (info e c he).1 r hre
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, hex e he.1])
    intro a ha
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hgs, hrg⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgf, hgs'⟩ := Finset.mem_erase.mp hgs
    by_cases hge : g = e
    · subst g; exact hde
    rw [← agree g hge hgf]
    exact (info e c he).2.1 g (Finset.mem_filter.mpr ⟨hgs', Ne.symm hge, r, hre, hrg⟩)
  have kept : ∀ e c f d, Near S L e c → Near S L f d → e ≠ f → d e = c f →
      (∀ g, g ≠ e → g ≠ f → c g = d g) →
      ∀ r ∈ ends e, Rim S e c r ⊆ Rim S f d r := by
    intro e c f d he _ hef hde agree r hre a ha
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hgs, hrg⟩ := Finset.mem_filter.mp hg
    obtain ⟨hge, hgs'⟩ := Finset.mem_erase.mp hgs
    by_cases hgf : g = f
    · subst g
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hef, he.1⟩, hre⟩, hde⟩
    · exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hgf, hgs'⟩, hrg⟩, (agree g hge hgf).symm⟩
  have transport : ∀ e c u v f w, ends e = Sym2.mk u v → ends f = Sym2.mk u w →
      Arm S L e c u v f → let d := Shift c e (c f)
      v ≠ w ∧ Rim S f d u = Rim S e c u ∧ Rim S f d v = L e ∧
        Rim S e c w = L f ∧ Rim S e c u ⊆ L f := by
    intro e c u v f w he hf harm d
    have hn := harm.2.2.2.1
    have hn' : Near S L f d := update e c f _ harm.2.2.2
    have hfe := (Finset.mem_erase.mp harm.1).1
    have hde : d e = c f := Function.update_self _ _ _
    have hcf := hn.2.2 f harm.1
    have hde' : d e ∈ L e := by rw [hde]; exact harm.2.2.2.2.1
    have agree : ∀ g, g ≠ e → g ≠ f → c g = d g :=
      fun g hge _ => (Function.update_of_ne hge _ _).symm
    have rev : ∀ g, g ≠ f → g ≠ e → d g = c g :=
      fun g hgf hge => (agree g hge hgf).symm
    have hue : u ∈ ends e := by rw [he]; exact Sym2.mem_mk_left _ _
    have hve : v ∈ ends e := by rw [he]; exact Sym2.mem_mk_right _ _
    have huf : u ∈ ends f := harm.2.1
    have hwf : w ∈ ends f := by rw [hf]; exact Sym2.mem_mk_right _ _
    have hvf : v ∉ ends f := fun h =>
      (Finset.mem_sdiff.mp harm.2.2.1).2 (Finset.mem_image.mpr
        ⟨f, Finset.mem_filter.mpr ⟨harm.1, h⟩, rfl⟩)
    have hvw : v ≠ w := by rintro rfl; exact hvf hwf
    have hwe : w ∉ ends e := by
      rw [he, Sym2.mem_iff]
      rintro (hwu | hwv)
      · exact hl f (hf.symm ▸ (Sym2.mk_isDiag_iff.mpr hwu.symm))
      · exact hvw hwv.symm
    have same := kept e c f d hn hn' hfe.symm hde agree u hue
    exact ⟨hvw, Finset.Subset.antisymm (kept f d e c hn' hn hfe hde.symm rev u huf) same,
      remote e c f d hn hn' hde' agree v hve hvf,
      remote f d e c hn' hn hcf rev w hwf hwe, same.trans (localRim f d hn' u huf)⟩
  have cover : ∀ e c u v, Near S L e c → ends e = Sym2.mk u v →
      L e ⊆ Rim S e c u ∪ Rim S e c v := by
    intro e c u v hnear he a ha
    obtain ⟨f, hf⟩ := Finset.one_le_card.mp ((info e c hnear).2.2 a ha).1
    obtain ⟨hlink, hcf⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfs, hne, w, hwe, hwf⟩ := Finset.mem_filter.mp hlink
    have hmem : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hne.symm, hfs⟩
    rw [he] at hwe
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨f, Finset.mem_filter.mpr ⟨hmem, hwf⟩, hcf⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨f, Finset.mem_filter.mpr ⟨hmem, hwf⟩, hcf⟩))
  have triangle : ∀ e c u v f g, ends e = Sym2.mk u v → Arm S L e c u v f →
      Arm S L e c v u g → Adj f g → L f = L e ∧ L g = L e := by
    intro e c u v f g he hf hg hadj
    obtain ⟨w, hwf, hwg⟩ := hadj.2
    have hwu : w ≠ u := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hg.2.2.1).2
        (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg.1, hwg⟩, rfl⟩)
    have hwv : w ≠ v := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hf.2.2.1).2
        (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf.1, hwf⟩, rfl⟩)
    have hef : ends f = Sym2.mk u w := Sym2.eq_of_ne_mem hwu.symm hf.2.1 hwf
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have heg : ends g = Sym2.mk v w := Sym2.eq_of_ne_mem hwv.symm hg.2.1 hwg
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have he' : ends e = Sym2.mk v u := he.trans Sym2.eq_swap
    obtain ⟨-, -, -, eqf, subf⟩ := transport e c u v f w he hef hf
    obtain ⟨-, -, -, eqg, subg⟩ := transport e c v u g w he' heg hg
    have eq : L f = L g := eqf.symm.trans eqg
    rw [← eq] at subg
    have hn := hf.2.2.2.1
    have sub : L e ⊆ L f :=
      (cover e c u v hn he).trans (Finset.union_subset subf subg)
    have heq : L e = L f := Finset.eq_of_subset_of_card_le sub
      (by rw [hex e hn.1, hex f (Finset.mem_erase.mp hf.1).2])
    exact ⟨heq.symm, eq.symm.trans heq.symm⟩
  have orient : ∀ (u : V) (s : Sym2 V), u ∈ s → ∃ w, s = Sym2.mk u w := by
    intro u s
    induction s using Sym2.inductionOn with
    | _ x y =>
      intro hu
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact ⟨y, rfl⟩
      · exact ⟨x, Sym2.eq_swap⟩
  have armEach : ∀ e c u v, Near S L e c → ends e = Sym2.mk u v →
      (Rim S e c u \ Rim S e c v).card = 1 ∧ ∃ f, Arm S L e c u v f := by
    intro e c u v hnear he
    obtain ⟨hreg, relevant, bound⟩ := info e c hnear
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
      exact hreg w hw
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
    have hdiff : (Rim S e c u \ Rim S e c v).card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff
    have hmem : a ∈ Rim S e c u \ Rim S e c v := by rw [ha]; exact Finset.mem_singleton_self _
    obtain ⟨haU, haV⟩ := Finset.mem_sdiff.mp hmem
    obtain ⟨f, hf, hcf⟩ := Finset.mem_image.mp haU
    obtain ⟨hfs, huf⟩ := Finset.mem_filter.mp hf
    obtain ⟨hne, hfs'⟩ := Finset.mem_erase.mp hfs
    have hfl : f ∈ Link S e := Finset.mem_filter.mpr ⟨hfs', hne.symm, u, hue, huf⟩
    have single : Block S c e (c f) = {f} := by
      ext g
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hcg⟩
        obtain ⟨hgs, hg', w, hwe, hwg⟩ := Finset.mem_filter.mp hg
        have hge : g ∈ S.erase e := Finset.mem_erase.mpr ⟨hg'.symm, hgs⟩
        rw [he] at hwe
        rcases Sym2.mem_iff.mp hwe with hwu | hwv
        · subst w
          by_contra hgf
          exact hnear.2.1 g hge f hfs ⟨hgf, u, hwg, huf⟩ hcg
        · subst w
          exact False.elim (haV (Finset.mem_image.mpr
            ⟨g, Finset.mem_filter.mpr ⟨hge, hwg⟩, hcg.trans hcf⟩))
      · rintro rfl
        exact ⟨hfl, rfl⟩
    exact ⟨hdiff, f, hfs, huf, by rw [hcf]; exact hmem, hnear, relevant f hfl, single, rfl⟩
  intro e c hnear
  obtain ⟨u, v, he⟩ := Sym2.inductionOn (f := fun s => ∃ u v, s = Sym2.mk u v)
    (ends e) (fun u v => ⟨u, v, rfl⟩)
  have he' : ends e = Sym2.mk v u := he.trans Sym2.eq_swap
  obtain ⟨du, f, hf⟩ := armEach e c u v hnear he
  obtain ⟨dv, g, hg⟩ := armEach e c v u hnear he'
  by_cases eqf : L f = L e
  · exact ⟨f, hf.2.2.2, eqf⟩
  by_cases eqg : L g = L e
  · exact ⟨g, hg.2.2.2, eqg⟩
  have nadj : ¬ Adj f g := fun h => eqf (triangle e c u v f g he hf hg h).1
  have missing : ∀ x y p q, ends e = Sym2.mk x y →
      Arm S L e c x y p → Arm S L e c y x q →
      (Rim S e c y \ Rim S e c x).card = 1 → L p ≠ L e → c q ∉ L p := by
    intro x y p q hexy hp hq hdiff hne hmem
    obtain ⟨w, hw⟩ := orient x (ends p) hp.2.1
    have sub := (transport e c x y p w hexy hw hp).2.2.2.2
    have hall : L e ⊆ L p := by
      intro a ha
      rcases Finset.mem_union.mp (cover _ _ _ _ hnear hexy ha) with h1 | h2
      · exact sub h1
      by_cases hx : a ∈ Rim S e c x
      · exact sub hx
      have hax := Finset.mem_sdiff.mpr ⟨h2, hx⟩
      have hsame : a = c q :=
        Finset.card_le_one.mp hdiff.le a hax _ hq.2.2.1
      rw [hsame]; exact hmem
    exact hne (Finset.eq_of_subset_of_card_le hall
      (by rw [hex e hnear.1, hex p (Finset.mem_erase.mp hp.1).2])).symm
  have hgf := missing u v f g he hf hg dv eqf
  have hfg := missing v u g f he' hg hf du eqg
  have hfs := (Finset.mem_erase.mp hf.1).2
  have hgs := (Finset.mem_erase.mp hg.1).2
  have hue : u ∈ ends e := by rw [he]; exact Sym2.mem_mk_left _ _
  have hve : v ∈ ends e := by rw [he]; exact Sym2.mem_mk_right _ _
  exfalso
  apply hshort
  refine ⟨c f, c g, f, e, g, ?_, ?_, ?_, ?_, ?_, nadj⟩
  · exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hfs, hnear.2.2 f hf.1⟩, fun h => hgf (Finset.mem_filter.mp h).2⟩
  · exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hgs, hnear.2.2 g hg.1⟩, fun h => hfg (Finset.mem_filter.mp h).2⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hnear.1, hf.2.2.2.2.1⟩,
      Finset.mem_filter.mpr ⟨hnear.1, hg.2.2.2.2.1⟩⟩
  · exact ⟨(Finset.mem_erase.mp hf.1).1, u, hf.2.1, hue⟩
  · exact ⟨(Finset.mem_erase.mp hg.1).1.symm, v, hve, hg.2.1⟩
