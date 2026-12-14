import Mathlib

private theorem auxRigidStarPattern : (by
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
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    (Loop → ∀ S k L, Core S k L → Rigid S L → Reg S k ∧ ∀ e c, Near S L e c → ∀ f ∈ Link S e, c f ∈ L e)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy First
    Best Core Link Star Near Block Moves Rigid Par Full Reg hl S k L hcore hrigid
  have hbad := hcore.1
  have mobility : ∀ e c, Near S L e c → 2 ≤ (Moves S L e c).card ∧
      ((Moves S L e c).card = 2 ↔ Full S k e ∧ ∀ f ∈ Link S e, c f ∈ L e) := by
    intro e c hnear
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
  have deletion : ∀ e ∈ S, ∃ c, Near S L e c := by
    intro e he
    have cut : ¬ Bad (S.erase e) k L :=
      hcore.2.1 _ k L (.inr ⟨rfl, Finset.card_erase_lt_of_mem he⟩)
    have sol : Sol (S.erase e) L := by
      by_contra hn
      refine cut ⟨?_, ?_, hn⟩
      · obtain ⟨c, hc, hcard⟩ := hbad.1
        refine ⟨c, ?_, (Finset.card_le_card
          (Finset.image_subset_image (Finset.erase_subset _ _))).trans hcard⟩
        intro f hf g hg hfg
        exact hc f (Finset.mem_erase.mp hf).2 g (Finset.mem_erase.mp hg).2 hfg
      · intro f hf
        exact hbad.2.1 f (Finset.mem_erase.mp hf).2
    obtain ⟨c, hc⟩ := sol
    exact ⟨c, he, hc⟩
  constructor
  · intro e he
    obtain ⟨c, hnear⟩ := deletion e he
    exact ((mobility e c hnear).2.mp (hrigid e c hnear)).1
  · intro e c hnear
    exact ((mobility e c hnear).2.mp (hrigid e c hnear)).2


theorem Conjectures.ListEdgeColouring.RigidRemovableFactor : (by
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
    let Match : SetE → Prop := fun D => ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Floor : SetE → ℕ → Prop := fun S k => ∀ D ⊆ S, Match D → Plain (S \ D) (k-1) → (∀ e ∈ S, ∀ v ∈ ends e, ∃! f, f ∈ D ∧ v ∈ ends f) ∧ k*D.card = S.card
    (Loop → ∀ S k L, Core S k L → Rigid S L → Floor S k)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy
    First Best Core Link Match Near Block Moves Rigid Floor hl S k L core rigid D hD matchD hplain
  obtain ⟨c, hc, hcard⟩ := hplain
  let U := S.biUnion fun e => (ends e).toFinset
  let star (T : SetE) (v : V) := T.filter fun e => v ∈ ends e
  have reg := (auxRigidStarPattern V E ends hl S k L core rigid).1
  have size (v : V) (hv : v ∈ U) : (star S v).card = k := by
    obtain ⟨e, he, hh⟩ := Finset.mem_biUnion.mp hv
    exact (reg e he).2 v (Sym2.mem_toFinset.mp hh)
  have cover (v : V) (hv : v ∈ U) : ∃! e, e ∈ D ∧ v ∈ ends e := by
    have hex : ∃ e ∈ D, v ∈ ends e := by
      by_contra! hn
      have sub : star S v ⊆ S \ D := by
        intro e he
        obtain ⟨hes, hev⟩ := Finset.mem_filter.mp he
        exact Finset.mem_sdiff.mpr ⟨hes, fun hed => hn e hed hev⟩
      have inj : Set.InjOn c (↑(star S v) : Set E) := by
        intro e he f hf eq
        by_contra ne
        exact hc e (sub he) f (sub hf)
          ⟨ne, v, (Finset.mem_filter.mp he).2, (Finset.mem_filter.mp hf).2⟩ eq
      have hle := (Finset.card_le_card (Finset.image_subset_image (f := c) sub)).trans hcard
      obtain ⟨e, he, hh⟩ := Finset.mem_biUnion.mp hv
      have hpos : 0 < (star S v).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hh⟩⟩
      rw [Finset.card_image_of_injOn inj] at hle
      have eq := size v hv
      omega
    obtain ⟨e, he, hev⟩ := hex
    refine ⟨e, ⟨he, hev⟩, ?_⟩
    rintro f ⟨hf, hfv⟩
    by_contra ne
    exact matchD f hf e he ⟨ne, v, hfv, hev⟩
  refine ⟨fun e he v hv => cover v (Finset.mem_biUnion.mpr
    ⟨e, he, Sym2.mem_toFinset.mpr hv⟩), ?_⟩
  have count (T : SetE) (hT : T ⊆ S) :
      (∑ v ∈ U, (star T v).card) = 2 * T.card := by
    calc
      _ = ∑ e ∈ T, ∑ v ∈ U, if v ∈ ends e then (1 : ℕ) else 0 := by
        simp only [star, Finset.card_filter]
        rw [Finset.sum_comm]
      _ = ∑ _e ∈ T, 2 := by
        refine Finset.sum_congr rfl ?_
        intro e he
        have hs : (ends e).toFinset ⊆ U := fun v hv =>
          Finset.mem_biUnion.mpr ⟨e, hT he, hv⟩
        have heq : (U.filter (fun v => v ∈ ends e)) = (ends e).toFinset := by
          ext v
          rw [Finset.mem_filter]
          exact ⟨fun h => Sym2.mem_toFinset.mpr h.2, fun h => ⟨hs h, Sym2.mem_toFinset.mp h⟩⟩
        rw [← Finset.card_filter, heq, Sym2.card_toFinset_of_not_isDiag _ (hl e)]
      _ = _ := by simp [mul_comm]
  have unique (v : V) (hv : v ∈ U) : (star D v).card = 1 := by
    obtain ⟨e, he, hu⟩ := cover v hv
    have h : star D v = {e} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr he, fun f hf => hu f (Finset.mem_filter.mp hf)⟩
    rw [h, Finset.card_singleton]
  have h : 2 * (k * D.card) = 2 * S.card := by
    rw [mul_left_comm, ← count D hD, ← count S (Finset.Subset.refl S), Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => by rw [unique v hv, mul_one, size v hv]
  omega
