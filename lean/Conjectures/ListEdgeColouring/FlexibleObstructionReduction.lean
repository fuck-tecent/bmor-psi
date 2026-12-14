import Mathlib
import Conjectures.ListEdgeColouring.FlexibleObstructionReduction.Screen

private theorem pulseTest_aux : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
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
    let PulseTest : SetE → Lists → Prop := fun S L => ∀ e ∈ S, ∀ b ∈ L e, ∀ a : ℕ, a ∉ L e → (Supp S L b).card ≤ (Supp S L a).card → ∃ c, Near S L e c ∧ Block S c e a = ∅
    (∀ S k L, Core S k L → PulseTest S L)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Link Near Block PulseTest
    S k L hcore e he b hb a ha hle
  have hba : b ≠ a := fun h => ha (h ▸ hb)
  let M : Lists := fun f => if f = e then insert a ((L e).erase b) else L f
  have hM : Exact S k M := by
    intro f hf
    by_cases hfe : f = e
    · subst f
      have ha' : a ∉ (L e).erase b := fun h => ha (Finset.mem_of_mem_erase h)
      simp only [M, ite_eq_left rfl, Finset.card_insert_of_notMem ha']
      rw [Finset.card_erase_add_one hb]
      exact hcore.1.2.1 e he
    · simpa only [M, ite_eq_right hfe] using hcore.1.2.1 f hf
  let P := insert a (insert b (S.biUnion L ∪ S.biUnion M))
  have haP : a ∈ P := Finset.mem_insert_self _ _
  have hbP : b ∈ P.erase a := by simp [P, hba]
  have energy (T : Lists) (hT : ∀ f ∈ S, T f ⊆ P) :
      Energy S T = (Supp S T a).card ^ 2 + ((Supp S T b).card ^ 2 +
        ∑ t ∈ (P.erase a).erase b, (Supp S T t).card ^ 2) := by
    rw [Finset.add_sum_erase _ (fun t => (Supp S T t).card ^ 2) hbP, Finset.add_sum_erase _ (fun t => (Supp S T t).card ^ 2) haP]
    calc
      _ = ∑ f ∈ S, ∑ t ∈ P, if t ∈ T f then (Supp S T t).card else 0 := by
        refine Finset.sum_congr rfl ?_
        intro f hf
        rw [← Finset.sum_filter]
        have eq : P.filter (fun t => t ∈ T f) = T f := by
          ext t
          exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
            Finset.mem_filter.mpr ⟨hT f hf h, h⟩⟩
        rw [eq]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro t _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  have haeq : Supp S M a = insert e (Supp S L a) := by
    ext f
    by_cases hfe : f = e
    · subst f; simp [Supp, SetE, M, he]
    · simp [Supp, SetE, M, hfe]
  have hbeq : Supp S M b = (Supp S L b).erase e := by
    ext f
    by_cases hfe : f = e
    · subst f; simp [Supp, M, hba]
    · simp [Supp, SetE, M, hfe]
  have same : (∑ t ∈ (P.erase a).erase b, (Supp S L t).card ^ 2) =
      ∑ t ∈ (P.erase a).erase b, (Supp S M t).card ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    obtain ⟨htb, ht⟩ := Finset.mem_erase.mp ht
    have hta := (Finset.mem_erase.mp ht).1
    have eq : Supp S L t = Supp S M t := by
      ext f
      by_cases hfe : f = e
      · subst f; simp [Supp, M, hta, htb]
      · simp [Supp, SetE, M, hfe]
    rw [eq]
  have inc : Energy S L < Energy S M := by
    have hL : ∀ f ∈ S, L f ⊆ P := by
      intro f hf t ht
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨f, hf, ht⟩)))
    have hN : ∀ f ∈ S, M f ⊆ P := by
      intro f hf t ht
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨f, hf, ht⟩)))
    have ha0 : e ∉ Supp S L a := fun h => ha (Finset.mem_filter.mp h).2
    have hb0 : e ∈ Supp S L b := Finset.mem_filter.mpr ⟨he, hb⟩
    rw [energy L hL, energy M hN, same, haeq, hbeq,
      Finset.card_insert_of_notMem ha0]
    have hb1 := Finset.card_erase_add_one hb0
    rw [← hb1] at hle ⊢
    nlinarith
  have sol : Sol S M := by
    by_contra hn
    exact (not_le.mpr inc) (hcore.2.2 M ⟨hcore.1.1, hM, hn⟩)
  obtain ⟨c, pc, fits⟩ := sol
  have rest : ∀ f ∈ S.erase e, c f ∈ L f := by
    intro f hf
    obtain ⟨hfe, hf⟩ := Finset.mem_erase.mp hf
    simpa only [M, ite_eq_right hfe] using fits f hf
  have forced : c e = a := by
    by_contra h
    apply hcore.1.2.2
    refine ⟨c, pc, ?_⟩
    intro f hf
    by_cases hfe : f = e
    · subst f
      have hf' := fits e he
      simp only [M, ite_eq_left rfl, Finset.mem_insert, h, false_or] at hf'
      exact Finset.mem_of_mem_erase hf'
    · exact rest f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
  refine ⟨c, ⟨he, ?_, rest⟩, ?_⟩
  · exact fun f hf g hg => pc f (Finset.mem_of_mem_erase hf) g (Finset.mem_of_mem_erase hg)
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hf', hfa⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfs, hadj⟩ := Finset.mem_filter.mp hf'
    exact pc e he f hfs hadj (forced.trans hfa.symm)

private theorem load_aux : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Locked : SetE → Lists → E → Color → E → Prop := fun S L e c f => ∀ b ∈ L f, b ≠ c f → ∃ g ∈ S.erase e, Adj f g ∧ c g = b
    let Pins : SetE → Lists → E → Color → SetE := fun S L e c => (Link S e).filter (fun f => Locked S L e c f ∧ c f ∈ L e)
    let Load : SetE → ℕ → Lists → Prop := fun S k L => ∀ e c, Near S L e c → L e = (Pins S L e c).image c ∧ k ≤ (Pins S L e c).card ∧ ∀ f ∈ Pins S L e c, k ≤ (Link S f).card
    (∀ S k L, Bad S k L → Load S k L)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Link Near Locked Pins Load
    S k L hbad e c hnear
  let Block : SetE → Color → E → ℕ → SetE := fun S c e a =>
    (Link S e).filter (fun f => c f = a)
  have symm : ∀ {f g}, Adj f g → Adj g f := by
    rintro f g ⟨hne, v, hvf, hvg⟩
    exact ⟨hne.symm, v, hvg, hvf⟩
  have release : ∀ a ∈ L e, (∀ f ∈ Block S c e a, ¬ Locked S L e c f) → Sol S L := by
    intro a ha hfree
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
    have choice : ∀ f, ∃ b : ℕ, f ∈ B → b ∈ L f ∧ b ≠ c f ∧
        ∀ g ∈ S.erase e, Adj f g → c g ≠ b := by
      intro f
      by_cases hf : f ∈ B
      · have hn := hfree f hf
        dsimp only [Locked] at hn
        push Not at hn
        obtain ⟨b, hb, hne, hbg⟩ := hn
        exact ⟨b, fun _ => ⟨hb, hne, hbg⟩⟩
      · exact ⟨0, fun h => False.elim (hf h)⟩
    choose alt halt using choice
    let d : Color := fun f => if f ∈ B then alt f else c f
    apply extend d
    · constructor
      · intro f hf g hg hfg
        have hdiff := hnear.2.1 f hf g hg hfg
        dsimp only [d]
        by_cases hfb : f ∈ B
        · have hgb : g ∉ B := by
            intro h
            exact hdiff ((Finset.mem_filter.mp hfb).2.trans (Finset.mem_filter.mp h).2.symm)
          rw [ite_eq_left hfb, ite_eq_right hgb]
          exact ((halt f hfb).2.2 g hg hfg).symm
        · rw [ite_eq_right hfb]
          by_cases hgb : g ∈ B
          · rw [ite_eq_left hgb]
            exact (halt g hgb).2.2 f hf (symm hfg)
          · rw [ite_eq_right hgb]; exact hdiff
      · intro f hf
        dsimp only [d]
        by_cases hfb : f ∈ B
        · rw [ite_eq_left hfb]; exact (halt f hfb).1
        · rw [ite_eq_right hfb]; exact hnear.2.2 f hf
    · intro f hf hfe
      dsimp only [d]
      by_cases hfb : f ∈ B
      · rw [ite_eq_left hfb, ← (Finset.mem_filter.mp hfb).2]
        exact (halt f hfb).2.1
      · rw [ite_eq_right hfb]
        intro heq
        exact hfb (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf, hfe⟩, heq⟩)
  have heq : L e = (Pins S L e c).image c := by
    ext a
    constructor
    · intro ha
      by_contra hm
      apply hbad.2.2
      apply release a ha
      intro f hblock hlock
      obtain ⟨hf, hcf⟩ := Finset.mem_filter.mp hblock
      exact hm (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr
        ⟨hf, hlock, by rw [hcf]; exact ha⟩, hcf⟩)
    · intro ha
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hf).2.2
  refine ⟨heq, ?_, ?_⟩
  · rw [← hbad.2.1 e hnear.1, heq]
    exact Finset.card_image_le
  intro f hf
  obtain ⟨hlink, hlock, _⟩ := Finset.mem_filter.mp hf
  obtain ⟨hfs, haf⟩ := Finset.mem_filter.mp hlink
  have hc : c f ∈ L f := hnear.2.2 f (Finset.mem_erase.mpr ⟨haf.1.symm, hfs⟩)
  have he : e ∈ Link S f := Finset.mem_filter.mpr ⟨hnear.1, symm haf⟩
  have sub : (L f).erase (c f) ⊆ ((Link S f).erase e).image c := by
    intro b hb
    obtain ⟨hbc, hbf⟩ := Finset.mem_erase.mp hb
    obtain ⟨g, hg, hfg, hcg⟩ := hlock b hbf hbc
    obtain ⟨hge, hgs⟩ := Finset.mem_erase.mp hg
    exact Finset.mem_image.mpr ⟨g, Finset.mem_erase.mpr ⟨hge,
      Finset.mem_filter.mpr ⟨hgs, hfg⟩⟩, hcg⟩
  have hle := (Finset.card_le_card sub).trans Finset.card_image_le
  have h1 := Finset.card_erase_add_one hc
  have h2 := Finset.card_erase_add_one he
  have h3 := hbad.2.1 f hfs
  omega

private theorem choosePeak : (by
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
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Loose : SetE → Lists → Prop := fun S L => ∃ e c, Near S L e c ∧ 3 ≤ (Moves S L e c).card
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Rel : SetE → Lists → E → Color → SetE := fun S L e c => (Link S e).filter (fun f => c f ∈ L e)
    let Peak : SetE → Lists → E → Color → Prop := fun S L e c => Near S L e c ∧ 3 ≤ (Moves S L e c).card ∧ ∀ f d, Near S L f d → (Moves S L f d).card ≤ (Moves S L e c).card
    let Slope : SetE → Lists → E → Color → Prop := fun S L e c => ∀ f d, Slide S L e c f d → (Rel S L e c).card ≤ (Rel (S.erase e) L f c).card + 1
    (Loop → ∀ S k L, Bad S k L → Loose S L → ∃ e c, Peak S L e c ∧ Slope S L e c)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Link Near Block Moves
    Shift Loose Slide Rel Peak Slope _ S k L hbad hloose
  have hex := hbad.2.1
  have hno := hbad.2.2
  have balance : ∀ e c, Near S L e c →
      (Moves S L e c).card + (Rel S L e c).card = 2*k := by
    intro e c hnear
    dsimp only [Rel]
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
  let P : ℕ → Prop := fun r => ∃ e c, Near S L e c ∧ (Rel S L e c).card = r
  obtain ⟨j, col, hj, hthree⟩ := hloose
  have existsP : ∃ r, P r := ⟨_, j, col, hj, rfl⟩
  obtain ⟨e, c, hnear, heq⟩ := Nat.find_spec existsP
  have minimum : ∀ f d, Near S L f d → (Rel S L e c).card ≤ (Rel S L f d).card := by
    intro f d hn
    rw [heq]
    exact Nat.find_min' existsP ⟨f, d, hn, rfl⟩
  have maximum : ∀ f d, Near S L f d → (Moves S L f d).card ≤ (Moves S L e c).card := by
    intro f d hn
    have h1 := balance e c hnear
    have h2 := balance f d hn
    have h3 := minimum f d hn
    omega
  refine ⟨e, c, ⟨hnear, hthree.trans (maximum j col hj), maximum⟩, ?_⟩
  intro f d hs
  have sub : Rel S L f d ⊆ insert e (Rel (S.erase e) L f c) := by
    intro g hg
    by_cases hge : g = e
    · exact Finset.mem_insert.mpr (.inl hge)
    obtain ⟨hlink, hc⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgs, hfg⟩ := Finset.mem_filter.mp hlink
    have hdg : d g = c g := by rw [hs.2.2.2]; exact Function.update_of_ne hge _ _
    rw [hdg] at hc
    exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hge, hgs⟩, hfg⟩, hc⟩))
  exact (minimum f d (update e c f d hs)).trans
    ((Finset.card_le_card sub).trans (Finset.card_insert_le _ _))

private theorem getFork : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Fork : SetE → Lists → E → Color → V → E → E → Prop := fun S L e c u f g => f ≠ g ∧ u ∈ ends e ∧ u ∈ ends f ∧ u ∈ ends g ∧ Slide S L e c f (Shift c e (c f)) ∧ Slide S L e c g (Shift c e (c g))
    (Loop → ∀ S L e c, Near S L e c → 3 ≤ (Moves S L e c).card → ∃ u f g, Fork S L e c u f g)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Link Near Block Moves Shift Slide Fork
    _ S L e c hnear hthree
  by_contra hno
  let M := Moves S L e c
  let At : V → Finset ℕ := fun u => M.filter (fun a => ∃ f, c f = a ∧ u ∈ ends f ∧
    Slide S L e c f (Shift c e (c f)))
  have hone : ∀ u ∈ ends e, (At u).card ≤ 1 := by
    intro u hu
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨f, hfa, huf, hf⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨g, hgb, hug, hg⟩ := (Finset.mem_filter.mp hb).2
    by_cases hfg : f = g
    · exact hfa.symm.trans ((congrArg c hfg).trans hgb)
    · exact False.elim (hno ⟨u, f, g, hfg, hu, huf, hug, hf, hg⟩)
  obtain ⟨u, v, he⟩ := Sym2.inductionOn (f := fun s => ∃ u v, s = Sym2.mk u v)
    (ends e) (fun u v => ⟨u, v, rfl⟩)
  have sub : M ⊆ At u ∪ At v := by
    intro a ha
    obtain ⟨hlist, hcard⟩ := Finset.mem_filter.mp ha
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hcard
    have hmem : f ∈ Block S c e a := by rw [hf]; exact Finset.mem_singleton_self _
    obtain ⟨hl, hc⟩ := Finset.mem_filter.mp hmem
    have slide : Slide S L e c f (Shift c e (c f)) := by
      refine ⟨hnear, ?_, ?_, rfl⟩
      · rw [hc]; exact hlist
      · rw [hc]; exact hf
    obtain ⟨w, hwe, hwf⟩ := (Finset.mem_filter.mp hl).2.2
    rw [he] at hwe
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨ha, f, hc, hwf, slide⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨ha, f, hc, hwf, slide⟩))
  have hu := hone u (by rw [he]; exact Sym2.mem_mk_left _ _)
  have hv := hone v (by rw [he]; exact Sym2.mem_mk_right _ _)
  have h := (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hu hv))
  exact (by decide : ¬ 3 ≤ 1 + 1) (hthree.trans h)

private theorem criterion : (by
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

private theorem branch_aux : (by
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
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Loose : SetE → Lists → Prop := fun S L => ∃ e c, Near S L e c ∧ 3 ≤ (Moves S L e c).card
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    let Rel : SetE → Lists → E → Color → SetE := fun S L e c => (Link S e).filter (fun f => c f ∈ L e)
    let Peak : SetE → Lists → E → Color → Prop := fun S L e c => Near S L e c ∧ 3 ≤ (Moves S L e c).card ∧ ∀ f d, Near S L f d → (Moves S L f d).card ≤ (Moves S L e c).card
    let Slope : SetE → Lists → E → Color → Prop := fun S L e c => ∀ f d, Slide S L e c f d → (Rel S L e c).card ≤ (Rel (S.erase e) L f c).card + 1
    let Fork : SetE → Lists → E → Color → V → E → E → Prop := fun S L e c u f g => f ≠ g ∧ u ∈ ends e ∧ u ∈ ends f ∧ u ∈ ends g ∧ Slide S L e c f (Shift c e (c f)) ∧ Slide S L e c g (Shift c e (c g))
    let Rotate : SetE → Lists → E → Color → E → E → Prop := fun S L e c f g => ∃ d b a, Slide S L e c f d ∧ Slide S L f d g b ∧ Slide S L g b e a ∧ Near S L e a ∧ a f = c g ∧ a g = c f ∧ Hist S e c e a
    let Penalty : SetE → Lists → E → Color → V → E → E → Prop := fun S L e c u f g => c g ∉ L f ∨ ∃ h ∈ S.erase e, h ≠ g ∧ Adj f h ∧ c h = c g ∧ u ∉ ends h
    let Branch : SetE → Lists → Prop := fun S L => ∃ e c, Peak S L e c ∧ Slope S L e c ∧ (∃ u f g, Fork S L e c u f g) ∧ ∀ u f g, Fork S L e c u f g → Rotate S L e c f g ∨ Penalty S L e c u f g ∨ Penalty S L e c u g f
    (Loop → ∀ S k L, Bad S k L → Loose S L → Branch S L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Class Link Near Block Moves Shift Loose Slide Hist Rel Peak Slope Fork Rotate Penalty Branch
    hloop S k L hbad hloose
  obtain ⟨e, c, hpeak, hslope⟩ := choosePeak V E ends hloop S k L hbad hloose
  have near : Near S L e c := hpeak.1
  refine ⟨e, c, hpeak, hslope, getFork V E ends hloop S L e c near hpeak.2.1, ?_⟩
  have accept (u : V) (f g : E) (hf : Fork S L e c u f g)
      (hn : ¬ Penalty S L e c u f g) :
      c g ∈ L f ∧ Block (S.erase e) c f (c g) = {g} := by
    obtain ⟨hfg, _, huf, hug, _, hg⟩ := hf
    have hgf : Adj f g := ⟨hfg, u, huf, hug⟩
    have hgb : g ∈ Block S c e (c g) := by
      rw [hg.2.2.1]
      exact Finset.mem_singleton_self _
    obtain ⟨hgs, heg⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hgb).1
    have hge : g ∈ S.erase e := Finset.mem_erase.mpr ⟨heg.1.symm, hgs⟩
    refine ⟨Classical.byContradiction fun h => hn (.inl h), ?_⟩
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨hx', hcolor⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxs, hfx⟩ := Finset.mem_filter.mp hx'
      by_contra hne
      apply hn
      right
      refine ⟨x, hxs, hne, hfx, hcolor, ?_⟩
      intro hu
      exact near.2.1 x hxs g hge ⟨hne, u, hu, hug⟩ hcolor
    · rintro rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hge, hgf⟩, rfl⟩
  intro u f g hf
  by_cases hn : Penalty S L e c u f g
  · exact .inr (.inl hn)
  by_cases hn' : Penalty S L e c u g f
  · exact .inr (.inr hn')
  have hrev : Fork S L e c u g f :=
    ⟨hf.1.symm, hf.2.1, hf.2.2.2.1, hf.2.2.1, hf.2.2.2.2.2, hf.2.2.2.2.1⟩
  exact .inl ((criterion V E ends S L e c u f g hf).2
    ⟨accept u f g hf hn, accept u g f hrev hn'⟩)

theorem Conjectures.ListEdgeColouring.FlexibleObstructionReduction : (by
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
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Loose : SetE → Lists → Prop := fun S L => ∃ e c, Near S L e c ∧ 3 ≤ (Moves S L e c).card
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let Joint : SetE → Lists → Prop := fun S L => ∀ a ∈ Pot S L, ∀ b ∈ Pot S L, (Shared S L a b).Nonempty
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    let Cross : SetE → Lists → Finset (ℕ × ℕ) := fun S L => ((Pot S L) ×ˢ (Pot S L)).filter (fun z => Cmp S L z.1 z.2)
    let Count : SetE → ℕ → Lists → Prop := fun S k L => (Pot S L).card * ((Pot S L).card-1) + 2*(Cross S L).card ≤ S.card*k*(k-1)
    let Dominates : SetE → Lists → Prop := fun S L => ∀ a b, a ≠ b → (Supp S L b).card ≤ (Supp S L a).card → ∀ T, Closed (Supp S L a ∪ Supp S L b) T → (T ∩ Supp S L b).card ≤ (T ∩ Supp S L a).card
    let PulseTest : SetE → Lists → Prop := fun S L => ∀ e ∈ S, ∀ b ∈ L e, ∀ a : ℕ, a ∉ L e → (Supp S L b).card ≤ (Supp S L a).card → ∃ c, Near S L e c ∧ Block S c e a = ∅
    let Locked : SetE → Lists → E → Color → E → Prop := fun S L e c f => ∀ b ∈ L f, b ≠ c f → ∃ g ∈ S.erase e, Adj f g ∧ c g = b
    let Pins : SetE → Lists → E → Color → SetE := fun S L e c => (Link S e).filter (fun f => Locked S L e c f ∧ c f ∈ L e)
    let Load : SetE → ℕ → Lists → Prop := fun S k L => ∀ e c, Near S L e c → L e = (Pins S L e c).image c ∧ k ≤ (Pins S L e c).card ∧ ∀ f ∈ Pins S L e c, k ≤ (Link S f).card
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    let Orbit : SetE → Lists → Prop := fun S L => ∃ (m : ℕ) (p : ℕ → E) (z : ℕ → Color), Ring S L m p z ∧ Hist S (p 0) (z 0) (p 0) (z m) ∧ (∀ i, 0 < i → i+1 < m → z m (p i) = z 0 (p (i+1))) ∧ z m (p (m-1)) = z 0 (p 1) ∧ (∀ i, 0 < i → i < m → z m (p i) ≠ z 0 (p i)) ∧ z 0 (p 1) ∈ L (p 0) ∩ L (p 1) ∩ L (p (m-1))
    let Rel : SetE → Lists → E → Color → SetE := fun S L e c => (Link S e).filter (fun f => c f ∈ L e)
    let Peak : SetE → Lists → E → Color → Prop := fun S L e c => Near S L e c ∧ 3 ≤ (Moves S L e c).card ∧ ∀ f d, Near S L f d → (Moves S L f d).card ≤ (Moves S L e c).card
    let Slope : SetE → Lists → E → Color → Prop := fun S L e c => ∀ f d, Slide S L e c f d → (Rel S L e c).card ≤ (Rel (S.erase e) L f c).card + 1
    let Fork : SetE → Lists → E → Color → V → E → E → Prop := fun S L e c u f g => f ≠ g ∧ u ∈ ends e ∧ u ∈ ends f ∧ u ∈ ends g ∧ Slide S L e c f (Shift c e (c f)) ∧ Slide S L e c g (Shift c e (c g))
    let Rotate : SetE → Lists → E → Color → E → E → Prop := fun S L e c f g => ∃ d b a, Slide S L e c f d ∧ Slide S L f d g b ∧ Slide S L g b e a ∧ Near S L e a ∧ a f = c g ∧ a g = c f ∧ Hist S e c e a
    let Penalty : SetE → Lists → E → Color → V → E → E → Prop := fun S L e c u f g => c g ∉ L f ∨ ∃ h ∈ S.erase e, h ≠ g ∧ Adj f h ∧ c h = c g ∧ u ∉ ends h
    let Branch : SetE → Lists → Prop := fun S L => ∃ e c, Peak S L e c ∧ Slope S L e c ∧ (∃ u f g, Fork S L e c u f g) ∧ ∀ u f g, Fork S L e c u f g → Rotate S L e c f g ∨ Penalty S L e c u f g ∨ Penalty S L e c u g f
    let Basic : SetE → ℕ → Lists → Prop := fun S k L => 2 ≤ k ∧ Plain S k ∧ Exact S k L ∧ (∀ a, (Supp S L a).card + k ≤ S.card) ∧ S.card*k ≤ (Pot S L).card*(S.card-k)
    let Geo : SetE → ℕ → Lists → Prop := fun S k L => Joint S L ∧ Dominates S L ∧ BridgeAll S L ∧ (∃ a b, Cmp S L a b) ∧ k < (Pot S L).card ∧ (¬ ShortLink S L → Count S k L)
    let Screen : SetE → ℕ → Lists → Prop := fun S k L => Basic S k L ∧ Geo S k L ∧ Orbit S L
    (Loop → ∀ S k L, Core S k L → Loose S L → (Screen S k L → PulseTest S L → Load S k L → Branch S L → Sol S L) → False)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy First Best Core
    Class Link Cmp Shared Only Bridge Near Block Moves Shift Loose Closed Joint BridgeAll ShortLink Cross Count Dominates
    PulseTest Locked Pins Load Slide Hist Walk Ring Orbit Rel Peak Slope Fork Rotate Penalty Branch Basic Geo Screen
    hloop S k L hcore hloose himpl
  have hScreen : Screen S k L := Conjectures.ListEdgeColouring.FlexibleObstructionReduction.Screen.screen_aux V E ends hloop S k L hcore
  have hPulse : PulseTest S L := pulseTest_aux V E ends S k L hcore
  have hLoad : Load S k L := load_aux V E ends S k L hcore.1
  have hBranch : Branch S L := branch_aux V E ends hloop S k L hcore.1 hloose
  exact hcore.1.2.2 (himpl hScreen hPulse hLoad hBranch)
