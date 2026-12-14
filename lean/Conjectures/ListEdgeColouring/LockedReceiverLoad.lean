import Mathlib

theorem Conjectures.ListEdgeColouring.LockedReceiverLoad : (by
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
