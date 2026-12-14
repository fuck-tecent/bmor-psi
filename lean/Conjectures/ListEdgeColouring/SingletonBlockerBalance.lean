import Mathlib

theorem Conjectures.ListEdgeColouring.SingletonBlockerBalance : (by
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
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    (Loop → ∀ S k L e c, Exact S k L → ¬ Sol S L → Near S L e c → (Moves S L e c).card + ((Link S e).filter (fun f => c f ∈ L e)).card = 2*k)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Exact Link Near Block Moves
    _ S k L e c hex hno hnear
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
