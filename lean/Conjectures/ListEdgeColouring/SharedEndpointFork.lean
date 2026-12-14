import Mathlib

theorem Conjectures.ListEdgeColouring.SharedEndpointFork : (by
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
