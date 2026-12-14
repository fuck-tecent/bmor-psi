import Mathlib

theorem Conjectures.TuranHypergraphs.ReverseStrictExpansion : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Back : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => H.filter (fun h => (Adj A B X h ∩ Y).Nonempty)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Tight : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Back A B H X Y).card
    (∀ A B H X, Exact A B H X → Neigh A B X H = X → Tight A B H X)) := by
  classical
  intro n V Block Fam First Second Opp Adj Neigh Back Hall Exact Tight A B H X hex full Y yx pos
  let C := Back A B H X Y
  have sub : C ⊆ H := Finset.filter_subset _ _
  have proper : H \ C ≠ H := by
    obtain ⟨y,hy⟩ := pos
    have hn : y ∈ Neigh A B X H := by rw [full]; exact yx hy
    obtain ⟨h,hh,edge⟩ := Finset.mem_biUnion.mp hn
    have hc : h ∈ C := Finset.mem_filter.mpr ⟨hh,y,Finset.mem_inter.mpr ⟨edge,hy⟩⟩
    intro eq
    exact (Finset.mem_sdiff.mp (show h ∈ H \ C by rw [eq]; exact hh)).2 hc
  have subset : Neigh A B X (H \ C) ⊆ X \ Y := by
    intro x hx
    obtain ⟨h,hc,edge⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hh,out⟩ := Finset.mem_sdiff.mp hc
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · rw [← full]
      exact Finset.mem_biUnion.mpr ⟨h,hh,edge⟩
    · intro hy
      exact out (Finset.mem_filter.mpr ⟨hh,x,Finset.mem_inter.mpr ⟨edge,hy⟩⟩)
  have bound := (hex.1 _ Finset.sdiff_subset proper).trans (Finset.card_le_card subset)
  rw [Finset.card_sdiff_of_subset sub,Finset.card_sdiff_of_subset yx,hex.2] at bound
  have lo := Finset.card_le_card yx
  change Y.card < C.card
  omega
