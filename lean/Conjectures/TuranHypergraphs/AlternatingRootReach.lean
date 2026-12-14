import Mathlib

theorem Conjectures.TuranHypergraphs.AlternatingRootReach : (by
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
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Reach : Block → Block → Fam → Fam → Block → (Block → Block) → Block → Prop := fun A B H X root f => Relation.ReflTransGen (fun i j => i ∈ H ∧ j ∈ H.erase root ∧ f j ∈ Adj A B X i) root
    let Augment : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, ∃ f : Block → Block, Set.BijOn f (↑(H.erase h)) (↑X) ∧ (∀ g ∈ H.erase h, f g ∈ Adj A B X g) ∧ ∀ g ∈ H, Reach A B H X h f g
    (∀ A B H X, Exact A B H X → Augment A B H X)) := by
  classical
  intro n V Block Fam First Second Opp Adj Neigh Hall Exact Reach Augment A B H X hex root hr
  let T := H.erase root
  let L := Adj A B X
  have inside (i : Block) : L i ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with hf|hs
    · exact (Finset.mem_filter.mp hf).1
    · exact (Finset.mem_filter.mp hs).1
  have small : ∀ s : Finset ↥T, s.card ≤ (s.biUnion (fun i => L i.val)).card := by
    intro s
    have sub : s.image Subtype.val ⊆ T := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    have proper : s.image Subtype.val ≠ H := by
      intro h
      exact Finset.notMem_erase root H (sub (by rw [h]; exact hr))
    have bound := hex.1 _ (sub.trans (Finset.erase_subset _ _)) proper
    dsimp only [Neigh] at bound
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.image_biUnion] at bound
    exact bound
  obtain ⟨m,inj,adj⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun i : ↥T => L i.val)).mp small
  let f : Block → Block := fun i => if h : i ∈ T then m ⟨i,h⟩ else i
  have fe (i : Block) (hi : i ∈ T) : f i = m ⟨i,hi⟩ := dite_eq_left hi
  have good (i) (hi : i ∈ T) : f i ∈ L i := by
    rw [fe i hi]
    exact adj ⟨i,hi⟩
  have maps : Set.MapsTo f ↑T ↑X := fun i hi => inside i (good i hi)
  have mono : Set.InjOn f ↑T := by
    intro i hi j hj h
    rw [fe i hi,fe j hj] at h
    exact congrArg Subtype.val (inj h)
  have card : X.card ≤ T.card := by
    dsimp only [T]
    rw [Finset.card_erase_of_mem hr,hex.2]
    omega
  have onto := Finset.surjOn_of_injOn_of_card_le f maps mono card
  refine ⟨f,⟨maps,mono,onto⟩,good,?_⟩
  let D := H.filter (Reach A B H X root f)
  have start : root ∈ D := Finset.mem_filter.mpr ⟨hr,Relation.ReflTransGen.refl⟩
  have subset : Neigh A B X D ⊆ (D.erase root).image f := by
    intro x hx
    obtain ⟨i,hi,edge⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := onto (inside i edge)
    obtain ⟨mem,path⟩ := Finset.mem_filter.mp hi
    obtain ⟨ne,hH⟩ := Finset.mem_erase.mp (show j ∈ H.erase root from hj)
    have step : Reach A B H X root f j := Relation.ReflTransGen.tail path ⟨mem,hj,edge⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨hH,step⟩⟩,rfl⟩
  have all : D = H := by
    by_contra proper
    have low := hex.1 D (Finset.filter_subset _ _) proper
    exact (Finset.card_erase_lt_of_mem start).not_ge
      (low.trans ((Finset.card_le_card subset).trans Finset.card_image_le))
  intro g hg
  exact (Finset.mem_filter.mp (show g ∈ D by rw [all]; exact hg)).2
