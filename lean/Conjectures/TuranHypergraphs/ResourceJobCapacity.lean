import Mathlib

theorem Conjectures.TuranHypergraphs.ResourceJobCapacity : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    let Serves : Block → Block → Fam → Block → Finset (Block × Block) := fun A B H x => (Jobs A B H).filter (fun j => x ⊆ j.1 ∪ j.2)
    let Load : Block → Fam → Block → ℕ := fun A H p => ((Side A H).filter (fun h => p ⊆ h)).card
    let Room : Block → Block → Fam → Block → ℕ := fun A B H x => if (x ∩ A).card = 2 then (n-1)*Load A H (x ∩ A)+Load B H (x ∩ B) else (n-1)*Load B H (x ∩ B)+Load A H (x ∩ A)
    (∀ A B H X, Split A B H X → ∀ x ∈ X, (Serves A B H x).card = Room A B H x)) := by
  classical
  intro n V Block Fam All Part Base Split Side Jobs Serves Load Room A B H X hs x hx
  obtain ⟨⟨hd, hu, ha, hb⟩, hH, hX⟩ := hs
  obtain ⟨hxAll, hxBase⟩ := Finset.mem_sdiff.mp (hX hx)
  have hxc := (Finset.mem_powersetCard.mp hxAll).2
  have seps : Disjoint (Side A H ×ˢ B.powersetCard 2) (Side B H ×ˢ A.powersetCard 2) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hj'
    obtain ⟨jH, jA⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hj).1
    have jB := (Finset.mem_filter.mp (Finset.mem_product.mp hj').1).2
    have c : j.1.card = 3 := by
      rcases Finset.mem_union.mp (hH jH) with H1 | H2
      · exact (Finset.mem_powersetCard.mp H1).2
      · exact (Finset.mem_powersetCard.mp H2).2
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < j.1.card by omega)
    exact Finset.disjoint_left.mp hd (jA hv) (jB hv)
  let P : Block × Block → Prop := fun j => x ⊆ j.1 ∪ j.2
  let f : Block → ℕ := fun C => ((C.powersetCard 2).filter (fun p => x ∩ C ⊆ p)).card
  have count : ∀ C D : Block, Disjoint C D → C ∪ D = Finset.univ →
      ((Side C H ×ˢ D.powersetCard 2).filter P).card = Load C H (x ∩ C) * f D := by
    intro C D hCD hall
    have eq : (Side C H ×ˢ D.powersetCard 2).filter P =
        ((Side C H).filter (fun h => x ∩ C ⊆ h)) ×ˢ
        ((D.powersetCard 2).filter (fun p => x ∩ D ⊆ p)) := by
      ext j
      constructor
      · intro hj
        obtain ⟨hmem, h⟩ := Finset.mem_filter.mp hj
        obtain ⟨jC,jD⟩ := Finset.mem_product.mp hmem
        have hc := (Finset.mem_filter.mp jC).2
        have he := (Finset.mem_powersetCard.mp jD).1
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨jC, by 
          intro v hv
          obtain ⟨hvx, hvC⟩ := Finset.mem_inter.mp hv
          exact (Finset.mem_union.mp (h hvx)).resolve_right
            (fun hvD => Finset.disjoint_left.mp hCD hvC (he hvD))⟩, Finset.mem_filter.mpr ⟨jD, by
          intro v hv
          obtain ⟨hvx, hvD⟩ := Finset.mem_inter.mp hv
          exact (Finset.mem_union.mp (h hvx)).resolve_left
            (fun hvC => Finset.disjoint_left.mp hCD (hc hvC) hvD)⟩⟩
      · intro hj
        obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hj
        obtain ⟨jC, h⟩ := Finset.mem_filter.mp hleft
        obtain ⟨jD, k⟩ := Finset.mem_filter.mp hright
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨jC, jD⟩, ?_⟩
        intro v hv
        have hvall : v ∈ C ∪ D := by rw [hall]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hvall with hvC | hvD
        · exact Finset.mem_union.mpr (.inl (h (Finset.mem_inter.mpr ⟨hv, hvC⟩)))
        · exact Finset.mem_union.mpr (.inr (k (Finset.mem_inter.mpr ⟨hv, hvD⟩)))
    rw [eq, Finset.card_product]
  have pair : ∀ C : Block, (x ∩ C).card = 2 → f C = 1 := by
    intro C h
    apply Finset.card_eq_one.mpr
    refine ⟨x ∩ C, ?_⟩
    ext p
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hc⟩, hp⟩
      exact (Finset.eq_of_subset_of_card_le hp (by omega)).symm
    · rintro rfl
      exact ⟨⟨Finset.inter_subset_right, h⟩, Finset.Subset.refl _⟩
  have single : ∀ C : Block, C.card = n → (x ∩ C).card = 1 → f C = n - 1 := by
    intro C hC h
    obtain ⟨b, he⟩ := Finset.card_eq_one.mp h
    have hbC : b ∈ C := (Finset.mem_inter.mp (show b ∈ x ∩ C by rw [he]; exact Finset.mem_singleton_self b)).2
    dsimp only [f]
    rw [he]
    calc
      _ = ((C.erase b).powersetCard 1).card := by
        apply Finset.card_bij (fun p _ => p.erase b)
        · intro p hp
          obtain ⟨hpc, hpb⟩ := Finset.mem_filter.mp hp
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpc
          have hbp := Finset.singleton_subset_iff.mp hpb
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ hsub, ?_⟩
          rw [Finset.card_erase_of_mem hbp, hcard]
        · intro p hp q hq heq
          have hbp := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hp).2
          have hbq := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hq).2
          simpa only [Finset.insert_erase hbp, Finset.insert_erase hbq] using
            congrArg (insert b) heq
        · intro q hq
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hq
          have hnb : b ∉ q := fun h' => Finset.notMem_erase b C (hsub h')
          refine ⟨insert b q, ?_, Finset.erase_insert hnb⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
          · exact Finset.insert_subset hbC (hsub.trans (Finset.erase_subset _ _))
          · rw [Finset.card_insert_of_notMem hnb, hcard]
      _ = n - 1 := by rw [Finset.card_powersetCard, Nat.choose_one_right,
        Finset.card_erase_of_mem hbC, hC]
  have hcount : (Serves A B H x).card = Load A H (x ∩ A) * f B + Load B H (x ∩ B) * f A := by
    change (((Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)).filter P).card = _
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) seps),
      count A B hd hu, count B A hd.symm (by rw [Finset.union_comm, hu])]
  have hsum : (x ∩ A).card + (x ∩ B).card = 3 := by
    have d : Disjoint (x ∩ A) (x ∩ B) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd
    rw [← Finset.card_union_of_disjoint d, ← Finset.inter_union_distrib_left, hu,
      Finset.inter_univ, hxc]
  have hneA : (x ∩ A).card ≠ 3 := by
    intro h
    have ex := Finset.eq_of_subset_of_card_le (show x ∩ A ⊆ x from Finset.inter_subset_left)
      (by omega)
    exact hxBase (Finset.mem_union.mpr (.inl (Finset.mem_powersetCard.mpr
      ⟨by conv_lhs => rw [← ex]
          exact Finset.inter_subset_right, hxc⟩)))
  have hneB : (x ∩ B).card ≠ 3 := by
    intro h
    have ex := Finset.eq_of_subset_of_card_le (show x ∩ B ⊆ x from Finset.inter_subset_left)
      (by omega)
    exact hxBase (Finset.mem_union.mpr (.inr (Finset.mem_powersetCard.mpr
      ⟨by conv_lhs => rw [← ex]
          exact Finset.inter_subset_right, hxc⟩)))
  rw [hcount]
  dsimp only [Room]
  split
  · rename_i h
    rw [single B hb (by omega), pair A h, mul_one, mul_comm]
  · rw [pair B (by omega), single A ha (by omega), mul_one, mul_comm (Load B H _), add_comm]
