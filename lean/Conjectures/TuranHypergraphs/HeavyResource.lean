import Mathlib

private theorem countRoomByLoads : (by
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


private theorem countOppositePairs : (
by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    (∀ A B H X, Legal A B H X → (Jobs A B H).card = H.card * n.choose 2 ∧ ∀ j ∈ Jobs A B H, (Inside X (j.1 ∪ j.2)).Nonempty ∧ (j.1 ∪ j.2).card = 5 ∧ Inside (Base A B) (j.1 ∪ j.2) = {j.1})
  ) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Side Jobs A B H X hl
  obtain ⟨⟨⟨hd, _, ha, hb⟩, hbase, _⟩, _, hcover⟩ := hl
  have h3 : ∀ h ∈ Base A B, h.card = 3 := by
    intro h hh
    rcases Finset.mem_union.mp hh with hm | hm
    · exact (Finset.mem_powersetCard.mp hm).2
    · exact (Finset.mem_powersetCard.mp hm).2
  constructor
  · have hs : Side A H ∪ Side B H = H := by
      ext h
      rw [Finset.mem_union]
      constructor
      · rintro (hA | hB)
        · exact (Finset.mem_filter.mp hA).1
        · exact (Finset.mem_filter.mp hB).1
      · intro hh
        rcases Finset.mem_union.mp (hbase hh) with hm | hm
        · exact Or.inl (Finset.mem_filter.mpr ⟨hh, (Finset.mem_powersetCard.mp hm).1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hh, (Finset.mem_powersetCard.mp hm).1⟩)
    have hsd : Disjoint (Side A H) (Side B H) := by
      apply Finset.disjoint_left.mpr
      intro h hA hB
      obtain ⟨hh, hhA⟩ := Finset.mem_filter.mp hA
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < h.card by rw [h3 h (hbase hh)]; decide)
      exact Finset.disjoint_left.mp hd (hhA hv) ((Finset.mem_filter.mp hB).2 hv)
    have hjd : Disjoint (Side A H ×ˢ B.powersetCard 2) (Side B H ×ˢ A.powersetCard 2) := by
      apply Finset.disjoint_left.mpr
      intro j hA hB
      exact Finset.disjoint_left.mp hsd (Finset.mem_product.mp hA).1 (Finset.mem_product.mp hB).1
    unfold Jobs
    rw [Finset.card_union_of_disjoint hjd, Finset.card_product, Finset.card_product,
      Finset.card_powersetCard, Finset.card_powersetCard, ha, hb, ← Nat.add_mul,
      ← Finset.card_union_of_disjoint hsd, hs]
  · have desc : ∀ (U T h q : Block), Disjoint U T → Base A B = Base U T →
        h ∈ Side U H → q ∈ T.powersetCard 2 →
        (Inside X (h ∪ q)).Nonempty ∧ (h ∪ q).card = 5 ∧ Inside (Base A B) (h ∪ q) = {h} := by
      intro U T h q hd' he hh hq
      obtain ⟨hhH, hhU⟩ := Finset.mem_filter.mp hh
      obtain ⟨hqT, hq2⟩ := Finset.mem_powersetCard.mp hq
      have hhB := hbase hhH
      have hh3 := h3 h hhB
      have hc : (h ∪ q).card = 5 := by
        rw [Finset.card_union_of_disjoint (hd'.mono hhU hqT), hh3, hq2]
      have huniq : Inside (Base A B) (h ∪ q) = {h} := by
        ext e
        rw [Finset.mem_singleton]
        constructor
        · intro hem
          obtain ⟨heB, hes⟩ := Finset.mem_filter.mp hem
          rw [he] at heB
          rcases Finset.mem_union.mp heB with heU | heT
          · obtain ⟨heU, he3⟩ := Finset.mem_powersetCard.mp heU
            have heh : e ⊆ h := by
              intro v hv
              rcases Finset.mem_union.mp (hes hv) with hvh | hvq
              · exact hvh
              · exact (Finset.disjoint_left.mp hd' (heU hv) (hqT hvq)).elim
            exact Finset.eq_of_subset_of_card_le heh (by rw [he3, hh3])
          · obtain ⟨heT, he3⟩ := Finset.mem_powersetCard.mp heT
            have heq : e ⊆ q := by
              intro v hv
              rcases Finset.mem_union.mp (hes hv) with hvh | hvq
              · exact (Finset.disjoint_left.mp hd' (hhU hvh) (heT hv)).elim
              · exact hvq
            have := Finset.card_le_card heq
            omega
        · rintro rfl
          exact Finset.mem_filter.mpr ⟨hhB, Finset.subset_union_left⟩
      refine ⟨?_, hc, huniq⟩
      obtain ⟨e, hem, hes⟩ := hcover (h ∪ q)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩)
      rcases Finset.mem_union.mp hem with hbaseM | heX
      · obtain ⟨heB, heH⟩ := Finset.mem_sdiff.mp hbaseM
        have hme : e ∈ Inside (Base A B) (h ∪ q) := Finset.mem_filter.mpr ⟨heB, hes⟩
        rw [huniq, Finset.mem_singleton] at hme
        exact (heH (hme.symm ▸ hhH)).elim
      · exact ⟨e, Finset.mem_filter.mpr ⟨heX, hes⟩⟩
    intro j hj
    rcases Finset.mem_union.mp hj with hjA | hjB
    · obtain ⟨hh, hq⟩ := Finset.mem_product.mp hjA
      exact desc A B j.1 j.2 hd rfl hh hq
    · obtain ⟨hh, hq⟩ := Finset.mem_product.mp hjB
      exact desc B A j.1 j.2 hd.symm (Finset.union_comm _ _) hh hq

private theorem overlapIdentity : (
by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    let Load : Block → Fam → Block → ℕ := fun A H p => ((Side A H).filter (fun h => p ⊆ h)).card
    let Room : Block → Block → Fam → Block → ℕ := fun A B H x => if (x ∩ A).card = 2 then (n-1)*Load A H (x ∩ A)+Load B H (x ∩ B) else (n-1)*Load B H (x ∩ B)+Load A H (x ∩ A)
    let Overlap : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ j ∈ Jobs A B H, ((Inside X (j.1 ∪ j.2)).card - 1)
    (∀ A B H X, Legal A B H X → (∑ x ∈ X, Room A B H x) = H.card * n.choose 2 + Overlap A B H X)
  ) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Side Jobs Load Room
    Overlap A B H X hl
  obtain ⟨hc, hj⟩ := countOppositePairs n A B H X hl
  have hcard : (Jobs A B H).card = H.card * n.choose 2 := hc
  calc
    (∑ x ∈ X, Room A B H x) =
        ∑ x ∈ X, ∑ j ∈ Jobs A B H, if x ⊆ j.1 ∪ j.2 then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [Finset.sum_boole, Nat.cast_id]
      exact (countRoomByLoads n A B H X hl.1 x hx).symm
    _ = ∑ j ∈ Jobs A B H, (Inside X (j.1 ∪ j.2)).card := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_boole, Nat.cast_id])
    _ = ∑ j ∈ Jobs A B H, (1 + ((Inside X (j.1 ∪ j.2)).card - 1)) := by
      refine Finset.sum_congr rfl ?_
      intro j hm
      have hp : 0 < (Inside X (j.1 ∪ j.2)).card := Finset.card_pos.mpr (hj j hm).1
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one, hcard]

theorem Conjectures.TuranHypergraphs.HeavyResource : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Fail : Block → Block → Fam → Fam → Prop := fun A B H X => Legal A B H X ∧ X.card < H.card
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Load : Block → Fam → Block → ℕ := fun A H p => ((Side A H).filter (fun h => p ⊆ h)).card
    let Room : Block → Block → Fam → Block → ℕ := fun A B H x => if (x ∩ A).card = 2 then (n-1)*Load A H (x ∩ A)+Load B H (x ∩ B) else (n-1)*Load B H (x ∩ B)+Load A H (x ∩ A)
    (∀ A B H X, Fail A B H X → 2 ≤ n → ∃ x ∈ X, n.choose 2 < Room A B H x)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Fail Side Load Room
    A B H X fail hn
  have sat : H.card * n.choose 2 ≤ ∑ x ∈ X, Room A B H x := by
    have h := overlapIdentity n A B H X fail.1
    exact (Nat.le_add_right _ _).trans h.ge
  by_contra! bad
  have upper : (∑ x ∈ X, Room A B H x) ≤ X.card * n.choose 2 := by
    have h := Finset.sum_le_sum bad
    rwa [Finset.sum_const, smul_eq_mul] at h
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right fail.2 (Nat.choose_pos hn))) (sat.trans upper)
