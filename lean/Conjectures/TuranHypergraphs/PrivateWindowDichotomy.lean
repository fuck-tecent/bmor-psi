import Mathlib

theorem Conjectures.TuranHypergraphs.PrivateWindowDichotomy : (by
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
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Private : Block → Block → Fam → Fam → Block → Fam := fun A B H X x => Risk A B H X {x}
    let Wide : Block → Block → Fam → Fam → Block → Block → V → Prop := fun A B H X x D b => D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ Inside X (insert b D) = {x}
    let Own : Block → Block → Fam → Fam → Block → Finset (Block × Block) := fun A B H X x => (Jobs A B H).filter (fun j => Inside X (j.1 ∪ j.2) = {x})
    (∀ A B H X, Legal A B H X → ∀ x ∈ X, ∀ S ∈ Private A B H X x, (∃ j ∈ Own A B H X x, S = j.1 ∪ j.2) ∨ ∃ D b, (Wide A B H X x D b ∨ Wide B A H X x D b) ∧ S = insert b D)) := by
  classical
  intro n
  dsimp only
  intro A B H X hLeg x hx S hS
  rcases hLeg with ⟨⟨⟨hDisj, hUnion, _, _⟩, _, hXsub⟩, _, hCov⟩
  have hSmem := Finset.mem_filter.mp hS
  have hSWins : S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 5 := hSmem.1
  have hScard : S.card = 5 := (Finset.mem_powersetCard.mp hSWins).2
  have hNoOther : ∀ e ∈ ((A.powersetCard 3 ∪ B.powersetCard 3) \ H) ∪ (X \ {x}), ¬ (e ⊆ S) := by
    intro e he hes
    exact hSmem.2 ⟨e, Finset.mem_filter.mpr ⟨he, hes⟩⟩
  have hBaseInH : ∀ e ∈ A.powersetCard 3 ∪ B.powersetCard 3, e ⊆ S → e ∈ H := by
    intro e he hes
    by_contra hne
    exact hNoOther e (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hne⟩)) hes
  have hXeq : ∀ y ∈ X, y ⊆ S → y = x := by
    intro y hy hys
    by_contra hne
    exact hNoOther y (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy, Finset.notMem_singleton.mpr hne⟩)) hys
  have hxS : x ⊆ S := by
    obtain ⟨e, he, hes⟩ := hCov S hSWins
    rcases Finset.mem_union.mp he with heB | heX
    · exact (hNoOther e (Finset.mem_union_left _ heB) hes).elim
    · rw [← hXeq e heX hes]
      exact hes
  have hInside : X.filter (fun y => y ⊆ S) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hys⟩
      exact hXeq y hy hys
    · rintro rfl
      exact ⟨hx, hxS⟩
  have hxAll : x ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 3 := (Finset.mem_sdiff.mp (hXsub hx)).1
  have hxNotBase : x ∉ A.powersetCard 3 ∪ B.powersetCard 3 := (Finset.mem_sdiff.mp (hXsub hx)).2
  have hxcard : x.card = 3 := (Finset.mem_powersetCard.mp hxAll).2
  have hxNotA : ¬ (x ⊆ A) := by
    intro h
    exact hxNotBase (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨h, hxcard⟩))
  have hxNotB : ¬ (x ⊆ B) := by
    intro h
    exact hxNotBase (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨h, hxcard⟩))
  let SA : Finset (Fin (2 * n)) := S ∩ A
  let SB : Finset (Fin (2 * n)) := S ∩ B
  have hSA_sub_S : SA ⊆ S := Finset.inter_subset_left
  have hSB_sub_S : SB ⊆ S := Finset.inter_subset_left
  have hSA_sub_A : SA ⊆ A := Finset.inter_subset_right
  have hSB_sub_B : SB ⊆ B := Finset.inter_subset_right
  have hDisjS : Disjoint SA SB := hDisj.mono hSA_sub_A hSB_sub_B
  have hUnionS : SA ∪ SB = S := by
    rw [← Finset.inter_union_distrib_left, hUnion, Finset.inter_univ]
  have hCardSum : SA.card + SB.card = 5 := by
    rw [← Finset.card_union_of_disjoint hDisjS, hUnionS, hScard]
  have hSA_pos : 0 < SA.card := by
    by_contra h0
    have hSAe : SA = ∅ := Finset.card_eq_zero.mp (by omega)
    have hSB_eq : SB = S := by simpa [hSAe] using hUnionS
    exact hxNotB (hxS.trans (hSB_eq ▸ hSB_sub_B))
  have hSB_pos : 0 < SB.card := by
    by_contra h0
    have hSBe : SB = ∅ := Finset.card_eq_zero.mp (by omega)
    have hSA_eq : SA = S := by simpa [hSBe] using hUnionS
    exact hxNotA (hxS.trans (hSA_eq ▸ hSA_sub_A))
  have hCases : SA.card = 3 ∧ SB.card = 2 ∨ SA.card = 2 ∧ SB.card = 3 ∨
      SA.card = 4 ∧ SB.card = 1 ∨ SA.card = 1 ∧ SB.card = 4 := by omega
  rcases hCases with ⟨hA3, hB2⟩ | ⟨hA2, hB3⟩ | ⟨hA4, hB1⟩ | ⟨hA1, hB4⟩
  · left
    have hSA_in_H : SA ∈ H := hBaseInH SA (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hSA_sub_A, hA3⟩)) hSA_sub_S
    refine ⟨(SA, SB), Finset.mem_filter.mpr ⟨?_, ?_⟩, hUnionS.symm⟩
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hSA_in_H, hSA_sub_A⟩, Finset.mem_powersetCard.mpr ⟨hSB_sub_B, hB2⟩⟩)
    · simpa [hUnionS] using hInside
  · left
    have hSB_in_H : SB ∈ H := hBaseInH SB (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hSB_sub_B, hB3⟩)) hSB_sub_S
    have hUnionS' : SB ∪ SA = S := by rw [Finset.union_comm, hUnionS]
    refine ⟨(SB, SA), Finset.mem_filter.mpr ⟨?_, ?_⟩, hUnionS'.symm⟩
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hSB_in_H, hSB_sub_B⟩, Finset.mem_powersetCard.mpr ⟨hSA_sub_A, hA2⟩⟩)
    · simpa [hUnionS'] using hInside
  · right
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB1
    have hbB : b ∈ B := hSB_sub_B (hb.symm ▸ Finset.mem_singleton_self b)
    have hInsS : insert b SA = S := by
      rw [← Finset.singleton_union, ← hb, Finset.union_comm, hUnionS]
    refine ⟨SA, b, Or.inl ⟨Finset.mem_powersetCard.mpr ⟨hSA_sub_A, hA4⟩, hbB, ?_, ?_⟩, hInsS.symm⟩
    · intro t ht
      rcases Finset.mem_powersetCard.mp ht with ⟨htSA, ht3⟩
      exact hBaseInH t (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨htSA.trans hSA_sub_A, ht3⟩)) (htSA.trans hSA_sub_S)
    · simpa [hInsS] using hInside
  · right
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA1
    have haA : a ∈ A := hSA_sub_A (ha.symm ▸ Finset.mem_singleton_self a)
    have hInsS : insert a SB = S := by
      rw [← Finset.singleton_union, ← ha, hUnionS]
    refine ⟨SB, a, Or.inr ⟨Finset.mem_powersetCard.mpr ⟨hSB_sub_B, hB4⟩, haA, ?_, ?_⟩, hInsS.symm⟩
    · intro t ht
      rcases Finset.mem_powersetCard.mp ht with ⟨htSB, ht3⟩
      exact hBaseInH t (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨htSB.trans hSB_sub_B, ht3⟩)) (htSB.trans hSB_sub_S)
    · simpa [hInsS] using hInside
