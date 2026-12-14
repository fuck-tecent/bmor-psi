import Mathlib



private theorem privateMultiplicity : (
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
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Private : Block → Block → Fam → Fam → Block → Fam := fun A B H X x => Risk A B H X {x}
    let Wide : Block → Block → Fam → Fam → Block → Block → V → Prop := fun A B H X x D b => D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ Inside X (insert b D) = {x}
    let HasWide : Block → Block → Fam → Fam → Prop := fun A B H X => ∃ x D b, Wide A B H X x D b ∨ Wide B A H X x D b
    let Own : Block → Block → Fam → Fam → Block → Finset (Block × Block) := fun A B H X x => (Jobs A B H).filter (fun j => Inside X (j.1 ∪ j.2) = {x})
    let Excl : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ x ∈ X, ∀ h ∈ H, ∃ S ∈ Private A B H X x, ¬ h ⊆ S
    let Pressure : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Risk A B H X Y).card
    (∀ A B H X, Legal A B H X → Pressure A B H X → Excl A B H X → ¬ HasWide A B H X → ∀ x ∈ X, 2 ≤ (Own A B H X x).card ∧ ∃ j ∈ Own A B H X x, ∃ l ∈ Own A B H X x, j.1 ≠ l.1)
  ) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Side Jobs Risk
    Private Wide HasWide Own Excl Pressure A B H X hl hp he hw x hx
  obtain ⟨⟨⟨hd, hu, _, _⟩, _, hcross⟩, _, hcover⟩ := hl
  obtain ⟨hxall, hxbase⟩ := Finset.mem_sdiff.mp (hcross hx)
  have hx3 := (Finset.mem_powersetCard.mp hxall).2
  have repr : ∀ S ∈ Private A B H X x, ∃ j ∈ Own A B H X x, j.1 ∈ H ∧ j.1 ⊆ S := by
    intro S hS
    obtain ⟨hwin, hnone⟩ := Finset.mem_filter.mp hS
    have h5 := (Finset.mem_powersetCard.mp hwin).2
    have hholes : ∀ e ∈ Base A B, e ⊆ S → e ∈ H := by
      intro e eb es
      by_contra en
      exact hnone ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨eb, en⟩), es⟩⟩
    have hexact : ∀ e ∈ X, e ⊆ S → e = x := by
      intro e eX es
      by_contra hn
      exact hnone ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨eX, fun h => hn (Finset.mem_singleton.mp h)⟩), es⟩⟩
    have hxs : x ⊆ S := by
      obtain ⟨e, em, es⟩ := hcover S hwin
      rcases Finset.mem_union.mp em with e0 | e1
      · obtain ⟨eb, en⟩ := Finset.mem_sdiff.mp e0
        exact (en (hholes _ eb es)).elim
      · exact hexact e e1 es ▸ es
    have hinside : Inside X S = {x} := by
      ext e
      rw [Finset.mem_singleton]
      constructor
      · intro h
        exact hexact _ (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
      · rintro rfl
        exact Finset.mem_filter.mpr ⟨hx, hxs⟩
    let P := S ∩ A
    let Q := S ∩ B
    have hPA : P ⊆ A := Finset.inter_subset_right
    have hQB : Q ⊆ B := Finset.inter_subset_right
    have hPS : P ⊆ S := Finset.inter_subset_left
    have hQS : Q ⊆ S := Finset.inter_subset_left
    have huS : P ∪ Q = S := by
      dsimp only [P, Q]
      rw [← Finset.inter_union_distrib_left, hu, Finset.inter_univ]
    have hs : P.card + Q.card = 5 := by
      rw [← Finset.card_union_of_disjoint (hd.mono hPA hQB), huS, h5]
    have hp0 : P.card ≠ 0 := by
      intro hpz
      have hqs : Q = S := by rw [Finset.card_eq_zero.mp hpz, Finset.empty_union] at huS; exact huS
      exact hxbase (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
        ⟨hxs.trans (hqs ▸ hQB), hx3⟩))
    have hq0 : Q.card ≠ 0 := by
      intro hqz
      have hps : P = S := by rw [Finset.card_eq_zero.mp hqz, Finset.union_empty] at huS; exact huS
      exact hxbase (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
        ⟨hxs.trans (hps ▸ hPA), hx3⟩))
    have hpH : P.powersetCard 3 ⊆ H := by
      intro e heP
      obtain ⟨hep, he3⟩ := Finset.mem_powersetCard.mp heP
      exact hholes _ (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
        ⟨hep.trans hPA, he3⟩)) (hep.trans hPS)
    have hqH : Q.powersetCard 3 ⊆ H := by
      intro e heQ
      obtain ⟨heq, he3⟩ := Finset.mem_powersetCard.mp heQ
      exact hholes _ (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
        ⟨heq.trans hQB, he3⟩)) (heq.trans hQS)
    have hp1 : P.card ≠ 1 := by
      intro hp
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hp
      apply hw
      have ham : a ∈ P := by rw [ha]; exact Finset.mem_singleton_self _
      refine ⟨x, Q, a, Or.inr ⟨Finset.mem_powersetCard.mpr ⟨hQB, by omega⟩,
        hPA ham, hqH, ?_⟩⟩
      have hin : insert a Q = S := by rw [ha, Finset.singleton_union] at huS; exact huS
      rw [hin, hinside]
    have hq1 : Q.card ≠ 1 := by
      intro hq
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hq
      apply hw
      have hbm : b ∈ Q := by rw [hb]; exact Finset.mem_singleton_self _
      refine ⟨x, P, b, Or.inl ⟨Finset.mem_powersetCard.mpr ⟨hPA, by omega⟩,
        hQB hbm, hpH, ?_⟩⟩
      have hin : insert b P = S := by simpa [hb] using (Finset.union_comm Q P).trans huS
      rw [hin, hinside]
    by_cases hp3 : P.card = 3
    · have hm := hpH (Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, hp3⟩)
      refine ⟨(P,Q), Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hm, hPA⟩, Finset.mem_powersetCard.mpr ⟨hQB, show Q.card = 2 by omega⟩⟩), ?_⟩,
        hm, hPS⟩
      change Inside X (P ∪ Q) = {x}
      rw [huS, hinside]
    · have hm := hqH (Finset.mem_powersetCard.mpr
        ⟨Finset.Subset.refl Q, show Q.card = 3 by omega⟩)
      refine ⟨(Q,P), Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hm, hQB⟩, Finset.mem_powersetCard.mpr ⟨hPA, show P.card = 2 by omega⟩⟩), ?_⟩,
        hm, hQS⟩
      change Inside X (Q ∪ P) = {x}
      rw [Finset.union_comm, huS, hinside]
  have hpos : 0 < (Private A B H X x).card :=
    lt_of_le_of_lt (Nat.zero_le _) (hp {x} (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty _))
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
  obtain ⟨j, hj, hh, _⟩ := repr S hS
  obtain ⟨T, hT, hne⟩ := he x hx _ hh
  obtain ⟨l, hl, _, hs⟩ := repr T hT
  have hdiff : j.1 ≠ l.1 := fun h => hne (h.symm ▸ hs)
  refine ⟨?_, j, hj, l, hl, hdiff⟩
  have hsub : ({j,l} : Finset (Block × Block)) ⊆ Own A B H X x :=
    Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hl)
  have hne' : j ≠ l := fun h => hdiff (congrArg Prod.fst h)
  simpa [hne'] using Finset.card_le_card hsub




private theorem totalPrivateOwners : (
by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    let SingletonJobs : Block → Block → Fam → Fam → Finset (Block × Block) := fun A B H X => (Jobs A B H).filter (fun j => (Inside X (j.1 ∪ j.2)).card = 1)
    let Own : Block → Block → Fam → Fam → Block → Finset (Block × Block) := fun A B H X x => (Jobs A B H).filter (fun j => Inside X (j.1 ∪ j.2) = {x})
    (∀ A B H X, (∑ x ∈ X, (Own A B H X x).card) = (SingletonJobs A B H X).card)
  ) := by
  classical
  intro n V Block Fam Inside Side Jobs SingletonJobs Own A B H X
  have cf : ∀ (s : Finset (Block × Block)) (p : Block × Block → Prop) [DecidablePred p],
      (s.filter p).card = ∑ j ∈ s, if p j then 1 else 0 := by
    intro s p _
    simp
  simp only [Own, SingletonJobs, cf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hj : (Inside X (j.1 ∪ j.2)).card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hj
    have xm : x ∈ X := (Finset.mem_filter.mp
      (show x ∈ Inside X (j.1 ∪ j.2) from hx.symm ▸ Finset.mem_singleton_self x)).1
    rw [Finset.sum_eq_single_of_mem x xm]
    · simp [hx]
    · intro y _ hy
      have hne : Inside X (j.1 ∪ j.2) ≠ {y} := by
        intro h
        exact hy (Finset.mem_singleton.mp (show y ∈ ({x} : Fam) by rw [← hx, h]; exact Finset.mem_singleton_self y))
      simp [hne]
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro x _
    have hne : Inside X (j.1 ∪ j.2) ≠ {x} := fun h => hj (Finset.card_eq_one.mpr ⟨x, h⟩)
    simp [hne]




private theorem overlapCost : (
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
    let Overlap : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ j ∈ Jobs A B H, ((Inside X (j.1 ∪ j.2)).card - 1)
    let SingletonJobs : Block → Block → Fam → Fam → Finset (Block × Block) := fun A B H X => (Jobs A B H).filter (fun j => (Inside X (j.1 ∪ j.2)).card = 1)
    (∀ A B H X, Legal A B H X → (Jobs A B H).card ≤ (SingletonJobs A B H X).card + Overlap A B H X ∧ (SingletonJobs A B H X).card + Overlap A B H X ≤ 8 * (Jobs A B H).card)
  ) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Side Jobs Overlap
    SingletonJobs A B H X hl
  obtain ⟨⟨⟨hd, _, _, _⟩, hbase, hcross⟩, _, hcover⟩ := hl
  have jobbound : ∀ (U T h q : Block), Disjoint U T → Base A B = Base U T →
      h ∈ Side U H → q ∈ T.powersetCard 2 →
      1 ≤ (Inside X (h ∪ q)).card ∧ (Inside X (h ∪ q)).card ≤ 9 := by
    intro U T h q hd' he hh hq
    obtain ⟨hhH, hhU⟩ := Finset.mem_filter.mp hh
    obtain ⟨hqT, hq2⟩ := Finset.mem_powersetCard.mp hq
    have hhB := hbase hhH
    have hh3 : h.card = 3 := by
      rcases Finset.mem_union.mp hhB with hb | hb
      · exact (Finset.mem_powersetCard.mp hb).2
      · exact (Finset.mem_powersetCard.mp hb).2
    have hc : (h ∪ q).card = 5 := by
      rw [Finset.card_union_of_disjoint (hd'.mono hhU hqT), hh3, hq2]
    constructor
    · obtain ⟨e, heM, hes⟩ := hcover (h ∪ q)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩)
      apply Finset.card_pos.mpr
      rcases Finset.mem_union.mp heM with hbaseM | heX
      · obtain ⟨heB, heH⟩ := Finset.mem_sdiff.mp hbaseM
        rw [he] at heB
        rcases Finset.mem_union.mp heB with heU | heT
        · obtain ⟨heU, he3⟩ := Finset.mem_powersetCard.mp heU
          have heh : e ⊆ h := by
            intro v hv
            rcases Finset.mem_union.mp (hes hv) with hvh | hvq
            · exact hvh
            · exact (Finset.disjoint_left.mp hd' (heU hv) (hqT hvq)).elim
          have heq := Finset.eq_of_subset_of_card_le heh (by rw [he3, hh3])
          exact (heH (heq.symm ▸ hhH)).elim
        · obtain ⟨heT, he3⟩ := Finset.mem_powersetCard.mp heT
          have heq : e ⊆ q := by
            intro v hv
            rcases Finset.mem_union.mp (hes hv) with hvh | hvq
            · exact (Finset.disjoint_left.mp hd' (hhU hvh) (heT hv)).elim
            · exact hvq
          have := Finset.card_le_card heq
          omega
      · exact ⟨e, Finset.mem_filter.mpr ⟨heX, hes⟩⟩
    · have hss : Inside X (h ∪ q) ⊂ (h ∪ q).powersetCard 3 := by
        constructor
        · intro e heM
          obtain ⟨heX, hes⟩ := Finset.mem_filter.mp heM
          exact Finset.mem_powersetCard.mpr ⟨hes,
            (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (hcross heX)).1).2⟩
        · intro hsub
          have hi := hsub (Finset.mem_powersetCard.mpr
            ⟨show h ⊆ h ∪ q from Finset.subset_union_left, hh3⟩)
          exact (Finset.mem_sdiff.mp (hcross (Finset.mem_filter.mp hi).1)).2 hhB
      have hlt := Finset.card_lt_card hss
      rw [Finset.card_powersetCard, hc, show Nat.choose 5 3 = 10 by decide] at hlt
      omega
  let count := fun j : Block × Block => (Inside X (j.1 ∪ j.2)).card
  have hb : ∀ j ∈ Jobs A B H, 1 ≤ count j ∧ count j ≤ 9 := by
    intro j hj
    rcases Finset.mem_union.mp hj with hjA | hjB
    · obtain ⟨hh, hq⟩ := Finset.mem_product.mp hjA
      exact jobbound A B j.1 j.2 hd rfl hh hq
    · obtain ⟨hh, hq⟩ := Finset.mem_product.mp hjB
      exact jobbound B A j.1 j.2 hd.symm (Finset.union_comm _ _) hh hq
  have hrep : (SingletonJobs A B H X).card + Overlap A B H X =
      ∑ j ∈ Jobs A B H, ((if count j = 1 then 1 else 0) + (count j - 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  rw [hrep]
  constructor
  · calc
      _ = ∑ _ ∈ Jobs A B H, 1 := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have := hb j hj
        split <;> omega
  · calc
      _ ≤ ∑ _ ∈ Jobs A B H, 8 := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have := hb j hj
        split <;> omega
      _ = _ := by simp [Nat.mul_comm]



theorem Conjectures.TuranHypergraphs.NarrowOwnershipBudget : (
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
    let Overlap : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ j ∈ Jobs A B H, ((Inside X (j.1 ∪ j.2)).card - 1)
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Private : Block → Block → Fam → Fam → Block → Fam := fun A B H X x => Risk A B H X {x}
    let Wide : Block → Block → Fam → Fam → Block → Block → V → Prop := fun A B H X x D b => D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ Inside X (insert b D) = {x}
    let HasWide : Block → Block → Fam → Fam → Prop := fun A B H X => ∃ x D b, Wide A B H X x D b ∨ Wide B A H X x D b
    let Own : Block → Block → Fam → Fam → Block → Finset (Block × Block) := fun A B H X x => (Jobs A B H).filter (fun j => Inside X (j.1 ∪ j.2) = {x})
    let Excl : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ x ∈ X, ∀ h ∈ H, ∃ S ∈ Private A B H X x, ¬ h ⊆ S
    let Pressure : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Risk A B H X Y).card
    let Narrow : Block → Block → Fam → Fam → Prop := fun A B H X => ¬ HasWide A B H X ∧ (∀ x ∈ X, ∃ j ∈ Own A B H X x, ∃ l ∈ Own A B H X x, j.1 ≠ l.1) ∧ 2 * X.card + Overlap A B H X ≤ 8 * (Jobs A B H).card
    (∀ A B H X, Legal A B H X → Pressure A B H X → Excl A B H X → ¬ HasWide A B H X → Narrow A B H X)
  ) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Side Jobs Overlap
    Risk Private Wide HasWide Own Excl Pressure Narrow A B H X hl hp he hw
  have hm := privateMultiplicity n A B H X hl hp he hw
  refine ⟨hw, fun x hx => (hm x hx).2, ?_⟩
  have hown : 2 * X.card ≤ ∑ x ∈ X, (Own A B H X x).card := by
    calc
      _ = ∑ _ ∈ X, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun x hx => (hm x hx).1)
  have htotal : (∑ x ∈ X, (Own A B H X x).card) =
      ((Jobs A B H).filter (fun j => (Inside X (j.1 ∪ j.2)).card = 1)).card :=
    totalPrivateOwners n A B H X
  rw [htotal] at hown
  exact (Nat.add_le_add_right hown _).trans (overlapCost n A B H X hl).2
