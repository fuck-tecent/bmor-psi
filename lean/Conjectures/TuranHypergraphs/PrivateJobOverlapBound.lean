import Mathlib


theorem Conjectures.TuranHypergraphs.PrivateJobOverlapBound : (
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
