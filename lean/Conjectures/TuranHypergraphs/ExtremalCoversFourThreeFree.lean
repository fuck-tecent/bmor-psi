import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

private lemma card_four_three_extract {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 4) (S : Finset (Finset α))
    (hcard : (Q.powersetCard 3 ∩ S).card = 3) :
    ∃ x0 x1 x2 x3 : α,
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      Q = {x0, x1, x2, x3} ∧
      ({x0, x2, x3} : Finset α) ∈ S ∧
      ({x0, x1, x3} : Finset α) ∈ S ∧
      ({x0, x1, x2} : Finset α) ∈ S ∧
      ({x1, x2, x3} : Finset α) ∉ S := by
  have hpc : (Q.powersetCard 3).card = 4 := by
    rw [Finset.card_powersetCard, hQ]
    rfl
  have hsub : Q.powersetCard 3 ∩ S ⊆ Q.powersetCard 3 := Finset.inter_subset_left
  have hsdiff : (Q.powersetCard 3 \ (Q.powersetCard 3 ∩ S)).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hpc, hcard]
  obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hsdiff
  have he0_mem : e0 ∈ Q.powersetCard 3 \ (Q.powersetCard 3 ∩ S) := by
    rw [he0_eq]
    exact Finset.mem_singleton_self e0
  rw [Finset.mem_sdiff, Finset.mem_inter] at he0_mem
  have he0_pc : e0 ∈ Q.powersetCard 3 := he0_mem.1
  have he0_notS : e0 ∉ S := fun h => he0_mem.2 ⟨he0_pc, h⟩
  rw [Finset.mem_powersetCard] at he0_pc
  have hsdiffQ : (Q \ e0).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he0_pc.1, hQ, he0_pc.2]
  obtain ⟨x0, hx0_eq⟩ := Finset.card_eq_one.mp hsdiffQ
  have hx0_mem : x0 ∈ Q \ e0 := by
    rw [hx0_eq]
    exact Finset.mem_singleton_self x0
  rw [Finset.mem_sdiff] at hx0_mem
  obtain ⟨x1, x2, x3, h12, h13, h23, he0_tri⟩ := Finset.card_eq_three.mp he0_pc.2
  have hx0_ne1 : x0 ≠ x1 := fun h => hx0_mem.2 (by rw [he0_tri, h]; simp)
  have hx0_ne2 : x0 ≠ x2 := fun h => hx0_mem.2 (by rw [he0_tri, h]; simp)
  have hx0_ne3 : x0 ≠ x3 := fun h => hx0_mem.2 (by rw [he0_tri, h]; simp)
  have hQ_eq : Q = {x0, x1, x2, x3} := by
    have hu : (Q \ e0) ∪ e0 = Q := Finset.sdiff_union_of_subset he0_pc.1
    rw [hx0_eq, he0_tri] at hu
    ext y
    rw [← hu]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hother : ∀ e ∈ Q.powersetCard 3, e ≠ e0 → e ∈ S := by
    intro e he hne
    by_contra hnS
    have hmem : e ∈ Q.powersetCard 3 \ (Q.powersetCard 3 ∩ S) := by
      rw [Finset.mem_sdiff, Finset.mem_inter]
      exact ⟨he, fun h => hnS h.2⟩
    rw [he0_eq, Finset.mem_singleton] at hmem
    exact hne hmem
  have ht1 : ({x0, x2, x3} : Finset α) ∈ S := by
    apply hother
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [hQ_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl <;> simp
      · rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [hx0_ne2, hx0_ne3]
    · intro heq
      have : x0 ∈ e0 := by rw [← heq]; simp
      exact hx0_mem.2 this
  have ht2 : ({x0, x1, x3} : Finset α) ∈ S := by
    apply hother
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [hQ_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl <;> simp
      · rw [Finset.card_insert_of_notMem, Finset.card_pair h13]
        simp [hx0_ne1, hx0_ne3]
    · intro heq
      have : x0 ∈ e0 := by rw [← heq]; simp
      exact hx0_mem.2 this
  have ht3 : ({x0, x1, x2} : Finset α) ∈ S := by
    apply hother
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [hQ_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl <;> simp
      · rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
        simp [hx0_ne1, hx0_ne2]
    · intro heq
      have : x0 ∈ e0 := by rw [← heq]; simp
      exact hx0_mem.2 this
  exact ⟨x0, x1, x2, x3, hx0_ne1, hx0_ne2, hx0_ne3, h12, h13, h23, hQ_eq, ht1, ht2, ht3,
    by rwa [← he0_tri]⟩

private def ok4 (a b c : Fin 4) : Bool :=
  (a == b && b == c) ||
  (a == b && c.val == (a.val + 1) % 4) ||
  (a == c && b.val == (a.val + 1) % 4) ||
  (b == c && a.val == (b.val + 1) % 4)

private lemma ok4_four_three :
    ∀ c0 c1 c2 c3 : Fin 4,
      ok4 c0 c2 c3 = true → ok4 c0 c1 c3 = true → ok4 c0 c1 c2 = true → ok4 c1 c2 c3 = true := by
  decide

private lemma c4_iff_ok4 {α : Type*} [DecidableEq α] (part : α → ℕ)
    (u v w : α) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : part u < 4) (hv : part v < 4) (hw : part w < 4) :
    ((∃ r : ℕ, r < 4 ∧ ∀ x ∈ ({u, v, w} : Finset α), part x = r) ∨
     (∃ r : ℕ, r < 4 ∧ (({u, v, w} : Finset α).filter (fun x => part x = r)).card = 2 ∧
       (({u, v, w} : Finset α).filter (fun x => part x = (r + 1) % 4)).card = 1)) ↔
    ok4 ⟨part u, hu⟩ ⟨part v, hv⟩ ⟨part w, hw⟩ = true := by
  have hfc : ∀ r : ℕ,
      (({u, v, w} : Finset α).filter (fun x => part x = r)).card =
      (if part u = r then 1 else 0) + (if part v = r then 1 else 0) + (if part w = r then 1 else 0) := by
    intro r
    by_cases hu_r : part u = r <;> by_cases hv_r : part v = r <;> by_cases hw_r : part w = r <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hu_r, hv_r, hw_r, huv, huw, hvw]
  simp only [ok4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff, hfc]
  constructor
  · rintro (⟨r, _, hall⟩ | ⟨r, hr, h2, h1⟩)
    · left; left; left
      exact ⟨(hall u (by simp)).trans (hall v (by simp)).symm,
             (hall v (by simp)).trans (hall w (by simp)).symm⟩
    · by_cases hu_r : part u = r <;> by_cases hv_r : part v = r <;> by_cases hw_r : part w = r <;>
        simp only [hu_r, hv_r, hw_r, ↓reduceIte] at h2 <;> try omega
      · left; left; right
        have hne : part u ≠ (r + 1) % 4 := by omega
        have hne2 : part v ≠ (r + 1) % 4 := by omega
        simp only [hne, hne2, ↓reduceIte] at h1
        have hw1 : part w = (r + 1) % 4 := by
          by_contra h
          simp [h] at h1
        exact ⟨by omega, by omega⟩
      · left; right
        have hne : part u ≠ (r + 1) % 4 := by omega
        have hne2 : part w ≠ (r + 1) % 4 := by omega
        simp only [hne, hne2, ↓reduceIte] at h1
        have hv1 : part v = (r + 1) % 4 := by
          by_contra h
          simp [h] at h1
        exact ⟨by omega, by omega⟩
      · right
        have hne : part v ≠ (r + 1) % 4 := by omega
        have hne2 : part w ≠ (r + 1) % 4 := by omega
        simp only [hne, hne2, ↓reduceIte] at h1
        have hu1 : part u = (r + 1) % 4 := by
          by_contra h
          simp [h] at h1
        exact ⟨by omega, by omega⟩
  · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · left
      refine ⟨part u, hu, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · right
      refine ⟨part u, hu, ?_, ?_⟩
      · have hne : part w ≠ part v := by omega
        simp [h1, hne]
      · have hne : part u ≠ (part u + 1) % 4 := by omega
        have hne2 : part v ≠ (part u + 1) % 4 := by omega
        simp [hne, hne2, h2]
    · right
      refine ⟨part u, hu, ?_, ?_⟩
      · have hne : part v ≠ part w := by omega
        simp [h1, hne]
      · have hne : part u ≠ (part u + 1) % 4 := by omega
        have hne2 : part w ≠ (part u + 1) % 4 := by omega
        simp [hne, hne2, h2]
    · right
      refine ⟨part v, hv, ?_, ?_⟩
      · have hne : part u ≠ part w := by omega
        simp [h1, hne]
      · have hne : part v ≠ (part v + 1) % 4 := by omega
        have hne2 : part w ≠ (part v + 1) % 4 := by omega
        simp [hne, hne2, h2]

theorem Conjectures.TuranHypergraphs.ExtremalCoversFourThreeFree : (by
  classical
  exact
    (∀ (n : ℕ) (A B : Finset (Fin (2 * n))),
      Disjoint A B → A ∪ B = Finset.univ → A.card = n → B.card = n →
      ∀ Q ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 4,
        (Q.powersetCard 3 ∩ (A.powersetCard 3 ∪ B.powersetCard 3)).card ≠ 3) ∧
    (∀ m : ℕ,
      let part : Fin (4 * m) → ℕ := fun i => i.val / m
      let C4 : Finset (Finset (Fin (4 * m))) :=
        ((Finset.univ : Finset (Fin (4 * m))).powersetCard 3).filter (fun e =>
          (∃ r : ℕ, r < 4 ∧ ∀ x ∈ e, part x = r) ∨
          (∃ r : ℕ, r < 4 ∧ (e.filter (fun x => part x = r)).card = 2 ∧
            (e.filter (fun x => part x = (r + 1) % 4)).card = 1))
      ∀ Q ∈ (Finset.univ : Finset (Fin (4 * m))).powersetCard 4, (Q.powersetCard 3 ∩ C4).card ≠ 3) ∧
    (∀ (N : ℕ) (G : Fin N → Fin N → Prop),
      (∀ x, ¬ G x x) →
      (∀ x y, G x y → G y x) →
      let Mono : Finset (Finset (Fin N)) :=
        ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))
      ∀ Q ∈ (Finset.univ : Finset (Fin N)).powersetCard 4, (Q.powersetCard 3 ∩ Mono).card ≠ 3)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n A B hdisj hunion _ _ Q hQ hcard
    have hQ4 : Q.card = 4 := (Finset.mem_powersetCard.mp hQ).2
    obtain ⟨x0, x1, x2, x3, h01, h02, h03, h12, h13, h23, _, ht1, ht2, ht3, ht0⟩ :=
      card_four_three_extract Q hQ4 (A.powersetCard 3 ∪ B.powersetCard 3) hcard
    have hx0_mem : x0 ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ x0
    rw [Finset.mem_union] at hx0_mem
    have hstep : ∀ (X Y : Finset (Fin (2 * n))),
        Disjoint X Y → x0 ∈ X →
        ({x0, x2, x3} : Finset (Fin (2 * n))) ∈ X.powersetCard 3 ∪ Y.powersetCard 3 →
        ({x0, x1, x3} : Finset (Fin (2 * n))) ∈ X.powersetCard 3 ∪ Y.powersetCard 3 →
        ({x1, x2, x3} : Finset (Fin (2 * n))) ∈ X.powersetCard 3 ∪ Y.powersetCard 3 := by
      intro X Y hXY hx0X h1 h2
      have h1X : ({x0, x2, x3} : Finset (Fin (2 * n))) ⊆ X := by
        rcases Finset.mem_union.mp h1 with ha | hb
        · exact (Finset.mem_powersetCard.mp ha).1
        · exfalso
          exact Finset.disjoint_left.mp hXY hx0X ((Finset.mem_powersetCard.mp hb).1 (by simp))
      have h2X : ({x0, x1, x3} : Finset (Fin (2 * n))) ⊆ X := by
        rcases Finset.mem_union.mp h2 with ha | hb
        · exact (Finset.mem_powersetCard.mp ha).1
        · exfalso
          exact Finset.disjoint_left.mp hXY hx0X ((Finset.mem_powersetCard.mp hb).1 (by simp))
      apply Finset.mem_union_left
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact h2X (by simp)
        · exact h1X (by simp)
        · exact h1X (by simp)
      · rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h13]
    rcases hx0_mem with hx0A | hx0B
    · exact ht0 (hstep A B hdisj hx0A ht1 ht2)
    · have ht1' : ({x0, x2, x3} : Finset (Fin (2 * n))) ∈ B.powersetCard 3 ∪ A.powersetCard 3 := by
        simpa [Finset.union_comm] using ht1
      have ht2' : ({x0, x1, x3} : Finset (Fin (2 * n))) ∈ B.powersetCard 3 ∪ A.powersetCard 3 := by
        simpa [Finset.union_comm] using ht2
      have h0' := hstep B A hdisj.symm hx0B ht1' ht2'
      rw [Finset.union_comm] at h0'
      exact ht0 h0'
  · intro m part C4 Q hQ hcard
    have hQ4 : Q.card = 4 := (Finset.mem_powersetCard.mp hQ).2
    have hm_pos : 0 < m := by
      have hle : Q.card ≤ Fintype.card (Fin (4 * m)) := Finset.card_le_univ Q
      rw [hQ4, Fintype.card_fin] at hle
      omega
    have hpart_lt : ∀ x : Fin (4 * m), part x < 4 := by
      intro x
      dsimp only [part]
      exact Nat.div_lt_of_lt_mul (by linarith [x.isLt])
    obtain ⟨x0, x1, x2, x3, h01, h02, h03, h12, h13, h23, _, ht1, ht2, ht3, ht0⟩ :=
      card_four_three_extract Q hQ4 C4 hcard
    have hok1 : ok4 ⟨part x0, hpart_lt x0⟩ ⟨part x2, hpart_lt x2⟩ ⟨part x3, hpart_lt x3⟩ = true :=
      (c4_iff_ok4 part x0 x2 x3 h02 h03 h23 (hpart_lt x0) (hpart_lt x2) (hpart_lt x3)).mp
        (Finset.mem_filter.mp ht1).2
    have hok2 : ok4 ⟨part x0, hpart_lt x0⟩ ⟨part x1, hpart_lt x1⟩ ⟨part x3, hpart_lt x3⟩ = true :=
      (c4_iff_ok4 part x0 x1 x3 h01 h03 h13 (hpart_lt x0) (hpart_lt x1) (hpart_lt x3)).mp
        (Finset.mem_filter.mp ht2).2
    have hok3 : ok4 ⟨part x0, hpart_lt x0⟩ ⟨part x1, hpart_lt x1⟩ ⟨part x2, hpart_lt x2⟩ = true :=
      (c4_iff_ok4 part x0 x1 x2 h01 h02 h12 (hpart_lt x0) (hpart_lt x1) (hpart_lt x2)).mp
        (Finset.mem_filter.mp ht3).2
    have hok0 := ok4_four_three _ _ _ _ hok1 hok2 hok3
    have hcond0 := (c4_iff_ok4 part x1 x2 x3 h12 h13 h23 (hpart_lt x1) (hpart_lt x2) (hpart_lt x3)).mpr hok0
    apply ht0
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, hcond0⟩
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  · intro N G _ hsymm Mono Q hQ hcard
    have hQ4 : Q.card = 4 := (Finset.mem_powersetCard.mp hQ).2
    obtain ⟨x0, x1, x2, x3, h01, h02, h03, h12, h13, h23, _, ht1, ht2, ht3, ht0⟩ :=
      card_four_three_extract Q hQ4 Mono hcard
    have hm1 := (Finset.mem_filter.mp ht1).2
    have hm2 := (Finset.mem_filter.mp ht2).2
    have hm3 := (Finset.mem_filter.mp ht3).2
    have hcard0 : ({x1, x2, x3} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h13]
    rcases hm1 with hc1 | hi1
    · have h03G : G x0 x3 := hc1 x0 (by simp) x3 (by simp) h03
      have h02G : G x0 x2 := hc1 x0 (by simp) x2 (by simp) h02
      have h23G : G x2 x3 := hc1 x2 (by simp) x3 (by simp) h23
      have hc2 : ∀ u ∈ ({x0, x1, x3} : Finset (Fin N)), ∀ v ∈ ({x0, x1, x3} : Finset (Fin N)), u ≠ v → G u v := by
        rcases hm2 with hc2 | hi2
        · exact hc2
        · exact absurd h03G (hi2 x0 (by simp) x3 (by simp) h03)
      have hc3 : ∀ u ∈ ({x0, x1, x2} : Finset (Fin N)), ∀ v ∈ ({x0, x1, x2} : Finset (Fin N)), u ≠ v → G u v := by
        rcases hm3 with hc3 | hi3
        · exact hc3
        · exact absurd h02G (hi3 x0 (by simp) x2 (by simp) h02)
      have h13G : G x1 x3 := hc2 x1 (by simp) x3 (by simp) h13
      have h12G : G x1 x2 := hc3 x1 (by simp) x2 (by simp) h12
      apply ht0
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hcard0⟩, Or.inl ?_⟩
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact h12G
      · exact h13G
      · exact hsymm _ _ h12G
      · exact absurd rfl huv
      · exact h23G
      · exact hsymm _ _ h13G
      · exact hsymm _ _ h23G
      · exact absurd rfl huv
    · have h03N : ¬ G x0 x3 := hi1 x0 (by simp) x3 (by simp) h03
      have h02N : ¬ G x0 x2 := hi1 x0 (by simp) x2 (by simp) h02
      have h23N : ¬ G x2 x3 := hi1 x2 (by simp) x3 (by simp) h23
      have hi2 : ∀ u ∈ ({x0, x1, x3} : Finset (Fin N)), ∀ v ∈ ({x0, x1, x3} : Finset (Fin N)), u ≠ v → ¬ G u v := by
        rcases hm2 with hc2 | hi2
        · exact absurd (hc2 x0 (by simp) x3 (by simp) h03) h03N
        · exact hi2
      have hi3 : ∀ u ∈ ({x0, x1, x2} : Finset (Fin N)), ∀ v ∈ ({x0, x1, x2} : Finset (Fin N)), u ≠ v → ¬ G u v := by
        rcases hm3 with hc3 | hi3
        · exact absurd (hc3 x0 (by simp) x2 (by simp) h02) h02N
        · exact hi3
      have h13N : ¬ G x1 x3 := hi2 x1 (by simp) x3 (by simp) h13
      have h12N : ¬ G x1 x2 := hi3 x1 (by simp) x2 (by simp) h12
      apply ht0
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hcard0⟩, Or.inr ?_⟩
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact h12N
      · exact h13N
      · exact fun h => h12N (hsymm _ _ h)
      · exact absurd rfl huv
      · exact h23N
      · exact fun h => h13N (hsymm _ _ h)
      · exact fun h => h23N (hsymm _ _ h)
      · exact absurd rfl huv
