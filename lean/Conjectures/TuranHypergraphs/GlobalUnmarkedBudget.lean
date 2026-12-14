import Mathlib

theorem Conjectures.TuranHypergraphs.GlobalUnmarkedBudget : (by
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
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Unmarked : Block → Block → Fam → Block → ℕ := fun A B X h => ((Opp A B h) \ Marks (Opp A B h) X h).card
    let Unsum : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, Unmarked A B X h
    let Primary : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, (First (Opp A B h) X h).card
    let Secondary : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, (Second (Opp A B h) X h).card
    (∀ A B H X, Legal A B H X → n * H.card ≤ Primary A B H X + Unsum A B H X ∧ Unsum A B H X ^ 2 ≤ H.card * (2 * Secondary A B H X + Unsum A B H X))) := by
  classical
  intro n
  dsimp only
  intro A B H X hLeg
  rcases hLeg with ⟨⟨⟨hDisj, hUnion, hAcard, hBcard⟩, hHsub, hXsub⟩, _, hCov⟩
  have hLocal1 : ∀ (P Q : Finset (Fin (2 * n))),
      Disjoint P Q → Q.card = n →
      ∀ h ∈ H, h ⊆ P →
      n ≤ (X.filter (fun x => ∃ b ∈ Q, ∃ p ∈ h.powersetCard 2, x = insert b p)).card +
        (Q \ Q.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)).card := by
    intro P Q hPQ hQcard h _ hhP
    let M : Finset (Fin (2 * n)) := Q.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    have hMsub : M ⊆ Q := Finset.filter_subset _ _
    have hSplitCard : (Q \ M).card + M.card = n := by
      rw [Finset.card_sdiff_add_card_eq_card hMsub, hQcard]
    have hMle : M.card ≤ (X.filter (fun x => ∃ b ∈ Q, ∃ p ∈ h.powersetCard 2, x = insert b p)).card := by
      have hSubImg : M.image (fun b => ({b} : Finset (Fin (2 * n)))) ⊆
          (X.filter (fun x => ∃ b ∈ Q, ∃ p ∈ h.powersetCard 2, x = insert b p)).image (fun x => x ∩ Q) := by
        intro s hs
        obtain ⟨b, hbM, rfl⟩ := Finset.mem_image.mp hs
        rcases Finset.mem_filter.mp hbM with ⟨hbQ, p, hp2, hbpX⟩
        have hpSub : p ⊆ h := (Finset.mem_powersetCard.mp hp2).1
        have hInter : insert b p ∩ Q = {b} := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hvp, hvQ⟩
            · rfl
            · exact (Finset.disjoint_left.mp hPQ (hhP (hpSub hvp)) hvQ).elim
          · rintro rfl
            exact ⟨Or.inl rfl, hbQ⟩
        exact Finset.mem_image.mpr ⟨insert b p, Finset.mem_filter.mpr ⟨hbpX, b, hbQ, p, hp2, rfl⟩, hInter⟩
      calc
        M.card = (M.image (fun b => ({b} : Finset (Fin (2 * n))))).card :=
          (Finset.card_image_of_injective M Finset.singleton_injective).symm
        _ ≤ ((X.filter (fun x => ∃ b ∈ Q, ∃ p ∈ h.powersetCard 2, x = insert b p)).image (fun x => x ∩ Q)).card :=
          Finset.card_le_card hSubImg
        _ ≤ (X.filter (fun x => ∃ b ∈ Q, ∃ p ∈ h.powersetCard 2, x = insert b p)).card :=
          Finset.card_image_le
    change n ≤ (X.filter (fun x => ∃ b ∈ Q, ∃ p ∈ h.powersetCard 2, x = insert b p)).card + (Q \ M).card
    omega
  have hLocal2 : ∀ (P Q : Finset (Fin (2 * n))),
      Disjoint P Q →
      (∀ e ∈ A.powersetCard 3 ∪ B.powersetCard 3, e ⊆ P ∨ e ⊆ Q) →
      ∀ h ∈ H, h ⊆ P →
      (Q \ Q.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)).card ^ 2 ≤
        2 * (X.filter (fun x => ∃ a ∈ h, ∃ q ∈ Q.powersetCard 2, x = insert a q)).card +
        (Q \ Q.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)).card := by
    intro P Q hPQ hBaseSide h hhH hhP
    have hhBase : h ∈ A.powersetCard 3 ∪ B.powersetCard 3 := hHsub hhH
    have hhCard : h.card = 3 := by
      rcases Finset.mem_union.mp hhBase with hA | hB
      · exact (Finset.mem_powersetCard.mp hA).2
      · exact (Finset.mem_powersetCard.mp hB).2
    let U : Finset (Fin (2 * n)) := Q \ Q.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    have hUsubQ : U ⊆ Q := Finset.sdiff_subset
    have hSubImg : U.powersetCard 2 ⊆
        (X.filter (fun x => ∃ a ∈ h, ∃ q ∈ Q.powersetCard 2, x = insert a q)).image (fun x => x ∩ Q) := by
      intro q hq
      rcases Finset.mem_powersetCard.mp hq with ⟨hqU, hq2⟩
      have hqQ : q ⊆ Q := hqU.trans hUsubQ
      have hDisjhq : Disjoint h q := hPQ.mono hhP hqQ
      have hSWins : h ∪ q ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 5 := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_union_of_disjoint hDisjhq, hhCard, hq2]
      obtain ⟨x, hxPack, hxSub⟩ := hCov (h ∪ q) hSWins
      have hxX : x ∈ X := by
        rcases Finset.mem_union.mp hxPack with hxBH | hxX
        · exfalso
          rcases Finset.mem_sdiff.mp hxBH with ⟨hxBase, hxNotH⟩
          have hxCard : x.card = 3 := by
            rcases Finset.mem_union.mp hxBase with hA | hB
            · exact (Finset.mem_powersetCard.mp hA).2
            · exact (Finset.mem_powersetCard.mp hB).2
          rcases hBaseSide x hxBase with hxP | hxQ
          · have hxSubH : x ⊆ h := by
              intro v hv
              rcases Finset.mem_union.mp (hxSub hv) with hvh | hvq
              · exact hvh
              · exact (Finset.disjoint_left.mp hPQ (hxP hv) (hqQ hvq)).elim
            have hxeq : x = h := Finset.eq_of_subset_of_card_le hxSubH (by rw [hhCard, hxCard])
            exact hxNotH (hxeq ▸ hhH)
          · have hxSubQ : x ⊆ q := by
              intro v hv
              rcases Finset.mem_union.mp (hxSub hv) with hvh | hvq
              · exact (Finset.disjoint_left.mp hPQ (hhP hvh) (hxQ hv)).elim
              · exact hvq
            have hle := Finset.card_le_card hxSubQ
            omega
        · exact hxX
      have hxAll : x ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 3 := (Finset.mem_sdiff.mp (hXsub hxX)).1
      have hxCard : x.card = 3 := (Finset.mem_powersetCard.mp hxAll).2
      have hxh_union : (x ∩ h) ∪ (x ∩ q) = x := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hxSub]
      have hxh_disj : Disjoint (x ∩ h) (x ∩ q) := hDisjhq.mono Finset.inter_subset_right Finset.inter_subset_right
      have hCardSplit : (x ∩ h).card + (x ∩ q).card = 3 := by
        rw [← Finset.card_union_of_disjoint hxh_disj, hxh_union, hxCard]
      have hxq_le : (x ∩ q).card ≤ 2 := by
        simpa [hq2] using Finset.card_le_card (Finset.inter_subset_right : x ∩ q ⊆ q)
      have hxq_ne0 : (x ∩ q).card ≠ 0 := by
        intro h0
        have hxq_e : x ∩ q = ∅ := Finset.card_eq_zero.mp h0
        have hxh_eq : x ∩ h = x := by simpa [hxq_e] using hxh_union
        have hxSubH : x ⊆ h := hxh_eq ▸ Finset.inter_subset_right
        have hxeq : x = h := Finset.eq_of_subset_of_card_le hxSubH (by rw [hhCard, hxCard])
        exact (Finset.mem_sdiff.mp (hXsub hxX)).2 (hxeq ▸ hhBase)
      have hxq_ne1 : (x ∩ q).card ≠ 1 := by
        intro h1
        have hxh2 : (x ∩ h).card = 2 := by omega
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
        have hbq : b ∈ q := Finset.inter_subset_right (hb.symm ▸ Finset.mem_singleton_self b)
        have hbU : b ∈ U := hqU hbq
        have hxeq : x = insert b (x ∩ h) := by
          rw [← Finset.singleton_union, ← hb, Finset.union_comm, hxh_union]
        have hbMark : b ∈ Q.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X) := by
          refine Finset.mem_filter.mpr ⟨hqQ hbq, x ∩ h, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hxh2⟩, ?_⟩
          exact hxeq ▸ hxX
        exact (Finset.mem_sdiff.mp hbU).2 hbMark
      have hxq2 : (x ∩ q).card = 2 := by omega
      have hxh1 : (x ∩ h).card = 1 := by omega
      have hxq_eq : x ∩ q = q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hq2, hxq2])
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hxh1
      have hah : a ∈ h := Finset.inter_subset_right (ha.symm ▸ Finset.mem_singleton_self a)
      have hxeq : x = insert a q := by
        rw [← Finset.singleton_union, ← ha, ← hxq_eq, hxh_union]
      have hxQ_eq : x ∩ Q = q := by
        ext v
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hvx, hvQ⟩
          rcases Finset.mem_union.mp (hxSub hvx) with hvh | hvq
          · exact (Finset.disjoint_left.mp hPQ (hhP hvh) hvQ).elim
          · exact hvq
        · intro hvq
          exact ⟨hxq_eq ▸ hvq |> Finset.inter_subset_left, hqQ hvq⟩
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, a, hah, q, Finset.mem_powersetCard.mpr ⟨hqQ, hq2⟩, hxeq⟩, hxQ_eq⟩
    have hChoose : Nat.choose U.card 2 ≤ (X.filter (fun x => ∃ a ∈ h, ∃ q ∈ Q.powersetCard 2, x = insert a q)).card := by
      calc
        Nat.choose U.card 2 = (U.powersetCard 2).card := (Finset.card_powersetCard 2 U).symm
        _ ≤ ((X.filter (fun x => ∃ a ∈ h, ∃ q ∈ Q.powersetCard 2, x = insert a q)).image (fun x => x ∩ Q)).card := Finset.card_le_card hSubImg
        _ ≤ (X.filter (fun x => ∃ a ∈ h, ∃ q ∈ Q.powersetCard 2, x = insert a q)).card := Finset.card_image_le
    have hSq : U.card ^ 2 = 2 * Nat.choose U.card 2 + U.card := by
      have h2 := Nat.choose_two_right U.card
      rcases Nat.eq_zero_or_pos U.card with h0 | hpos
      · simp [h0]
      · have hEven : 2 ∣ U.card * (U.card - 1) := by
          rcases Nat.even_or_odd U.card with ⟨m, hm⟩ | ⟨m, hm⟩
          · refine ⟨m * (U.card - 1), ?_⟩
            rw [hm]; ring
          · have hm1 : U.card - 1 = 2 * m := by omega
            refine ⟨U.card * m, ?_⟩
            rw [hm1]; ring
        have hmul : 2 * (U.card * (U.card - 1) / 2) = U.card * (U.card - 1) := Nat.mul_div_cancel' hEven
        rw [h2, hmul]
        have hsub : U.card * (U.card - 1) + U.card = U.card * U.card := by
          have : U.card = (U.card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
          calc
            U.card * (U.card - 1) + U.card = U.card * (U.card - 1) + U.card * 1 := by ring
            _ = U.card * ((U.card - 1) + 1) := by rw [← Nat.mul_add]
            _ = U.card * U.card := by rw [← this]
        rw [sq, hsub]
    change U.card ^ 2 ≤ 2 * (X.filter (fun x => ∃ a ∈ h, ∃ q ∈ Q.powersetCard 2, x = insert a q)).card + U.card
    omega
  constructor
  · calc
      n * H.card = ∑ _h ∈ H, n := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ h ∈ H, ((X.filter (fun x => ∃ b ∈ (if h ⊆ A then B else A), ∃ p ∈ h.powersetCard 2, x = insert b p)).card +
          ((if h ⊆ A then B else A) \ (if h ⊆ A then B else A).filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)).card) := by
        refine Finset.sum_le_sum fun h hhH => ?_
        by_cases hhA : h ⊆ A
        · simp only [hhA, ↓reduceIte]
          exact hLocal1 A B hDisj hBcard h hhH hhA
        · simp only [hhA, ↓reduceIte]
          have hhB : h ⊆ B := by
            rcases Finset.mem_union.mp (hHsub hhH) with hA | hB
            · exact (hhA (Finset.mem_powersetCard.mp hA).1).elim
            · exact (Finset.mem_powersetCard.mp hB).1
          exact hLocal1 B A hDisj.symm hAcard h hhH hhB
      _ = (∑ h ∈ H, (X.filter (fun x => ∃ b ∈ (if h ⊆ A then B else A), ∃ p ∈ h.powersetCard 2, x = insert b p)).card) +
          ∑ h ∈ H, ((if h ⊆ A then B else A) \ (if h ⊆ A then B else A).filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)).card := by
        rw [Finset.sum_add_distrib]
  · let u : Finset (Fin (2 * n)) → ℕ := fun h =>
      ((if h ⊆ A then B else A) \ (if h ⊆ A then B else A).filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)).card
    have hCS : (∑ h ∈ H, u h) ^ 2 ≤ H.card * ∑ h ∈ H, (u h) ^ 2 := by
      have hnonneg : (0 : ℤ) ≤ ∑ a ∈ H, ∑ b ∈ H, ((u a : ℤ) - (u b : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hexp : (∑ a ∈ H, ∑ b ∈ H, ((u a : ℤ) - (u b : ℤ)) ^ 2) =
          2 * ((H.card : ℤ) * ∑ h ∈ H, (u h : ℤ) ^ 2 - (∑ h ∈ H, (u h : ℤ)) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      have hZ : (∑ h ∈ H, (u h : ℤ)) ^ 2 ≤ (H.card : ℤ) * ∑ h ∈ H, (u h : ℤ) ^ 2 := by linarith
      exact_mod_cast hZ
    have hSec : (∑ h ∈ H, (u h) ^ 2) ≤
        2 * (∑ h ∈ H, (X.filter (fun x => ∃ a ∈ h, ∃ q ∈ (if h ⊆ A then B else A).powersetCard 2, x = insert a q)).card) +
        ∑ h ∈ H, u h := by
      calc
        ∑ h ∈ H, (u h) ^ 2 ≤ ∑ h ∈ H, (2 * (X.filter (fun x => ∃ a ∈ h, ∃ q ∈ (if h ⊆ A then B else A).powersetCard 2, x = insert a q)).card + u h) := by
          refine Finset.sum_le_sum fun h hhH => ?_
          dsimp only [u]
          by_cases hhA : h ⊆ A
          · simp only [hhA, ↓reduceIte]
            exact hLocal2 A B hDisj (fun e he => by
              rcases Finset.mem_union.mp he with hA | hB
              · exact Or.inl (Finset.mem_powersetCard.mp hA).1
              · exact Or.inr (Finset.mem_powersetCard.mp hB).1) h hhH hhA
          · simp only [hhA, ↓reduceIte]
            have hhB : h ⊆ B := by
              rcases Finset.mem_union.mp (hHsub hhH) with hA | hB
              · exact (hhA (Finset.mem_powersetCard.mp hA).1).elim
              · exact (Finset.mem_powersetCard.mp hB).1
            exact hLocal2 B A hDisj.symm (fun e he => by
              rcases Finset.mem_union.mp he with hA | hB
              · exact Or.inr (Finset.mem_powersetCard.mp hA).1
              · exact Or.inl (Finset.mem_powersetCard.mp hB).1) h hhH hhB
        _ = 2 * (∑ h ∈ H, (X.filter (fun x => ∃ a ∈ h, ∃ q ∈ (if h ⊆ A then B else A).powersetCard 2, x = insert a q)).card) +
            ∑ h ∈ H, u h := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact hCS.trans (Nat.mul_le_mul_left H.card hSec)
