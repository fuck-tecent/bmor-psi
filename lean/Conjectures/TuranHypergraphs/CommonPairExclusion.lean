import Mathlib

namespace Conjectures.TuranHypergraphs.CommonPairExclusionAux

lemma tight_degree_pair {n : ℕ} {A B : Finset (Fin (2 * n))} {H X : Finset (Finset (Fin (2 * n)))}
    (hDisj : Disjoint A B) (hABuniv : A ∪ B = Finset.univ) (hBcard : B.card = n)
    (hHsub : H ⊆ A.powersetCard 3 ∪ B.powersetCard 3)
    (hXsub : X ⊆ (Finset.univ : Finset (Fin (2 * n))).powersetCard 3 \ (A.powersetCard 3 ∪ B.powersetCard 3))
    (hCov : ∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 5, ∃ e ∈ (A.powersetCard 3 ∪ B.powersetCard 3) \ H ∪ X, e ⊆ S)
    {h : Finset (Fin (2 * n))} (hhH : h ∈ H) (hhA : h ⊆ A) (hXle : X.card + 1 ≤ n) :
    h.card = 3 ∧ (∀ x ∈ X, x ∩ A ⊆ h) ∧ n ≤ (X.filter (fun x => (x ∩ A).card = 2)).card + 2 := by
  have hBase := hHsub hhH
  have hhCard : h.card = 3 := by
    rcases Finset.mem_union.mp hBase with hhA' | hhB'
    · exact (Finset.mem_powersetCard.mp hhA').2
    · have hcard : h.card = 3 := (Finset.mem_powersetCard.mp hhB').2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < h.card)
      exact absurd ((Finset.mem_powersetCard.mp hhB').1 hz) ((Finset.disjoint_left.mp hDisj) (hhA hz))
  let F1 := X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
  let F2 := X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
  have hF1_sub : F1 ⊆ X := Finset.filter_subset _ _
  have hF2_sub : F2 ⊆ X := Finset.filter_subset _ _
  have hF1_chars : ∀ x ∈ F1, (x ∩ A).card = 2 ∧ (x ∩ B).card = 1 ∧ x ∩ A ⊆ h := by
    intro x hx
    obtain ⟨_, b, hbB, p, hp, rfl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp_sub, hp_card⟩ := Finset.mem_powersetCard.mp hp
    have hpA : p ⊆ A := hp_sub.trans hhA
    have hinterA : insert b p ∩ A = p := by
      refine Finset.ext fun z => ?_
      rw [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hzp, hzA⟩
        · exact absurd hbB ((Finset.disjoint_left.mp hDisj) hzA)
        · exact hzp
      · intro hzp; exact ⟨Or.inr hzp, hpA hzp⟩
    have hinterB : insert b p ∩ B = {b} := by
      refine Finset.ext fun z => ?_
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hzp, _⟩
        · rfl
        · exact absurd hbB (fun _ => (Finset.disjoint_left.mp hDisj) (hpA hzp) ‹_›)
      · rintro rfl; exact ⟨Or.inl rfl, hbB⟩
    rw [hinterA, hinterB, hp_card, Finset.card_singleton]
    exact ⟨rfl, rfl, hp_sub⟩
  have hF2_chars : ∀ x ∈ F2, (x ∩ A).card = 1 ∧ (x ∩ B).card = 2 ∧ x ∩ A ⊆ h := by
    intro x hx
    obtain ⟨_, a, hah, q, hq, rfl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hqB, hq_card⟩ := Finset.mem_powersetCard.mp hq
    have haA : a ∈ A := hhA hah
    have hinterA : insert a q ∩ A = {a} := by
      refine Finset.ext fun z => ?_
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hzq, _⟩
        · rfl
        · exact absurd (hqB hzq) ((Finset.disjoint_left.mp hDisj) ‹_›)
      · rintro rfl; exact ⟨Or.inl rfl, haA⟩
    have hinterB : insert a q ∩ B = q := by
      refine Finset.ext fun z => ?_
      rw [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hzq, hzB⟩
        · exact absurd hzB ((Finset.disjoint_left.mp hDisj) haA)
        · exact hzq
      · intro hzq; exact ⟨Or.inr hzq, hqB hzq⟩
    rw [hinterA, hinterB, Finset.card_singleton, hq_card]
    exact ⟨rfl, rfl, Finset.singleton_subset_iff.mpr hah⟩
  have hDisjF : Disjoint F1 F2 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have h1 := (hF1_chars x hx1).1
    have h2 := (hF2_chars x hx2).1
    omega
  let M1 := F1.biUnion (fun x => x ∩ B)
  have hM1_sub : M1 ⊆ B := by
    intro z hz
    obtain ⟨_, _, hzB⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_inter.mp hzB).2
  have hM1_le : M1.card ≤ F1.card := by
    calc M1.card ≤ ∑ x ∈ F1, (x ∩ B).card := Finset.card_biUnion_le
      _ = ∑ _x ∈ F1, 1 := Finset.sum_congr rfl (fun x hx => (hF1_chars x hx).2.1)
      _ = F1.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  let U := B \ M1
  have hU_card : U.card = n - M1.card := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset hM1_sub, hBcard]
  have hU_pairs : U.powersetCard 2 ⊆ F2.image (fun x => x ∩ B) := by
    intro q hq
    obtain ⟨hqU, hqcard⟩ := Finset.mem_powersetCard.mp hq
    have hqB : q ⊆ B := hqU.trans Finset.sdiff_subset
    have hdisj_hq : Disjoint h q := hDisj.mono hhA hqB
    let S := h ∪ q
    have hScard : S.card = 5 := by
      dsimp only [S]
      rw [Finset.card_union_of_disjoint hdisj_hq, hhCard, hqcard]
    obtain ⟨x, hxPack, hxS⟩ := hCov S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩)
    have hxX : x ∈ X := by
      rcases Finset.mem_union.mp hxPack with hxBase | hxX
      · have hxB := (Finset.mem_sdiff.mp hxBase).1
        have hxH := (Finset.mem_sdiff.mp hxBase).2
        rcases Finset.mem_union.mp hxB with hxA | hxB'
        · obtain ⟨hxAsub, hxcard⟩ := Finset.mem_powersetCard.mp hxA
          have hx_h : x ⊆ h := fun z hz => by
            rcases Finset.mem_union.mp (hxS hz) with hzh | hzq
            · exact hzh
            · exact absurd (hqB hzq) ((Finset.disjoint_left.mp hDisj) (hxAsub hz))
          have hxeq : x = h := Finset.eq_of_subset_of_card_le hx_h (by rw [hxcard, hhCard])
          exact absurd (hxeq ▸ hhH) hxH
        · obtain ⟨hxBsub, hxcard⟩ := Finset.mem_powersetCard.mp hxB'
          have hx_q : x ⊆ q := fun z hz => by
            rcases Finset.mem_union.mp (hxS hz) with hzh | hzq
            · exact absurd (hxBsub hz) ((Finset.disjoint_left.mp hDisj) (hhA hzh))
            · exact hzq
          have hle := (Finset.card_le_card hx_q).trans hqcard.le
          omega
      · exact hxX
    have hxAll := (Finset.mem_sdiff.mp (hXsub hxX)).1
    have hxNotBase := (Finset.mem_sdiff.mp (hXsub hxX)).2
    have hxCard : x.card = 3 := (Finset.mem_powersetCard.mp hxAll).2
    have hxA_sub : x ∩ A ⊆ h := fun z hz => by
      rcases Finset.mem_union.mp (hxS (Finset.mem_inter.mp hz).1) with hzh | hzq
      · exact hzh
      · exact absurd (hqB hzq) ((Finset.disjoint_left.mp hDisj) (Finset.mem_inter.mp hz).2)
    have hxB_sub : x ∩ B ⊆ q := fun z hz => by
      rcases Finset.mem_union.mp (hxS (Finset.mem_inter.mp hz).1) with hzh | hzq
      · exact absurd (Finset.mem_inter.mp hz).2 ((Finset.disjoint_left.mp hDisj) (hhA hzh))
      · exact hzq
    have hsplit : x = (x ∩ A) ∪ (x ∩ B) := by
      refine Finset.ext fun z => ?_
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
      constructor
      · intro hzx
        have hzu : z ∈ A ∪ B := hABuniv ▸ Finset.mem_univ z
        rcases Finset.mem_union.mp hzu with hzA | hzB
        · exact Or.inl ⟨hzx, hzA⟩
        · exact Or.inr ⟨hzx, hzB⟩
      · rintro (⟨hzx, _⟩ | ⟨hzx, _⟩) <;> exact hzx
    have hdisj_x : Disjoint (x ∩ A) (x ∩ B) := hDisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum_card : (x ∩ A).card + (x ∩ B).card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj_x, ← hsplit, hxCard]
    have hxA_pos : 0 < (x ∩ A).card := by
      by_contra h0
      have h0' : (x ∩ A).card = 0 := by omega
      have hxB3 : (x ∩ B).card = 3 := by omega
      have hle := (Finset.card_le_card hxB_sub).trans hqcard.le
      omega
    have hxB_pos : 0 < (x ∩ B).card := by
      by_contra h0
      have h0' : (x ∩ B).card = 0 := by omega
      have hxBemp : x ∩ B = ∅ := Finset.card_eq_zero.mp h0'
      have hx_sub_A : x ⊆ A := by
        rw [hsplit, hxBemp, Finset.union_empty]
        exact Finset.inter_subset_right
      exact hxNotBase (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hx_sub_A, hxCard⟩))
    have hxB_le2 : (x ∩ B).card ≤ 2 := (Finset.card_le_card hxB_sub).trans hqcard.le
    rcases (by omega : (x ∩ B).card = 1 ∨ (x ∩ B).card = 2) with hxB1 | hxB2
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hxB1
      have hb_mem : b ∈ x ∩ B := hb ▸ Finset.mem_singleton_self b
      have hbB : b ∈ B := (Finset.mem_inter.mp hb_mem).2
      have hbU : b ∈ U := hqU (hxB_sub hb_mem)
      have hx_in_F1 : x ∈ F1 := by
        refine Finset.mem_filter.mpr ⟨hxX, b, hbB, x ∩ A, Finset.mem_powersetCard.mpr ⟨hxA_sub, by omega⟩, ?_⟩
        conv_lhs => rw [hsplit, hb, Finset.union_comm, Finset.singleton_union]
      have hb_in_M1 : b ∈ M1 := Finset.mem_biUnion.mpr ⟨x, hx_in_F1, hb_mem⟩
      exact absurd hb_in_M1 (Finset.mem_sdiff.mp hbU).2
    · have hxq : x ∩ B = q := Finset.eq_of_subset_of_card_le hxB_sub (by rw [hxB2, hqcard])
      have hxA1 : (x ∩ A).card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hxA1
      have ha_mem : a ∈ x ∩ A := ha ▸ Finset.mem_singleton_self a
      have hah : a ∈ h := hxA_sub ha_mem
      have hx_in_F2 : x ∈ F2 := by
        refine Finset.mem_filter.mpr ⟨hxX, a, hah, q, Finset.mem_powersetCard.mpr ⟨hqB, hqcard⟩, ?_⟩
        conv_lhs => rw [hsplit, ha, hxq, Finset.singleton_union]
      exact Finset.mem_image.mpr ⟨x, hx_in_F2, hxq⟩
  have hchoose_le : U.card.choose 2 ≤ F2.card := by
    calc U.card.choose 2 = (U.powersetCard 2).card := (Finset.card_powersetCard 2 U).symm
      _ ≤ (F2.image (fun x => x ∩ B)).card := Finset.card_le_card hU_pairs
      _ ≤ F2.card := Finset.card_image_le
  have hsumF_le : F1.card + F2.card ≤ X.card := by
    rw [← Finset.card_union_of_disjoint hDisjF]
    exact Finset.card_le_card (Finset.union_subset hF1_sub hF2_sub)
  have hU_lb : n - F1.card ≤ U.card := by omega
  have hch_mul : U.card * (U.card - 1) ≤ 2 * F2.card := by
    rw [Nat.choose_two_right] at hchoose_le
    obtain ⟨t, ht⟩ := Nat.even_mul_pred_self U.card
    rw [ht, ← two_mul, Nat.mul_div_cancel_left _ (by decide)] at hchoose_le
    omega
  have hU_le2 : U.card ≤ 2 := by
    by_contra hge3
    have hU3 : 3 ≤ U.card := by omega
    have hF2_ub : F2.card ≤ U.card - 1 := by omega
    have h1 : U.card * (U.card - 1) ≤ 2 * (U.card - 1) := hch_mul.trans (by omega)
    have hpos : 0 < U.card - 1 := by omega
    nlinarith
  have hU_ne0 : U.card ≠ 0 := by
    intro h0
    have hM1n : M1.card = n := by omega
    omega
  have hF1_ge : n - 2 ≤ F1.card := by
    rcases (by omega : U.card = 1 ∨ U.card = 2) with h1 | h2
    · rw [h1] at hU_lb; omega
    · rw [h2] at hch_mul hU_lb; omega
  have hsum_ge : n - 1 ≤ F1.card + F2.card := by
    rcases (by omega : U.card = 1 ∨ U.card = 2) with h1 | h2
    · rw [h1] at hU_lb; omega
    · rw [h2] at hch_mul hU_lb; omega
  have hAdj_eq : F1 ∪ F2 = X := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset hF1_sub hF2_sub) ?_
    rw [Finset.card_union_of_disjoint hDisjF]
    omega
  refine ⟨hhCard, fun x hx => ?_, ?_⟩
  · have hx' : x ∈ F1 ∪ F2 := hAdj_eq.symm ▸ hx
    rcases Finset.mem_union.mp hx' with hx1 | hx2
    · exact (hF1_chars x hx1).2.2
    · exact (hF2_chars x hx2).2.2
  · have hF1_sub_D : F1 ⊆ X.filter (fun x => (x ∩ A).card = 2) := by
      intro x hx1
      exact Finset.mem_filter.mpr ⟨hF1_sub hx1, (hF1_chars x hx1).1⟩
    have hle := Finset.card_le_card hF1_sub_D
    omega

end Conjectures.TuranHypergraphs.CommonPairExclusionAux

theorem Conjectures.TuranHypergraphs.CommonPairExclusion : (by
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
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    (3 ≤ n → ∀ A B H X, Legal A B H X → Side A H = H → H.Nonempty → X.card + 1 ≤ n → H.card ≤ n-2)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Side hn3
    A B H X ⟨⟨⟨hDisj, hABuniv, hAcard, hBcard⟩, hHsub, hXsub⟩, ⟨_, hCov⟩⟩ hSide hHne hXle
  have hmem_A : ∀ h ∈ H, h ⊆ A := fun h hh =>
    (Finset.mem_filter.mp (by rw [hSide]; exact hh : h ∈ Side A H)).2
  obtain ⟨h₀, hh₀H⟩ := hHne
  obtain ⟨_, _, hD2⟩ := Conjectures.TuranHypergraphs.CommonPairExclusionAux.tight_degree_pair
    hDisj hABuniv hBcard hHsub hXsub hCov hh₀H (hmem_A h₀ hh₀H) hXle
  have hD2' : n ≤ (X.filter (fun x => (x ∩ A).card = 2)).card + 2 := by convert hD2
  have hpos : 0 < (X.filter (fun x => (x ∩ A).card = 2)).card := by omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos
  have hx₀X : x₀ ∈ X := (Finset.mem_filter.mp hx₀).1
  have hx₀2 : (x₀ ∩ A).card = 2 := (Finset.mem_filter.mp hx₀).2
  let p : Block := x₀ ∩ A
  have hpA : p ⊆ A := Finset.inter_subset_right
  have hp_all : ∀ h ∈ H, p ⊆ h ∧ h.card = 3 := by
    intro h hhH
    obtain ⟨hhc, hsub, _⟩ := Conjectures.TuranHypergraphs.CommonPairExclusionAux.tight_degree_pair
      hDisj hABuniv hBcard hHsub hXsub hCov hhH (hmem_A h hhH) hXle
    exact ⟨hsub x₀ hx₀X, hhc⟩
  have himg_sub : H.image (fun h => h \ p) ⊆ (A \ p).powersetCard 1 := by
    intro s hs
    obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hph, hhc⟩ := hp_all h hhH
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (hmem_A h hhH) Finset.Subset.rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hph, hhc, hx₀2]
  have himg_inj : Set.InjOn (fun h => h \ p) (H : Set Block) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have hp₁ := (hp_all h₁ hh₁).1
    have hp₂ := (hp_all h₂ hh₂).1
    dsimp only at heq
    calc h₁ = p ∪ (h₁ \ p) := (Finset.union_sdiff_of_subset hp₁).symm
      _ = p ∪ (h₂ \ p) := by rw [heq]
      _ = h₂ := Finset.union_sdiff_of_subset hp₂
  calc H.card = (H.image (fun h => h \ p)).card := (Finset.card_image_of_injOn himg_inj).symm
    _ ≤ ((A \ p).powersetCard 1).card := Finset.card_le_card himg_sub
    _ = (A \ p).card := by rw [Finset.card_powersetCard, Nat.choose_one_right]
    _ = n - 2 := by rw [Finset.card_sdiff_of_subset hpA, hAcard, hx₀2]
