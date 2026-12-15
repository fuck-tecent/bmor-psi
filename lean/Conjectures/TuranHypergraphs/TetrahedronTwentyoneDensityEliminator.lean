import Mathlib

private lemma kns_count (N m : ℕ) (hm : 3 ≤ m) (e : Finset (Fin N)) (he : e.card = 3) :
    (((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun M => e ⊆ M)).card
      = (N - 3).choose (m - 3) := by
  classical
  have h0 : (N - 3).choose (m - 3) = (Finset.powersetCard (m - 3) eᶜ).card := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, he]
  rw [h0]
  apply Finset.card_nbij' (fun M => M \ e) (fun T => T ∪ e)
  · intro M hM
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard, Finset.mem_coe] at hM ⊢
    obtain ⟨⟨-, hc⟩, heM⟩ := hM
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_sdiff] at hx
      simp [hx.2]
    · rw [Finset.card_sdiff_of_subset heM, hc, he]
  · intro T hT
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard, Finset.mem_coe] at hT ⊢
    obtain ⟨hTe, hc⟩ := hT
    have hd : Disjoint T e := by
      rw [Finset.disjoint_left]
      intro x hx
      have := hTe hx
      simpa using this
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hd, hc, he]
    omega
  · intro M hM
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hM
    exact Finset.sdiff_union_of_subset hM.2
  · intro T hT
    simp only [Finset.mem_powersetCard, Finset.mem_coe] at hT
    have hd : Disjoint T e := by
      rw [Finset.disjoint_left]
      intro x hx
      have := hT.1 hx
      simpa using this
    exact Finset.union_sdiff_cancel_right hd

private lemma kns_local (t m N B : ℕ)
    (hG : ∀ G : Finset (Finset (Fin m)), (∀ e ∈ G, e.card = 3) →
        (∀ S : Finset (Fin m), S.card = t → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ B)
    (F : Finset (Finset (Fin N))) (hF3 : ∀ e ∈ F, e.card = 3)
    (hFt : ∀ S : Finset (Fin N), S.card = t → ¬ S.powersetCard 3 ⊆ F)
    (M : Finset (Fin N)) (hM : M.card = m) :
    (F.filter (fun e => e ⊆ M)).card ≤ B := by
  classical
  set f : Fin m ↪ Fin N := (M.orderEmbOfFin hM).toEmbedding with hf
  have hfM : (Finset.univ : Finset (Fin m)).map f = M := Finset.map_orderEmbOfFin_univ M hM
  set G : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard 3).filter (fun e => e.map f ∈ F) with hGdef
  have h1 : G.card ≤ B := by
    apply hG
    · intro e he
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    · intro S hS hsub
      apply hFt (S.map f) (by rw [Finset.card_map, hS])
      intro e he
      rw [Finset.powersetCard_map, Finset.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact (Finset.mem_filter.mp (hsub he')).2
  refine le_trans ?_ h1
  rw [← Finset.card_map (Finset.mapEmbedding f).toEmbedding]
  apply Finset.card_le_card
  intro e he
  obtain ⟨heF, heM⟩ := Finset.mem_filter.mp he
  have : e ∈ Finset.powersetCard 3 ((Finset.univ : Finset (Fin m)).map f) := by
    rw [hfM]; exact Finset.mem_powersetCard.mpr ⟨heM, hF3 e heF⟩
  rw [Finset.powersetCard_map, Finset.mem_map] at this
  obtain ⟨e', he', rfl⟩ := this
  refine Finset.mem_map.mpr ⟨e', Finset.mem_filter.mpr ⟨he', ?_⟩, rfl⟩
  exact heF

private theorem Conjectures.TuranHypergraphs.KnsAveragingMonotonicity : (by
  classical
  exact
    (∀ (t m N B : ℕ), 3 ≤ m → m ≤ N →
      (∀ G : Finset (Finset (Fin m)), (∀ e ∈ G, e.card = 3) →
        (∀ S : Finset (Fin m), S.card = t → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ B) →
      ∀ F : Finset (Finset (Fin N)), (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = t → ¬ S.powersetCard 3 ⊆ F) →
        m.choose 3 * F.card ≤ N.choose 3 * B) ∧
    (∀ (N B : ℕ),
      ((∀ F : Finset (Finset (Fin N)), (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ B) ↔
       (∀ C : Finset (Finset (Fin N)), C ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 →
        (∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard 4, ∃ e ∈ C, e ⊆ S) →
        N.choose 3 ≤ C.card + B)))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro t m N B hm hmN hG F hF3 hFt
    set P := (Finset.univ : Finset (Fin N)).powersetCard m with hP
    have hsum : ∑ M ∈ P, (F.filter (fun e => e ⊆ M)).card ≤ N.choose m * B := by
      have : ∑ M ∈ P, (F.filter (fun e => e ⊆ M)).card ≤ ∑ _M ∈ P, B := by
        apply Finset.sum_le_sum
        intro M hM
        exact kns_local t m N B hG F hF3 hFt M (Finset.mem_powersetCard.mp hM).2
      simpa [hP, Finset.card_powersetCard] using this
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := F) (t := P) (fun e M => e ⊆ M)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
    have hc : ∑ e ∈ F, (P.filter (fun M => e ⊆ M)).card = F.card * (N - 3).choose (m - 3) := by
      rw [Finset.sum_congr rfl (fun e he => kns_count N m hm e (hF3 e he))]
      simp
    rw [hc] at hdc
    rw [← hdc] at hsum
    have hid : N.choose m * m.choose 3 = N.choose 3 * (N - 3).choose (m - 3) :=
      Nat.choose_mul hm
    have hpos : 0 < (N - 3).choose (m - 3) := Nat.choose_pos (by omega)
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc m.choose 3 * F.card * (N - 3).choose (m - 3)
        = m.choose 3 * (F.card * (N - 3).choose (m - 3)) := by ring
      _ ≤ m.choose 3 * (N.choose m * B) := Nat.mul_le_mul_left _ hsum
      _ = N.choose m * m.choose 3 * B := by ring
      _ = N.choose 3 * B * (N - 3).choose (m - 3) := by rw [hid]; ring
  · intro N B
    have hU : ((Finset.univ : Finset (Fin N)).powersetCard 3).card = N.choose 3 := by
      simp [Finset.card_powersetCard]
    constructor
    · intro h C hC hcov
      have h1 : ((Finset.univ : Finset (Fin N)).powersetCard 3 \ C).card ≤ B := by
        apply h
        · intro e he
          exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
        · intro S hS hsub
          obtain ⟨e, heC, heS⟩ := hcov S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)
          have he3 := (Finset.mem_powersetCard.mp (hC heC)).2
          have := hsub (Finset.mem_powersetCard.mpr ⟨heS, he3⟩)
          exact (Finset.mem_sdiff.mp this).2 heC
      have h2 := Finset.card_sdiff_add_card_eq_card hC
      omega
    · intro h F hF3 hFt
      have hFU : F ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 := by
        intro e he
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF3 e he⟩
      have h1 := h ((Finset.univ : Finset (Fin N)).powersetCard 3 \ F) Finset.sdiff_subset (by
        intro S hS
        have hS4 := (Finset.mem_powersetCard.mp hS).2
        have := hFt S hS4
        rw [Finset.not_subset] at this
        obtain ⟨e, heS, heF⟩ := this
        have he := Finset.mem_powersetCard.mp heS
        exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he.2⟩, heF⟩, he.1⟩)
      have h2 := Finset.card_sdiff_add_card_eq_card hFU
      omega




theorem Conjectures.TuranHypergraphs.TetrahedronTwentyoneDensityEliminator : (by
  classical
  let OrderTwentyOne : Prop :=
    ∀ F : Finset (Finset (Fin 21)),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 21), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      F.card ≤ 784
  exact OrderTwentyOne →
    (∀ F : Finset (Finset (Fin (3 * 7))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin (3 * 7)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      2 * F.card ≤ 7 ^ 2 * (5 * 7 - 3)) ∧
    (∀ (N : ℕ), 21 ≤ N → ∀ F : Finset (Finset (Fin N)),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      95 * F.card ≤ 56 * N.choose 3)) := by
  classical
  intro P h
  have h := (show P from h : _)
  simp only [P] at h
  refine ⟨fun F hF hS => ?_, ?_⟩
  · have := h F hF hS
    omega
  intro N hN F hF hS
  have hk := Conjectures.TuranHypergraphs.KnsAveragingMonotonicity
  have h1 := hk.1 4 21 N 784 (by norm_num) hN h F hF hS
  have hc : Nat.choose 21 3 = 1330 := by decide
  rw [hc] at h1
  omega
