import Conjectures.WrittenOnTheWall.TriangleCountDiversity.EarBounds

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

 

omit [Fintype α] [DecidableRel G.Adj] in
 
theorem path_alt_color {F : Finset α} {s t : α} (R : G.Walk s t) (hRp : R.IsPath)
    (hRsub : ∀ z ∈ R.support, z ∈ F) (b0 : Bool) :
    let P₁ := ((range (R.length + 1)).filter (fun i => decide (i % 2 = 0) = b0)).image R.getVert
    let Q₁ := ((range (R.length + 1)).filter (fun i => decide (i % 2 = 0) = !b0)).image R.getVert
    P₁ ⊆ F ∧ Q₁ ⊆ F ∧ Disjoint P₁ Q₁ ∧
    (∀ i ≤ R.length, (decide (i % 2 = 0) = b0 → R.getVert i ∈ P₁) ∧
      (decide (i % 2 = 0) = !b0 → R.getVert i ∈ Q₁)) ∧
    (∀ i, 0 < i → i < R.length →
      (decide (i % 2 = 0) = b0 → ∃ a ∈ Q₁, ∃ b ∈ Q₁, a ≠ b ∧ G.Adj (R.getVert i) a ∧ G.Adj (R.getVert i) b) ∧
      (decide (i % 2 = 0) = !b0 → ∃ a ∈ P₁, ∃ b ∈ P₁, a ≠ b ∧ G.Adj (R.getVert i) a ∧ G.Adj (R.getVert i) b)) := by
  dsimp only
  have hinj {i j : ℕ} (hi : i ≤ R.length) (hj : j ≤ R.length) (heq : R.getVert i = R.getVert j) : i = j :=
    hRp.getVert_injOn hi hj heq
  refine ⟨fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hRsub _ (R.getVert_mem_support i),
    fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hRsub _ (R.getVert_mem_support i), ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
    obtain ⟨j, hj, heq⟩ := mem_image.mp h2
    have h1' := mem_filter.mp hi; have h2' := mem_filter.mp hj
    have hij := hinj (by have := mem_range.mp h2'.1; omega) (by have := mem_range.mp h1'.1; omega) heq
    rw [hij] at h2'
    have := h1'.2.symm.trans h2'.2; cases b0 <;> simp at this
  · intro i hi
    exact ⟨fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩),
      fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)⟩
  · intro i hi0 hiL
    have hprev := (R.adj_getVert_succ (i := i - 1) (by omega)).symm
    rw [show i - 1 + 1 = i by omega] at hprev
    have hnext := R.adj_getVert_succ (i := i) hiL
    have hne : R.getVert (i - 1) ≠ R.getVert (i + 1) := fun e => by
      have := hinj (by omega) (by omega) e; omega
    have hflip1 : decide ((i - 1) % 2 = 0) = !decide (i % 2 = 0) := by
      by_cases h : i % 2 = 0
      · simp [h, show (i - 1) % 2 ≠ 0 by omega]
      · simp [h, show (i - 1) % 2 = 0 by omega]
    have hflip2 : decide ((i + 1) % 2 = 0) = !decide (i % 2 = 0) := by
      by_cases h : i % 2 = 0
      · simp [h, show (i + 1) % 2 ≠ 0 by omega]
      · simp [h, show (i + 1) % 2 = 0 by omega]
    exact ⟨fun hb => ⟨R.getVert (i - 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hflip1, hb]⟩),
        R.getVert (i + 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hflip2, hb]⟩),
        hne, hprev, hnext⟩,
      fun hb => ⟨R.getVert (i - 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hflip1, hb, Bool.not_not]⟩),
        R.getVert (i + 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hflip2, hb, Bool.not_not]⟩),
        hne, hprev, hnext⟩⟩

omit [Fintype α] [DecidableRel G.Adj] in
 
theorem even_cycle_bipartition {F : Finset α} {s : α} (C : G.Walk s s)
    (hC : C.IsCycle) (hCsub : ∀ z ∈ C.support, z ∈ F) (hCeven : Even C.length) :
    let C₀ := ((range C.length).filter (fun i => i % 2 = 0)).image C.getVert
    let C₁ := ((range C.length).filter (fun i => i % 2 = 1)).image C.getVert
    C₀ ⊆ F ∧ C₁ ⊆ F ∧ Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = C.support.toFinset ∧
    2 ≤ C₀.card ∧ 2 ≤ C₁.card ∧
    (∀ z ∈ C₀, ∃ a ∈ C₁, ∃ b ∈ C₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) ∧
    (∀ z ∈ C₁, ∃ a ∈ C₀, ∃ b ∈ C₀, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) := by
  dsimp only
  have hlen4 : 4 ≤ C.length := by have := hC.three_le_length; rw [Nat.even_iff] at hCeven; omega
  have hinj {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (heq : C.getVert i = C.getVert j) : i = j :=
    hC.getVert_injOn' (show i ≤ C.length - 1 by omega) (show j ≤ C.length - 1 by omega) heq
  have hcross (b : ℕ) (hb : b ≤ 1) :
      ∀ z ∈ ((range C.length).filter (fun i => i % 2 = b)).image C.getVert,
        ∃ a ∈ ((range C.length).filter (fun i => i % 2 = 1 - b)).image C.getVert,
        ∃ u ∈ ((range C.length).filter (fun i => i % 2 = 1 - b)).image C.getVert,
          a ≠ u ∧ G.Adj z a ∧ G.Adj z u := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨hir, hip⟩ := mem_filter.mp hi
    have hiL := mem_range.mp hir
    let j := if i = 0 then C.length - 1 else i - 1
    let k := if i + 1 = C.length then 0 else i + 1
    have hj : j < C.length := by dsimp [j]; split <;> omega
    have hk : k < C.length := by dsimp [k]; split <;> omega
    have hjp : j % 2 = 1 - b := by dsimp [j]; split <;> (rw [Nat.even_iff] at hCeven; omega)
    have hkp : k % 2 = 1 - b := by dsimp [k]; split <;> (rw [Nat.even_iff] at hCeven; omega)
    have hjk : j ≠ k := by dsimp [j, k]; split <;> split <;> omega
    have haj : G.Adj (C.getVert i) (C.getVert j) := by
      dsimp [j]; split
      · rename_i hi0; subst i
        have h := (C.adj_getVert_succ (i := C.length - 1) (by omega)).symm
        rw [show C.length - 1 + 1 = C.length by omega, Walk.getVert_length] at h
        rw [C.getVert_zero]; exact h
      · have h := (C.adj_getVert_succ (i := i - 1) (by omega)).symm
        rwa [show i - 1 + 1 = i by omega] at h
    have hak : G.Adj (C.getVert i) (C.getVert k) := by
      dsimp [k]; split
      · rename_i hi1
        have h := C.adj_getVert_succ (i := i) hiL
        rw [hi1, Walk.getVert_length] at h
        rw [C.getVert_zero]; exact h
      · exact C.adj_getVert_succ (i := i) hiL
    exact ⟨C.getVert j, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hj, hjp⟩),
      C.getVert k, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hk, hkp⟩),
      fun e => hjk (hinj hj hk e), haj, hak⟩
  refine ⟨fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hCsub _ (C.getVert_mem_support i),
    fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hCsub _ (C.getVert_mem_support i),
    ?_, ?_, ?_, ?_, hcross 0 (by decide), hcross 1 (by decide)⟩
  · rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h1; obtain ⟨j, hj, heq⟩ := mem_image.mp h2
    have := hinj (mem_range.mp (mem_filter.mp hj).1) (mem_range.mp (mem_filter.mp hi).1) heq
    have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega
  · ext z
    simp only [mem_union, mem_image, mem_filter, mem_range, List.mem_toFinset]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact C.getVert_mem_support i
    · intro hz
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      by_cases hiL : i = C.length
      · subst i; rw [Walk.getVert_length]
        exact Or.inl ⟨0, ⟨by omega, rfl⟩, C.getVert_zero⟩
      · by_cases hp : i % 2 = 0
        · exact Or.inl ⟨i, ⟨by omega, hp⟩, rfl⟩
        · exact Or.inr ⟨i, ⟨by omega, by omega⟩, rfl⟩
  · exact one_lt_card.mpr ⟨C.getVert 0, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      C.getVert 2, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      fun e => by have := hinj (i := 0) (j := 2) (by omega) (by omega) e; omega⟩
  · exact one_lt_card.mpr ⟨C.getVert 1, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      C.getVert 3, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      fun e => by have := hinj (i := 1) (j := 3) (by omega) (by omega) e; omega⟩

 

theorem ear_u1_qpos_cap {e x y v : α}
    (he : e ∉ core G) (hx : x ∈ core G) (hy : y ∈ core G) (hv : v ∈ core G)
    (hvy : v ≠ y) (hex : G.Adj e x) (hey : G.Adj e y) (hxy : G.Adj x y)
    (heN : G.neighborFinset e = {x, y})
    (hvx_adj : G.Adj v x) (hvy_nadj : ¬ G.Adj v y)
    (hq_pos : 0 < (coreNeighbors G x ∩ coreNeighbors G y).card)
    (hd3 : 3 ≤ (coreNeighbors G v).card)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    (coreTri G v).card ≤ 2 * (coreNeighbors G v).card - 3 := by
  classical
  let N := coreNeighbors G v
  have hvx : v ≠ x := hvx_adj.ne
  have hxN : x ∈ N := mem_filter.mpr ⟨hx, hvx_adj⟩
  have hyN : y ∉ N := fun h => hvy_nadj (mem_filter.mp h).2
  obtain ⟨w, hw_mem⟩ := card_pos.mp hq_pos
  have hw_xy := mem_inter.mp hw_mem
  have hwc : w ∈ core G := (mem_filter.mp hw_xy.1).1
  have hxw : G.Adj x w := (mem_filter.mp hw_xy.1).2
  have hyw : G.Adj y w := (mem_filter.mp hw_xy.2).2
  have hwv : w ≠ v := fun h => hvy_nadj (h ▸ hyw.symm)
  have hwx : w ≠ x := hxw.ne.symm
  have hwy : w ≠ y := hyw.ne.symm
  by_cases hwN : w ∈ N
  · 
    let F := N \ {x, w}
    have hF_card : F.card = N.card - 2 := by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff, hxN, hwN]), card_pair hwx.symm]
    have hF_sub : F ⊆ (core G).erase v := fun z hz => by
      have hzN := (mem_sdiff.mp hz).1
      exact mem_erase.mpr ⟨((mem_filter.mp hzN).2).ne.symm, (mem_filter.mp hzN).1⟩
    have hyF : y ∉ F := fun h => hyN (mem_sdiff.mp h).1
    have hkill (P₁ Q₁ : Finset α) (hP₁ : P₁ ⊆ F) (hQ₁ : Q₁ ⊆ F) (hPQ₁ : Disjoint P₁ Q₁)
        (hP1_pos : 1 ≤ P₁.card) (hQ1_pos : 1 ≤ Q₁.card)
        (hsupP₁ : ∀ z ∈ P₁, (∃ a ∈ Q₁, ∃ b ∈ Q₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) ∨
          (∃ a ∈ Q₁, G.Adj z a ∧ G.Adj z w))
        (hsupQ₁ : ∀ z ∈ Q₁, (∃ a ∈ P₁, ∃ b ∈ P₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) ∨
          (∃ a ∈ P₁, G.Adj z a ∧ G.Adj z x)) : False := by
      let P₀ := P₁ ∪ {x, y}
      let Q₀ := insert w Q₁
      have hP₀sub : P₀ ⊆ (core G).erase v := union_subset (hP₁.trans hF_sub)
        (by simp [insert_subset_iff, hx, hy, hvx.symm, hvy.symm])
      have hQ₀sub : Q₀ ⊆ (core G).erase v := insert_subset (mem_erase.mpr ⟨hwv, hwc⟩) (hQ₁.trans hF_sub)
      have hPQ₀ : Disjoint P₀ Q₀ := by
        rw [Finset.disjoint_left]; intro z hzP hzQ
        rcases mem_insert.mp hzQ with rfl | hzQ₁
        · rcases mem_union.mp hzP with h1 | h2
          · exact (mem_sdiff.mp (hP₁ h1)).2 (by simp)
          · simp only [mem_insert, mem_singleton] at h2; exact h2.elim hwx hwy
        · rcases mem_union.mp hzP with h1 | h2
          · exact Finset.disjoint_left.mp hPQ₁ h1 hzQ₁
          · simp only [mem_insert, mem_singleton] at h2
            rcases h2 with rfl | rfl
            · exact (mem_sdiff.mp (hQ₁ hzQ₁)).2 (by simp)
            · exact hyF (hQ₁ hzQ₁)
      have hvP₀ : 2 ≤ (P₀.filter (G.Adj v)).card := by
        have hsub : insert x P₁ ⊆ P₀.filter (G.Adj v) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hzP₁
          · exact mem_filter.mpr ⟨mem_union_right _ (by simp), hvx_adj⟩
          · exact mem_filter.mpr ⟨mem_union_left _ hzP₁, (mem_filter.mp (mem_sdiff.mp (hP₁ hzP₁)).1).2⟩
        have hx_nP : x ∉ P₁ := fun hm => (mem_sdiff.mp (hP₁ hm)).2 (by simp)
        have h2 : 2 ≤ (insert x P₁).card := by rw [card_insert_of_notMem hx_nP]; omega
        exact h2.trans (card_le_card hsub)
      have hvQ₀ : 2 ≤ (Q₀.filter (G.Adj v)).card := by
        have hsub : insert w Q₁ ⊆ Q₀.filter (G.Adj v) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hzQ₁
          · exact mem_filter.mpr ⟨mem_insert_self .., (mem_filter.mp hwN).2⟩
          · exact mem_filter.mpr ⟨mem_insert_of_mem hzQ₁, (mem_filter.mp (mem_sdiff.mp (hQ₁ hzQ₁)).1).2⟩
        have hw_nQ : w ∉ Q₁ := fun hm => (mem_sdiff.mp (hQ₁ hm)).2 (by simp)
        have h2 : 2 ≤ (insert w Q₁).card := by rw [card_insert_of_notMem hw_nQ]; omega
        exact h2.trans (card_le_card hsub)
      apply hno
      exact ear_doubling_PQ G he hv hvx hvy hex hey hxy.ne heN hnopiv
        hP₀sub hQ₀sub hPQ₀ (mem_union_right _ (by simp)) (mem_union_right _ (by simp)) hvP₀ hvQ₀
        (fun z hz => by
          rcases mem_union.mp hz with hzP₁ | hzxy
          · rcases hsupP₁ z hzP₁ with ⟨a, ha, b, hb, hab, hza, hzb⟩ | ⟨a, ha, hza, hzw⟩
            · exact ⟨a, b, hza, hzb, hab, Or.inl (mem_insert_of_mem ha), Or.inl (mem_insert_of_mem hb)⟩
            · exact ⟨a, w, hza, hzw, fun h => (mem_sdiff.mp (hQ₁ ha)).2 (by simp [h]),
                Or.inl (mem_insert_of_mem ha), Or.inl (mem_insert_self ..)⟩
          · simp only [mem_insert, mem_singleton] at hzxy
            rcases hzxy with rfl | rfl
            · exact ⟨e, w, hex.symm, hxw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩
            · exact ⟨e, w, hey.symm, hyw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩)
        (fun z hz => by
          rcases mem_insert.mp hz with rfl | hzQ₁
          · exact ⟨x, y, hxw.symm, hyw.symm, hxy.ne,
              Or.inl (mem_union_right _ (by simp)), Or.inl (mem_union_right _ (by simp))⟩
          · rcases hsupQ₁ z hzQ₁ with ⟨a, ha, b, hb, hab, hza, hzb⟩ | ⟨a, ha, hza, hzx⟩
            · exact ⟨a, b, hza, hzb, hab, Or.inl (mem_union_left _ ha), Or.inl (mem_union_left _ hb)⟩
            · exact ⟨a, x, hza, hzx, fun h => (mem_sdiff.mp (hP₁ ha)).2 (by simp [h]),
                Or.inl (mem_union_left _ ha), Or.inl (mem_union_right _ (by simp))⟩)
    have hnoC : NoEvenOn G F := by
      intro s C hC hCsub hCeven
      obtain ⟨hP, hQ, hPQ, _, hP2, hQ2, hsP, hsQ⟩ := even_cycle_bipartition G C hC hCsub hCeven
      exact hkill _ _ hP hQ hPQ (by omega) (by omega)
        (fun z hz => Or.inl (hsP z hz)) (fun z hz => Or.inl (hsQ z hz))
    have hnoPP : ∀ {s t : α} (R : G.Walk s t), R.IsPath → Even R.length → 2 ≤ R.length →
        (∀ z ∈ R.support, z ∈ F) → G.Adj x s → G.Adj x t → False := by
      intro s t R hRp hReven hR2 hRsub hsP htP
      obtain ⟨hPsub, hQsub, hPQ, hmem, hint⟩ := path_alt_color G R hRp hRsub false
      refine hkill _ _ hPsub hQsub hPQ
        (card_pos.mpr ⟨R.getVert 1, (hmem 1 (by omega)).1 (by decide)⟩)
        (card_pos.mpr ⟨R.getVert 0, (hmem 0 (by omega)).2 (by decide)⟩) ?_ ?_
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        have h0 : 0 < i := by
          by_contra! h
          have hi0 : i = 0 := by omega
          rw [hi0] at hip; simp at hip
        have hL : i < R.length := by
          by_contra! h
          have hiL' : i = R.length := by omega
          rw [hiL'] at hip; rw [Nat.even_iff] at hReven; simp [hReven] at hip
        exact Or.inl ((hint i h0 hL).1 hip)
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        by_cases h0 : i = 0
        · subst i
          exact Or.inr ⟨R.getVert 1, (hmem 1 (by omega)).1 (by decide),
            R.adj_getVert_succ (i := 0) (by omega), by rw [R.getVert_zero]; exact hsP.symm⟩
        · by_cases hL : i = R.length
          · subst i
            have hprev := (R.adj_getVert_succ (i := R.length - 1) (by omega)).symm
            rw [show R.length - 1 + 1 = R.length by omega] at hprev
            exact Or.inr ⟨R.getVert (R.length - 1),
              (hmem (R.length - 1) (by omega)).1 (by rw [Nat.even_iff] at hReven; simp [show (R.length - 1) % 2 ≠ 0 by omega]),
              hprev, by rw [R.getVert_length]; exact htP.symm⟩
          · exact Or.inl ((hint i (by omega) (by omega)).2 hip)
    have hnoQQ : ∀ {s t : α} (R : G.Walk s t), R.IsPath → Even R.length → 2 ≤ R.length →
        (∀ z ∈ R.support, z ∈ F) → G.Adj w s → G.Adj w t → False := by
      intro s t R hRp hReven hR2 hRsub hsQ htQ
      obtain ⟨hPsub, hQsub, hPQ, hmem, hint⟩ := path_alt_color G R hRp hRsub true
      refine hkill _ _ hPsub hQsub hPQ
        (card_pos.mpr ⟨R.getVert 0, (hmem 0 (by omega)).1 (by decide)⟩)
        (card_pos.mpr ⟨R.getVert 1, (hmem 1 (by omega)).2 (by decide)⟩) ?_ ?_
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        by_cases h0 : i = 0
        · subst i
          exact Or.inr ⟨R.getVert 1, (hmem 1 (by omega)).2 (by decide),
            R.adj_getVert_succ (i := 0) (by omega), by rw [R.getVert_zero]; exact hsQ.symm⟩
        · by_cases hL : i = R.length
          · subst i
            have hprev := (R.adj_getVert_succ (i := R.length - 1) (by omega)).symm
            rw [show R.length - 1 + 1 = R.length by omega] at hprev
            exact Or.inr ⟨R.getVert (R.length - 1),
              (hmem (R.length - 1) (by omega)).2 (by rw [Nat.even_iff] at hReven; simp [show (R.length - 1) % 2 ≠ 0 by omega]),
              hprev, by rw [R.getVert_length]; exact htQ.symm⟩
          · exact Or.inl ((hint i (by omega) (by omega)).1 hip)
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        have h0 : 0 < i := by
          by_contra! h
          have hi0 : i = 0 := by omega
          rw [hi0] at hip; simp at hip
        have hL : i < R.length := by
          by_contra! h
          have hiL' : i = R.length := by omega
          rw [hiL'] at hip; rw [Nat.even_iff] at hReven; simp [hReven] at hip
        exact Or.inl ((hint i h0 hL).2 hip)
    have hnoPQ : ∀ {s t : α} (R : G.Walk s t), R.IsPath → Odd R.length →
        (∀ z ∈ R.support, z ∈ F) → G.Adj x s → G.Adj w t → False := by
      intro s t R hRp hRodd hRsub hsP htQ
      obtain ⟨k, hRk⟩ := hRodd
      obtain ⟨hPsub, hQsub, hPQ, hmem, hint⟩ := path_alt_color G R hRp hRsub false
      refine hkill _ _ hPsub hQsub hPQ
        (card_pos.mpr ⟨R.getVert R.length, (hmem R.length le_rfl).1 (by simp [show R.length % 2 ≠ 0 by omega])⟩)
        (card_pos.mpr ⟨R.getVert 0, (hmem 0 (by omega)).2 (by decide)⟩) ?_ ?_
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        have h0 : 0 < i := by
          by_contra! h
          have hi0 : i = 0 := by omega
          rw [hi0] at hip; simp at hip
        by_cases hL : i = R.length
        · subst i
          have hprev := (R.adj_getVert_succ (i := R.length - 1) (by omega)).symm
          rw [show R.length - 1 + 1 = R.length by omega] at hprev
          exact Or.inr ⟨R.getVert (R.length - 1),
            (hmem (R.length - 1) (by omega)).2 (by simp [show (R.length - 1) % 2 = 0 by omega]),
            hprev, by rw [R.getVert_length]; exact htQ.symm⟩
        · exact Or.inl ((hint i h0 (by omega)).1 hip)
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        have hL : i < R.length := by
          by_contra! h; have hiL' : i = R.length := by omega
          rw [hiL'] at hip; simp [show R.length % 2 ≠ 0 by omega] at hip
        by_cases h0 : i = 0
        · subst i
          exact Or.inr ⟨R.getVert 1, (hmem 1 (by omega)).1 (by decide),
            R.adj_getVert_succ (i := 0) (by omega), by rw [R.getVert_zero]; exact hsP.symm⟩
        · exact Or.inl ((hint i (by omega) hL).2 hip)
    have hcomp := component_bound_two_terminals G F (G.Adj x) (G.Adj w) hnoC hnoPP hnoQQ hnoPQ
    have hN_eq : N = insert x (insert w F) := by
      ext z; simp only [F, mem_insert, mem_sdiff, mem_singleton]
      by_cases hzx : z = x; · subst z; simp [hxN]
      by_cases hzw : z = w; · subst z; simp [hwN]
      simp [hzx, hzw]
    have hwF : w ∉ F := fun h => (mem_sdiff.mp h).2 (by simp)
    have hxF : x ∉ F := fun h => (mem_sdiff.mp h).2 (by simp)
    have hxwF : x ∉ insert w F := by simp [hwx.symm, hxF]
    have harcs_N : arcs N G.Adj = arcs F G.Adj + 2 * (F.filter (G.Adj x)).card +
        2 * (F.filter (G.Adj w)).card + 2 := by
      unfold arcs; rw [hN_eq, sum_insert hxwF, sum_insert hwF]; simp_rw [sum_insert hxwF, sum_insert hwF]
      simp only [G.loopless.irrefl, ↓reduceIte, hxw, hxw.symm, zero_add]
      have s1 : (∑ b ∈ F, if G.Adj x b then 1 else 0) = (F.filter (G.Adj x)).card := by rw [card_filter]
      have s2 : (∑ b ∈ F, if G.Adj w b then 1 else 0) = (F.filter (G.Adj w)).card := by rw [card_filter]
      have sF : (∑ a ∈ F, ((if G.Adj a x then 1 else 0) + ((if G.Adj a w then 1 else 0) +
          ∑ b ∈ F, if G.Adj a b then 1 else 0))) =
          (F.filter (G.Adj x)).card + (F.filter (G.Adj w)).card + ∑ a ∈ F, ∑ b ∈ F, if G.Adj a b then 1 else 0 := by
        rw [sum_add_distrib, sum_add_distrib, card_filter, card_filter]
        have t1 : (∑ a ∈ F, if G.Adj a x then 1 else 0) = ∑ a ∈ F, if G.Adj x a then 1 else 0 :=
          sum_congr rfl fun a _ => by simp [G.adj_comm]
        have t2 : (∑ a ∈ F, if G.Adj a w then 1 else 0) = ∑ a ∈ F, if G.Adj w a then 1 else 0 :=
          sum_congr rfl fun a _ => by simp [G.adj_comm]
        rw [t1, t2]; omega
      rw [s1, s2, sF]; omega
    have htri := coreTri_arcs G v
    change 2 * (coreTri G v).card ≤ arcs N G.Adj at htri
    have hNcard : N.card = (coreNeighbors G v).card := rfl
    omega
  · 
    have hnoEven : NoEvenOn G N := by
      intro s C hC hCsub hCeven
      set C₀ := ((range C.length).filter (fun i => i % 2 = 0)).image C.getVert
      set C₁ := ((range C.length).filter (fun i => i % 2 = 1)).image C.getVert
      obtain ⟨hC0, hC1, hdisC, hCun, h0_2, h1_2, hs0, hs1⟩ :=
        even_cycle_bipartition G C hC hCsub hCeven
      
      have horient : ∃ P₁ Q₁, P₁ ⊆ N ∧ Q₁ ⊆ N ∧ Disjoint P₁ Q₁ ∧
          x ∉ Q₁ ∧ 2 ≤ P₁.card ∧ 2 ≤ Q₁.card ∧
          (∀ z ∈ P₁, ∃ a ∈ Q₁, ∃ b ∈ Q₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) ∧
          (∀ z ∈ Q₁, ∃ a ∈ P₁, ∃ b ∈ P₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) := by
        by_cases hxQ : x ∈ C₁
        · exact ⟨C₁, C₀, hC1, hC0, hdisC.symm, Finset.disjoint_right.mp hdisC hxQ, h1_2, h0_2, hs1, hs0⟩
        · exact ⟨C₀, C₁, hC0, hC1, hdisC, hxQ, h0_2, h1_2, hs0, hs1⟩
      obtain ⟨P₁, Q₁, hP₁, hQ₁, hPQ₁, hxQ₁, hP2, hQ2, hsP₁, hsQ₁⟩ := horient
      let P₀ := P₁ ∪ {x, y}
      let Q₀ := insert w Q₁
      have hN_sub : N ⊆ (core G).erase v := fun z hz =>
        mem_erase.mpr ⟨((mem_filter.mp hz).2).ne.symm, (mem_filter.mp hz).1⟩
      have hP₀sub : P₀ ⊆ (core G).erase v := union_subset (hP₁.trans hN_sub)
        (by simp [insert_subset_iff, hx, hy, hvx.symm, hvy.symm])
      have hQ₀sub : Q₀ ⊆ (core G).erase v := insert_subset (mem_erase.mpr ⟨hwv, hwc⟩) (hQ₁.trans hN_sub)
      have hPQ₀ : Disjoint P₀ Q₀ := by
        rw [Finset.disjoint_left]; intro z hzP hzQ
        rcases mem_insert.mp hzQ with rfl | hzQ₁
        · rcases mem_union.mp hzP with h1 | h2
          · exact hwN (hP₁ h1)
          · simp only [mem_insert, mem_singleton] at h2; exact h2.elim hwx hwy
        · rcases mem_union.mp hzP with h1 | h2
          · exact Finset.disjoint_left.mp hPQ₁ h1 hzQ₁
          · simp only [mem_insert, mem_singleton] at h2
            exact h2.elim (fun e => hxQ₁ (e ▸ hzQ₁)) (fun e => hyN (hQ₁ (e ▸ hzQ₁)))
      have hvP₀ : 2 ≤ (P₀.filter (G.Adj v)).card :=
        hP2.trans (card_le_card fun z hz => mem_filter.mpr ⟨mem_union_left _ hz, (mem_filter.mp (hP₁ hz)).2⟩)
      have hvQ₀ : 2 ≤ (Q₀.filter (G.Adj v)).card :=
        hQ2.trans (card_le_card fun z hz => mem_filter.mpr ⟨mem_insert_of_mem hz, (mem_filter.mp (hQ₁ hz)).2⟩)
      apply hno
      exact ear_doubling_PQ G he hv hvx hvy hex hey hxy.ne heN hnopiv
        hP₀sub hQ₀sub hPQ₀ (mem_union_right _ (by simp)) (mem_union_right _ (by simp)) hvP₀ hvQ₀
        (fun z hz => by
          rcases mem_union.mp hz with hzP₁ | hzxy
          · obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := hsP₁ z hzP₁
            exact ⟨a, b, hza, hzb, hab, Or.inl (mem_insert_of_mem ha), Or.inl (mem_insert_of_mem hb)⟩
          · simp only [mem_insert, mem_singleton] at hzxy
            rcases hzxy with rfl | rfl
            · exact ⟨e, w, hex.symm, hxw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩
            · exact ⟨e, w, hey.symm, hyw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩)
        (fun z hz => by
          rcases mem_insert.mp hz with rfl | hzQ₁
          · exact ⟨x, y, hxw.symm, hyw.symm, hxy.ne,
              Or.inl (mem_union_right _ (by simp)), Or.inl (mem_union_right _ (by simp))⟩
          · obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := hsQ₁ z hzQ₁
            exact ⟨a, b, hza, hzb, hab, Or.inl (mem_union_left _ ha), Or.inl (mem_union_left _ hb)⟩)
    have hL := noEven_triangle_cap G v hnoEven
    omega

 

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
 
def cycleArc {s : α} (C : G.Walk s s) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ C.length) :
    G.Walk (C.getVert i) (C.getVert j) :=
  if h : i = j then h ▸ .nil
  else
    have hlt : i < C.length := by omega
    .cons (C.adj_getVert_succ hlt) (cycleArc C (i + 1) j (by omega) hj)
termination_by j - i

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem split_EarPinCap_cycleArc_length {s : α} (C : G.Walk s s) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ C.length) :
    (cycleArc G C i j hij hj).length = j - i := by
  unfold cycleArc
  split_ifs with h
  · subst h; simp
  · rw [Walk.length_cons, split_EarPinCap_cycleArc_length C (i + 1) j (by omega) hj]; omega
termination_by j - i

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem split_EarPinCap_cycleArc_support_mem {s : α} (C : G.Walk s s) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ C.length) (z : α) :
    z ∈ (cycleArc G C i j hij hj).support ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ C.getVert k = z := by
  unfold cycleArc
  split_ifs with h
  · subst h
    simp only [Walk.support_nil, List.mem_singleton]
    exact ⟨fun hz => ⟨i, le_rfl, le_rfl, hz.symm⟩, fun ⟨k, h1, h2, hk⟩ => by
      have hki : k = i := by omega
      subst hki
      exact hk.symm⟩
  · rw [Walk.support_cons, List.mem_cons, split_EarPinCap_cycleArc_support_mem C (i + 1) j (by omega) hj z]
    constructor
    · rintro (rfl | ⟨k, h1, h2, hk⟩)
      · exact ⟨i, le_rfl, hij, rfl⟩
      · exact ⟨k, by omega, h2, hk⟩
    · rintro ⟨k, h1, h2, rfl⟩
      by_cases hki : k = i
      · subst hki; exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, h2, rfl⟩
termination_by j - i

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem split_EarPinCap_cycleArc_isPath {s : α} (C : G.Walk s s) (hC : C.IsCycle) (i j : ℕ) (hij : i ≤ j) (hj : j < C.length) :
    (cycleArc G C i j hij (by omega)).IsPath := by
  unfold cycleArc
  split_ifs with h
  · subst h; exact .nil
  · rw [Walk.cons_isPath_iff]
    refine ⟨split_EarPinCap_cycleArc_isPath C hC (i + 1) j (by omega) hj, fun hm => ?_⟩
    obtain ⟨k, h1, h2, hk⟩ := (split_EarPinCap_cycleArc_support_mem G C (i + 1) j (by omega) (by omega) _).mp hm
    have := hC.getVert_injOn' (show k ≤ C.length - 1 by omega) (show i ≤ C.length - 1 by omega) hk
    omega
termination_by j - i

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
 

theorem split_EarPinCap_cycle_of_path_edge {a b : α} (P : G.Walk a b) (hP : P.IsPath)
    (hlen : 2 ≤ P.length) (hba : G.Adj b a) :
    (Walk.cons hba P).IsCycle ∧ (Walk.cons hba P).length = P.length + 1 ∧
    ∀ z ∈ (Walk.cons hba P).support, z ∈ P.support := by
  let e1 : G.Walk b a := .cons hba .nil
  have he1 : e1.IsPath := (Walk.cons_isPath_iff hba .nil).mpr ⟨.nil, by simp [hba.ne]⟩
  have ha_not_tail : a ∉ P.support.tail := by
    have hnd := hP.support_nodup
    cases hP_eq : P with
    | nil => simp [hP_eq] at hlen
    | cons hxy W =>
      simp only [hP_eq, Walk.support_cons, List.nodup_cons, List.tail_cons] at hnd ⊢
      exact hnd.1
  have hdisj : e1.support.tail.Disjoint P.support.tail := by
    intro z hz1 hz2
    simp only [e1, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hz1
    exact ha_not_tail (hz1 ▸ hz2)
  have hcyc : (Walk.cons hba P).IsCycle := by
    change (e1.append P).IsCycle
    exact he1.isCycle_append hP hdisj (Or.inr (by omega))
  refine ⟨hcyc, rfl, fun z hz => ?_⟩
  simp only [Walk.support_cons, List.mem_cons] at hz
  exact hz.elim (fun e => e ▸ P.end_mem_support) id

lemma split_EarPinCap_rot_order_lt (L a b c : ℕ) (ha : a < L) (hb : b < L) (hc : c < L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hlt : (if a ≤ b then b - a else L + b - a) < (if a ≤ c then c - a else L + c - a)) :
    (if b ≤ c then c - b else L + c - b) < (if b ≤ a then a - b else L + a - b) := by
  split_ifs at hlt ⊢ <;> omega

omit [Fintype α] [DecidableRel G.Adj] in
 


theorem shortest_even_cycle_one_chord {N : Finset α} {s : α} (C : G.Walk s s)
    (hC : C.IsCycle) (hCsub : ∀ z ∈ C.support, z ∈ N) (hCeven : Even C.length)
    (hmin : ∀ {s' : α} (C' : G.Walk s' s'), C'.IsCycle → (∀ z ∈ C'.support, z ∈ N) →
      Even C'.length → C.length ≤ C'.length) :
    let C₀ := ((range C.length).filter (fun i => i % 2 = 0)).image C.getVert
    ∀ {a b c d : α}, a ∈ C₀ → b ∈ C₀ → c ∈ C₀ → d ∈ C₀ →
      G.Adj a b → G.Adj c d → ({a, b} : Finset α) = {c, d} := by
  dsimp only
  intro a b c d ha hb hc hd hab hcd
  by_contra hne_edges
  have hlen4 : 4 ≤ C.length := by have := hC.three_le_length; rw [Nat.even_iff] at hCeven; omega
  have hinj {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (heq : C.getVert i = C.getVert j) : i = j :=
    hC.getVert_injOn' (show i ≤ C.length - 1 by omega) (show j ≤ C.length - 1 by omega) heq
  
  
  have kill_shared : ∀ {s' : α} (C' : G.Walk s' s'),
      C'.IsCycle → C'.length = C.length → (∀ z ∈ C'.support, z ∈ N) →
      ∀ (i j : ℕ), 0 < i → i < j → j < C'.length → i % 2 = 0 → j % 2 = 0 →
      G.Adj (C'.getVert 0) (C'.getVert i) → G.Adj (C'.getVert 0) (C'.getVert j) → False := by
    intro s' C' hC' hlen' hsub' i j hi0 hij hjL hi_ev hj_ev h0i h0j
    let A := cycleArc G C' i j (by omega) (by omega)
    have hAp : A.IsPath := split_EarPinCap_cycleArc_isPath G C' hC' i j (by omega) hjL
    have h0_notA : C'.getVert 0 ∉ A.support := fun hm => by
      obtain ⟨k, h1, h2, hk⟩ := (split_EarPinCap_cycleArc_support_mem G C' i j (by omega) (by omega) _).mp hm
      have := hC'.getVert_injOn' (show k ≤ C'.length - 1 by omega) (show 0 ≤ C'.length - 1 by omega) hk
      omega
    let P : G.Walk (C'.getVert 0) (C'.getVert j) := .cons h0i A
    have hPp : P.IsPath := (Walk.cons_isPath_iff h0i A).mpr ⟨hAp, h0_notA⟩
    have hPlen : P.length = (j - i) + 1 := by simp [P, A, split_EarPinCap_cycleArc_length]
    have hP2 : 2 ≤ P.length := by omega
    obtain ⟨hcyc, hclen, hcsup⟩ := split_EarPinCap_cycle_of_path_edge G P hPp hP2 h0j.symm
    have hsubN : ∀ z ∈ (Walk.cons h0j.symm P).support, z ∈ N := fun z hz => by
      have hzP := hcsup z hz
      simp only [P, Walk.support_cons, List.mem_cons] at hzP
      rcases hzP with rfl | hzA
      · exact hsub' _ (C'.getVert_mem_support 0)
      · obtain ⟨k, _, _, rfl⟩ := (split_EarPinCap_cycleArc_support_mem G C' i j (by omega) (by omega) _).mp hzA
        exact hsub' _ (C'.getVert_mem_support k)
    have hceven : Even (Walk.cons h0j.symm P).length := by
      rw [hclen, hPlen, Nat.even_iff]; omega
    have hge := hmin _ hcyc hsubN hceven
    rw [Nat.even_iff] at hCeven
    omega
  
  
  
  have kill_two_arcs : ∀ {s' : α} (C' : G.Walk s' s'),
      C'.IsCycle → C'.length = C.length → (∀ z ∈ C'.support, z ∈ N) →
      ∀ (t₁ t₂ t₃ : ℕ), 0 < t₁ → t₁ < t₂ → t₂ < t₃ → t₃ < C'.length →
      t₁ % 2 = 0 → t₂ % 2 = 0 → t₃ % 2 = 0 →
      (G.Adj (C'.getVert t₁) (C'.getVert t₂) ∧ G.Adj (C'.getVert t₃) (C'.getVert 0) ∨
       G.Adj (C'.getVert t₁) (C'.getVert t₃) ∧ G.Adj (C'.getVert t₂) (C'.getVert 0)) → False := by
    intro s' C' hC' hlen' hsub' t₁ t₂ t₃ h01 h12 h23 h3L ht1 ht2 ht3 hchords
    let A1 := cycleArc G C' 0 t₁ (by omega) (by omega)
    let A2 := cycleArc G C' t₂ t₃ (by omega) (by omega)
    have hA1p : A1.IsPath := split_EarPinCap_cycleArc_isPath G C' hC' 0 t₁ (by omega) (by omega)
    have hA2p : A2.IsPath := split_EarPinCap_cycleArc_isPath G C' hC' t₂ t₃ (by omega) h3L
    have hdisj : ∀ z, z ∈ A1.support → z ∈ A2.support → False := fun z h1 h2 => by
      obtain ⟨k₁, _, hk1, rfl⟩ := (split_EarPinCap_cycleArc_support_mem G C' 0 t₁ (by omega) (by omega) z).mp h1
      obtain ⟨k₂, hk2, hk2', heq⟩ := (split_EarPinCap_cycleArc_support_mem G C' t₂ t₃ (by omega) (by omega) _).mp h2
      have := hC'.getVert_injOn' (show k₂ ≤ C'.length - 1 by omega) (show k₁ ≤ C'.length - 1 by omega) heq
      omega
    have build_path : ∀ {p q : α} (W₂ : G.Walk p q), W₂.IsPath → W₂.length = t₃ - t₂ →
        (∀ z ∈ W₂.support, z ∈ A2.support) →
        G.Adj (C'.getVert t₁) p → G.Adj q (C'.getVert 0) → False := by
      intro p q W₂ hW2p hW2len hW2sub h1p hq0
      let P := A1.append (.cons h1p W₂)
      have hW2'_p : (Walk.cons h1p W₂).IsPath :=
        (Walk.cons_isPath_iff h1p W₂).mpr ⟨hW2p, fun hm => hdisj _ A1.end_mem_support (hW2sub _ hm)⟩
      have hPp : P.IsPath := by
        have hinter : ∀ z, z ∈ A1.support → z ∈ (Walk.cons h1p W₂).support → z = C'.getVert t₁ := by
          intro z h1 h2
          simp only [Walk.support_cons, List.mem_cons] at h2
          exact h2.resolve_right (fun hm => (hdisj z h1 (hW2sub z hm)).elim)
        have hpa : ∀ {u₁ m₁ v₁ : α} (W₁ : G.Walk u₁ m₁) (W' : G.Walk m₁ v₁),
            W₁.IsPath → W'.IsPath → (∀ z, z ∈ W₁.support → z ∈ W'.support → z = m₁) →
            (W₁.append W').IsPath := by
          intro u₁ m₁ v₁ W₁ W' h1 h2 hi
          induction W₁ with
          | nil => exact h2
          | @cons x₁ y₁ z₁ hxy W₁' ih =>
            obtain ⟨h1', hxW⟩ := (Walk.cons_isPath_iff hxy W₁').mp h1
            rw [Walk.cons_append, Walk.cons_isPath_iff]
            refine ⟨ih W' h1' h2 (fun z hz1 hz2 => hi z (List.mem_cons_of_mem _ hz1) hz2), fun h => ?_⟩
            rw [Walk.mem_support_append_iff] at h
            rcases h with h | h
            · exact hxW h
            · have := hi x₁ (List.mem_cons_self ..) h; subst x₁; exact hxW W₁'.end_mem_support
        exact hpa A1 (.cons h1p W₂) hA1p hW2'_p hinter
      have hPlen : P.length = t₁ + 1 + (t₃ - t₂) := by
        simp [P, A1, Walk.length_append, split_EarPinCap_cycleArc_length, hW2len]; omega
      obtain ⟨hcyc, hclen, hcsup⟩ := split_EarPinCap_cycle_of_path_edge G P hPp (by omega) hq0
      have hsubN : ∀ z ∈ (Walk.cons hq0 P).support, z ∈ N := fun z hz => by
        have hzP := hcsup z hz
        rw [Walk.mem_support_append_iff] at hzP
        rcases hzP with hz1 | hz2
        · obtain ⟨k, _, _, rfl⟩ := (split_EarPinCap_cycleArc_support_mem G C' 0 t₁ (by omega) (by omega) _).mp hz1
          exact hsub' _ (C'.getVert_mem_support k)
        · simp only [Walk.support_cons, List.mem_cons] at hz2
          rcases hz2 with rfl | hz2
          · exact hsub' _ (C'.getVert_mem_support t₁)
          · obtain ⟨k, _, _, rfl⟩ := (split_EarPinCap_cycleArc_support_mem G C' t₂ t₃ (by omega) (by omega) _).mp (hW2sub z hz2)
            exact hsub' _ (C'.getVert_mem_support k)
      have hceven : Even (Walk.cons hq0 P).length := by rw [hclen, hPlen, Nat.even_iff]; omega
      have hge := hmin _ hcyc hsubN hceven
      rw [Nat.even_iff] at hCeven
      omega
    rcases hchords with ⟨h12a, h30a⟩ | ⟨h13a, h20a⟩
    · exact build_path A2 hA2p (split_EarPinCap_cycleArc_length G C' t₂ t₃ (by omega) (by omega)) (fun _ h => h) h12a h30a
    · exact build_path A2.reverse hA2p.reverse (by rw [Walk.length_reverse, split_EarPinCap_cycleArc_length])
        (fun z hz => by simpa [Walk.support_reverse] using hz) h13a h20a
  
  obtain ⟨ia, hia, rfl⟩ := mem_image.mp ha
  obtain ⟨ib, hib, rfl⟩ := mem_image.mp hb
  obtain ⟨ic, hic, rfl⟩ := mem_image.mp hc
  obtain ⟨id_, hid, rfl⟩ := mem_image.mp hd
  
  have rot_even (r : ℕ) (hr : r < C.length) (hr_ev : r % 2 = 0) :
      let C' := C.rotate (C.getVert r) (C.getVert_mem_support r)
      C'.IsCycle ∧ C'.length = C.length ∧ (∀ z ∈ C'.support, z ∈ N) ∧
      ∀ k < C.length, k % 2 = 0 →
        let k' := if r ≤ k then k - r else C.length + k - r
        k' < C'.length ∧ k' % 2 = 0 ∧ C'.getVert k' = C.getVert k := by
    dsimp only
    let C' := C.rotate (C.getVert r) (C.getVert_mem_support r)
    have hC' : C'.IsCycle := hC.rotate (C.getVert_mem_support r)
    have hlen' : C'.length = C.length := Walk.length_rotate C (C.getVert r) (C.getVert_mem_support r)
    have hsub' : ∀ z ∈ C'.support, z ∈ N := fun z hz =>
      hCsub z ((Walk.mem_support_rotate_iff C (C.getVert r) (C.getVert_mem_support r)).mp hz)
    refine ⟨hC', hlen', hsub', fun k hk hk_ev => ?_⟩
    have hidx_r : C.support.idxOf (C.getVert r) = r := by
      have h1 : C.getVert (C.support.idxOf (C.getVert r)) = C.getVert r :=
        C.getVert_support_idxOf (C.getVert_mem_support r)
      have hlt : C.support.idxOf (C.getVert r) < C.length := by
        by_contra! hge
        have h0 : C.getVert r = C.getVert 0 := by
          rw [← h1, C.getVert_of_length_le hge]; exact C.getVert_zero.symm
        have hr0 := hinj hr (by omega) h0
        subst hr0
        have := List.idxOf_lt_length_of_mem (C.getVert_mem_support 0)
        rw [C.getVert_zero] at this
        have h00 : C.support.idxOf s = 0 := by
          cases C with | nil => exact (hC.ne_nil rfl).elim | cons _ _ => simp [Walk.support_cons]
        rw [C.getVert_zero, h00] at hge; omega
      exact hinj hlt hr h1
    have hget_app : ∀ {u₁ m₁ v₁ : α} (W₁ : G.Walk u₁ m₁) (W₂ : G.Walk m₁ v₁) (k : ℕ),
        (W₁.append W₂).getVert k = if k ≤ W₁.length then W₁.getVert k else W₂.getVert (k - W₁.length) := by
      intro u₁ m₁ v₁ W₁ W₂
      induction W₁ with
      | nil => intro k; cases k with | zero => simp | succ n => simp
      | cons h W₁' ih =>
        intro k; cases k with
        | zero => simp
        | succ n => simp [Walk.getVert_cons_succ, ih W₂ n]
    have hget_rot : ∀ m ≤ C.length, C'.getVert m = C.getVert ((r + m) % C.length) := by
      intro m hm
      have htake_len : (C.takeUntil (C.getVert r) (C.getVert_mem_support r)).length = r := by
        rw [Walk.length_takeUntil, hidx_r]
      have hdrop_len : (C.dropUntil (C.getVert r) (C.getVert_mem_support r)).length = C.length - r := by
        have hspec := congrArg Walk.length (C.take_spec (C.getVert_mem_support r))
        rw [Walk.length_append, htake_len] at hspec; omega
      change ((C.dropUntil (C.getVert r) (C.getVert_mem_support r)).append
        (C.takeUntil (C.getVert r) (C.getVert_mem_support r))).getVert m = _
      rw [hget_app, hdrop_len]
      by_cases hm1 : m ≤ C.length - r
      · rw [ite_eq_left hm1]
        have hspec := C.take_spec (C.getVert_mem_support r)
        have h := congrArg (fun W => W.getVert (r + m)) hspec
        rw [hget_app, htake_len] at h
        by_cases hm0 : m = 0
        · subst m
          simp only [Nat.add_zero, le_rfl, ↓reduceIte] at h
          rw [Walk.getVert_zero, Nat.add_zero, Nat.mod_eq_of_lt hr]
        · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at h
          rw [h]
          by_cases hsum : r + m = C.length
          · rw [hsum, Nat.mod_self, Walk.getVert_length, C.getVert_zero]
          · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right hm1]
        have hspec := C.take_spec (C.getVert_mem_support r)
        have h := congrArg (fun W => W.getVert (m - (C.length - r))) hspec
        rw [hget_app, htake_len, ite_eq_left (by omega)] at h
        rw [h]
        have hmod : (r + m) % C.length = m - (C.length - r) := by
          have : r + m = C.length + (m - (C.length - r)) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
    rw [Nat.even_iff] at hCeven
    split_ifs with hrk
    · refine ⟨by rw [hlen']; omega, by omega, ?_⟩
      rw [hget_rot (k - r) (by omega), show r + (k - r) = k by omega, Nat.mod_eq_of_lt hk]
    · refine ⟨by rw [hlen']; omega, by omega, ?_⟩
      rw [hget_rot (C.length + k - r) (by omega)]
      have : (r + (C.length + k - r)) % C.length = k := by
        rw [show r + (C.length + k - r) = C.length + k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
      rw [this]
  
  have hiaL := mem_range.mp (mem_filter.mp hia).1; have hiaE := (mem_filter.mp hia).2
  have hibL := mem_range.mp (mem_filter.mp hib).1; have hibE := (mem_filter.mp hib).2
  have hicL := mem_range.mp (mem_filter.mp hic).1; have hicE := (mem_filter.mp hic).2
  have hidL := mem_range.mp (mem_filter.mp hid).1; have hidE := (mem_filter.mp hid).2
  have hab_ne : ia ≠ ib := fun h => hab.ne (by rw [h])
  have hcd_ne : ic ≠ id_ := fun h => hcd.ne (by rw [h])
  
  have do_shared (p q₁ q₂ : ℕ) (hp : p < C.length) (hq1 : q₁ < C.length) (hq2 : q₂ < C.length)
      (hpE : p % 2 = 0) (hq1E : q₁ % 2 = 0) (hq2E : q₂ % 2 = 0)
      (h1 : p ≠ q₁) (h2 : p ≠ q₂) (h12 : q₁ ≠ q₂)
      (ha1 : G.Adj (C.getVert p) (C.getVert q₁)) (ha2 : G.Adj (C.getVert p) (C.getVert q₂)) : False := by
    obtain ⟨hC', hlen', hsub', hmap⟩ := rot_even p hp hpE
    obtain ⟨h1L, h1E, h1eq⟩ := hmap q₁ hq1 hq1E
    obtain ⟨h2L, h2E, h2eq⟩ := hmap q₂ hq2 hq2E
    obtain ⟨_, _, h0eq⟩ := hmap p hp hpE
    have h0eq' : (C.rotate (C.getVert p) (C.getVert_mem_support p)).getVert 0 = C.getVert p :=
      Walk.getVert_zero _
    set k₁ := if p ≤ q₁ then q₁ - p else C.length + q₁ - p
    set k₂ := if p ≤ q₂ then q₂ - p else C.length + q₂ - p
    have hk1_pos : 0 < k₁ := by dsimp [k₁]; split_ifs <;> omega
    have hk2_pos : 0 < k₂ := by dsimp [k₂]; split_ifs <;> omega
    have hk12 : k₁ ≠ k₂ := by dsimp [k₁, k₂]; split_ifs <;> omega
    rw [← h0eq', ← h1eq] at ha1
    rw [← h0eq', ← h2eq] at ha2
    by_cases hlt : k₁ < k₂
    · exact kill_shared _ hC' hlen' hsub' k₁ k₂ hk1_pos hlt h2L h1E h2E ha1 ha2
    · exact kill_shared _ hC' hlen' hsub' k₂ k₁ hk2_pos (by omega) h1L h2E h1E ha2 ha1
  by_cases hac : ia = ic
  · subst ic; exact do_shared ia ib id_ hiaL hibL hidL hiaE hibE hidE hab_ne hcd_ne
      (fun h => hne_edges (by rw [h])) hab hcd
  by_cases had : ia = id_
  · subst id_; exact do_shared ia ib ic hiaL hibL hicL hiaE hibE hicE hab_ne hcd_ne.symm
      (fun h => hne_edges (by rw [h, pair_comm])) hab hcd.symm
  by_cases hbc : ib = ic
  · subst ic; exact do_shared ib ia id_ hibL hiaL hidL hibE hiaE hidE hab_ne.symm hcd_ne
      (fun h => hne_edges (by rw [h, pair_comm])) hab.symm hcd
  by_cases hbd : ib = id_
  · subst id_; exact do_shared ib ia ic hibL hiaL hicL hibE hiaE hicE hab_ne.symm hcd_ne.symm
      (fun h => hne_edges (by rw [h])) hab.symm hcd.symm
  
  obtain ⟨hC', hlen', hsub', hmap⟩ := rot_even ia hiaL hiaE
  obtain ⟨_, _, h0eq⟩ := hmap ia hiaL hiaE
  obtain ⟨hbL', hbE', hbeq⟩ := hmap ib hibL hibE
  obtain ⟨hcL', hcE', hceq⟩ := hmap ic hicL hicE
  obtain ⟨hdL', hdE', hdeq⟩ := hmap id_ hidL hidE
  have h0eq' : (C.rotate (C.getVert ia) (C.getVert_mem_support ia)).getVert 0 = C.getVert ia :=
    Walk.getVert_zero _
  set kb := if ia ≤ ib then ib - ia else C.length + ib - ia
  set kc := if ia ≤ ic then ic - ia else C.length + ic - ia
  set kd := if ia ≤ id_ then id_ - ia else C.length + id_ - ia
  have hkb_pos : 0 < kb := by dsimp [kb]; split_ifs <;> omega
  have hkc_pos : 0 < kc := by dsimp [kc]; split_ifs <;> omega
  have hkd_pos : 0 < kd := by dsimp [kd]; split_ifs <;> omega
  have hbc' : kb ≠ kc := by dsimp [kb, kc]; split_ifs <;> omega
  have hbd' : kb ≠ kd := by dsimp [kb, kd]; split_ifs <;> omega
  have hcd' : kc ≠ kd := by dsimp [kc, kd]; split_ifs <;> omega
  rw [← h0eq', ← hbeq] at hab
  rw [← hceq, ← hdeq] at hcd
  
  
  
  
  
  
  
  
  
  
  have h_from_sorted : ∀ {s' : α} (C' : G.Walk s' s'),
      C'.IsCycle → C'.length = C.length → (∀ z ∈ C'.support, z ∈ N) →
      ∀ (x1 x2 x3 : ℕ), 0 < x1 → x1 < C'.length → 0 < x2 → x2 < C'.length → 0 < x3 → x3 < C'.length →
      x1 % 2 = 0 → x2 % 2 = 0 → x3 % 2 = 0 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      G.Adj (C'.getVert 0) (C'.getVert x1) → G.Adj (C'.getVert x2) (C'.getVert x3) →
      (x2 < x1 ∨ x3 < x1) → False := by
    intro s' C' hC' hlen' hsub' x1 x2 x3 h10 h1L h20 h2L h30 h3L h1E h2E h3E h12 h13 h23 ha1 ha23 hnot_min
    by_cases h23lt : x2 < x3
    · by_cases h12lt : x1 < x2
      · omega
      · by_cases h13lt : x1 < x3
        · 
          exact kill_two_arcs C' hC' hlen' hsub' x2 x1 x3 h20 (by omega) h13lt h3L h2E h1E h3E
            (Or.inr ⟨ha23, ha1.symm⟩)
        · 
          exact kill_two_arcs C' hC' hlen' hsub' x2 x3 x1 h20 h23lt (by omega) h1L h2E h3E h1E
            (Or.inl ⟨ha23, ha1.symm⟩)
    · by_cases h13lt : x1 < x3
      · omega
      · by_cases h12lt : x1 < x2
        · 
          exact kill_two_arcs C' hC' hlen' hsub' x3 x1 x2 h30 (by omega) h12lt h2L h3E h1E h2E
            (Or.inr ⟨ha23.symm, ha1.symm⟩)
        · 
          exact kill_two_arcs C' hC' hlen' hsub' x3 x2 x1 h30 (by omega) (by omega) h1L h3E h2E h1E
            (Or.inl ⟨ha23.symm, ha1.symm⟩)
  by_cases hnm : kc < kb ∨ kd < kb
  · exact h_from_sorted _ hC' hlen' hsub' kb kc kd hkb_pos hbL' hkc_pos hcL' hkd_pos hdL'
      hbE' hcE' hdE' hbc' hbd' hcd' hab hcd hnm
  · 
    obtain ⟨hC2, hlen2, hsub2, hmap2⟩ := rot_even ib hibL hibE
    obtain ⟨_, _, h0eq2⟩ := hmap2 ib hibL hibE
    obtain ⟨haL2, haE2, haeq2⟩ := hmap2 ia hiaL hiaE
    obtain ⟨hcL2, hcE2, hceq2⟩ := hmap2 ic hicL hicE
    obtain ⟨hdL2, hdE2, hdeq2⟩ := hmap2 id_ hidL hidE
    have h0eq2' : (C.rotate (C.getVert ib) (C.getVert_mem_support ib)).getVert 0 = C.getVert ib :=
      Walk.getVert_zero _
    set ka2 := if ib ≤ ia then ia - ib else C.length + ia - ib
    set kc2 := if ib ≤ ic then ic - ib else C.length + ic - ib
    set kd2 := if ib ≤ id_ then id_ - ib else C.length + id_ - ib
    have hka2_pos : 0 < ka2 := by dsimp [ka2]; split_ifs <;> omega
    have hkc2_pos : 0 < kc2 := by dsimp [kc2]; split_ifs <;> omega
    have hkd2_pos : 0 < kd2 := by dsimp [kd2]; split_ifs <;> omega
    have hac2 : ka2 ≠ kc2 := by dsimp [ka2, kc2]; split_ifs <;> omega
    have had2 : ka2 ≠ kd2 := by dsimp [ka2, kd2]; split_ifs <;> omega
    have hcd2 : kc2 ≠ kd2 := by dsimp [kc2, kd2]; split_ifs <;> omega
    have hkb_lt_kc : kb < kc := by omega
    have hkc2_lt : kc2 < ka2 := split_EarPinCap_rot_order_lt C.length ia ib ic hiaL hibL hicL hab_ne hac hbc hkb_lt_kc
    have hab2 : G.Adj ((C.rotate (C.getVert ib) (C.getVert_mem_support ib)).getVert 0)
        ((C.rotate (C.getVert ib) (C.getVert_mem_support ib)).getVert ka2) := by
      rw [h0eq2', haeq2]; rw [h0eq', hbeq] at hab; exact hab.symm
    have hcd2_adj : G.Adj ((C.rotate (C.getVert ib) (C.getVert_mem_support ib)).getVert kc2)
        ((C.rotate (C.getVert ib) (C.getVert_mem_support ib)).getVert kd2) := by
      rw [hceq2, hdeq2]; rwa [hceq, hdeq] at hcd
    exact h_from_sorted _ hC2 hlen2 hsub2 ka2 kc2 kd2 hka2_pos haL2 hkc2_pos hcL2 hkd2_pos hdL2
      haE2 hcE2 hdE2 hac2 had2 hcd2 hab2 hcd2_adj (Or.inl hkc2_lt)

omit [Fintype α] [DecidableRel G.Adj] in
 

theorem shortest_even_cycle_one_chord_both {N : Finset α} {s : α} (C : G.Walk s s)
    (hC : C.IsCycle) (hCsub : ∀ z ∈ C.support, z ∈ N) (hCeven : Even C.length)
    (hmin : ∀ {s' : α} (C' : G.Walk s' s'), C'.IsCycle → (∀ z ∈ C'.support, z ∈ N) →
      Even C'.length → C.length ≤ C'.length) :
    let C₀ := ((range C.length).filter (fun i => i % 2 = 0)).image C.getVert
    let C₁ := ((range C.length).filter (fun i => i % 2 = 1)).image C.getVert
    (∀ {a b c d : α}, a ∈ C₀ → b ∈ C₀ → c ∈ C₀ → d ∈ C₀ →
      G.Adj a b → G.Adj c d → ({a, b} : Finset α) = {c, d}) ∧
    (∀ {a b c d : α}, a ∈ C₁ → b ∈ C₁ → c ∈ C₁ → d ∈ C₁ →
      G.Adj a b → G.Adj c d → ({a, b} : Finset α) = {c, d}) := by
  dsimp only
  refine ⟨shortest_even_cycle_one_chord G C hC hCsub hCeven hmin, ?_⟩
  have hlen4 : 4 ≤ C.length := by have := hC.three_le_length; rw [Nat.even_iff] at hCeven; omega
  let C' := C.rotate (C.getVert 1) (C.getVert_mem_support 1)
  have hC' : C'.IsCycle := hC.rotate (C.getVert_mem_support 1)
  have hlen' : C'.length = C.length := Walk.length_rotate C (C.getVert 1) (C.getVert_mem_support 1)
  have hsub' : ∀ z ∈ C'.support, z ∈ N := fun z hz =>
    hCsub z ((Walk.mem_support_rotate_iff C (C.getVert 1) (C.getVert_mem_support 1)).mp hz)
  have hmin' : ∀ {s' : α} (C'' : G.Walk s' s'), C''.IsCycle → (∀ z ∈ C''.support, z ∈ N) →
      Even C''.length → C'.length ≤ C''.length := fun C'' h1 h2 h3 => by
    rw [hlen']; exact hmin C'' h1 h2 h3
  have hC1_sub : ((range C.length).filter (fun i => i % 2 = 1)).image C.getVert ⊆
      ((range C'.length).filter (fun i => i % 2 = 0)).image C'.getVert := by
    have hinj {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (heq : C.getVert i = C.getVert j) : i = j :=
      hC.getVert_injOn' (show i ≤ C.length - 1 by omega) (show j ≤ C.length - 1 by omega) heq
    have hidx1 : C.support.idxOf (C.getVert 1) = 1 := by
      have h1 : C.getVert (C.support.idxOf (C.getVert 1)) = C.getVert 1 :=
        C.getVert_support_idxOf (C.getVert_mem_support 1)
      have hlt : C.support.idxOf (C.getVert 1) < C.length := by
        by_contra! hge
        have h0 : C.getVert 1 = C.getVert 0 := by
          rw [← h1, C.getVert_of_length_le hge]; exact C.getVert_zero.symm
        have := hinj (by omega) (by omega) h0; omega
      exact hinj hlt (by omega) h1
    have htake1 : (C.takeUntil (C.getVert 1) (C.getVert_mem_support 1)).length = 1 := by
      rw [Walk.length_takeUntil, hidx1]
    have hdrop1 : (C.dropUntil (C.getVert 1) (C.getVert_mem_support 1)).length = C.length - 1 := by
      have hspec := congrArg Walk.length (C.take_spec (C.getVert_mem_support 1))
      rw [Walk.length_append, htake1] at hspec; omega
    have hget_app : ∀ {u₁ m₁ v₁ : α} (W₁ : G.Walk u₁ m₁) (W₂ : G.Walk m₁ v₁) (k : ℕ),
        (W₁.append W₂).getVert k = if k ≤ W₁.length then W₁.getVert k else W₂.getVert (k - W₁.length) := by
      intro u₁ m₁ v₁ W₁ W₂
      induction W₁ with
      | nil => intro k; cases k <;> simp
      | cons h W₁' ih => intro k; cases k with | zero => simp | succ n => simp [Walk.getVert_cons_succ, ih W₂ n]
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have hiL := mem_range.mp (mem_filter.mp hi).1
    have hiO := (mem_filter.mp hi).2
    refine mem_image.mpr ⟨i - 1, mem_filter.mpr ⟨mem_range.mpr (by rw [hlen']; omega), by omega⟩, ?_⟩
    change ((C.dropUntil (C.getVert 1) (C.getVert_mem_support 1)).append
      (C.takeUntil (C.getVert 1) (C.getVert_mem_support 1))).getVert (i - 1) = C.getVert i
    rw [hget_app, hdrop1, ite_eq_left (by omega)]
    by_cases hi1 : i = 1
    · subst i; exact Walk.getVert_zero _
    · have hspec := C.take_spec (C.getVert_mem_support 1)
      have h := congrArg (fun W => W.getVert i) hspec
      rw [hget_app, htake1, ite_eq_right (by omega)] at h
      exact h
  intro a b c d ha hb hc hd hab hcd
  exact shortest_even_cycle_one_chord G C' hC' hsub' (by rw [hlen']; exact hCeven) hmin'
    (hC1_sub ha) (hC1_sub hb) (hC1_sub hc) (hC1_sub hd) hab hcd

 

 

noncomputable def compIn (U : Finset α) (u₀ : α) : Finset α := by
  classical
  exact U.filter (fun z => ∃ p : G.Walk u₀ z, ∀ w ∈ p.support, w ∈ U)

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem mem_compIn_iff {U : Finset α} {u₀ z : α} :
    z ∈ compIn G U u₀ ↔ z ∈ U ∧ ∃ p : G.Walk u₀ z, ∀ w ∈ p.support, w ∈ U := by
  classical
  simp [compIn]

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem self_mem_compIn {U : Finset α} {u₀ : α} (hu₀ : u₀ ∈ U) : u₀ ∈ compIn G U u₀ :=
  (mem_compIn_iff G).mpr ⟨hu₀, .nil, fun w hw => by
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu₀⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem compIn_subset {U : Finset α} {u₀ : α} : compIn G U u₀ ⊆ U := fun _ h =>
  ((mem_compIn_iff G).mp h).1

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem compIn_closed {U : Finset α} {u₀ a b : α} (ha : a ∈ compIn G U u₀) (hb : b ∈ U)
    (hab : G.Adj a b) : b ∈ compIn G U u₀ := by
  obtain ⟨_, p, hp⟩ := (mem_compIn_iff G).mp ha
  refine (mem_compIn_iff G).mpr ⟨hb, p.concat hab, fun w hw => ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
  exact hw.elim (hp w) (fun e => e ▸ hb)

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem compIn_eq_of_mem {U : Finset α} {u₀ v₀ : α} (hv : v₀ ∈ compIn G U u₀) :
    compIn G U v₀ = compIn G U u₀ := by
  obtain ⟨_, p, hp⟩ := (mem_compIn_iff G).mp hv
  ext z
  simp only [mem_compIn_iff]
  constructor
  · rintro ⟨hz, q, hq⟩
    refine ⟨hz, p.append q, fun w hw => ?_⟩
    rw [Walk.mem_support_append_iff] at hw
    exact hw.elim (hp w) (hq w)
  · rintro ⟨hz, q, hq⟩
    refine ⟨hz, p.reverse.append q, fun w hw => ?_⟩
    rw [Walk.mem_support_append_iff] at hw
    exact hw.elim (fun h => hp w (by simpa [Walk.support_reverse] using h)) (hq w)

omit [Fintype α] [DecidableRel G.Adj] in
 



theorem pin_from_free_tri {U T₀ T₁ : Finset α} {r u₁ u₂ : α}
    (hUT₀ : Disjoint U T₀) (hUT₁ : Disjoint U T₁)
    (hrU : r ∉ U) (hrT₀ : r ∉ T₀)
    (hu₁U : u₁ ∈ U) (hu₂U : u₂ ∈ U)
    (hru₁ : G.Adj r u₁) (hru₂ : G.Adj r u₂) (hu₁₂ : G.Adj u₁ u₂) :
    let B := compIn G U u₁
    (∀ a ∈ B, ∀ t ∈ T₀ ∪ T₁, ¬ G.Adj a t) ∨
    ∃ P₁ Q₁ : Finset α, P₁ ⊆ B ∧ Q₁ ⊆ B ∧ Disjoint P₁ Q₁ ∧
      (∃ s ∈ Q₁, G.Adj r s) ∧
      (∀ z ∈ P₁, ∃ a b, G.Adj z a ∧ G.Adj z b ∧ a ≠ b ∧
        (a ∈ Q₁ ∨ a ∈ T₁) ∧ (b ∈ Q₁ ∨ b ∈ T₁)) ∧
      (∀ z ∈ Q₁, ∃ a b, G.Adj z a ∧ G.Adj z b ∧ a ≠ b ∧
        (a ∈ P₁ ∨ a ∈ T₀ ∨ a = r) ∧ (b ∈ P₁ ∨ b ∈ T₀ ∨ b = r)) := by
  classical
  dsimp only
  set B := compIn G U u₁
  have hu₁B : u₁ ∈ B := self_mem_compIn G hu₁U
  have hu₂B : u₂ ∈ B := compIn_closed G hu₁B hu₂U hu₁₂
  by_cases hreach : ∃ a ∈ B, ∃ t ∈ T₀ ∪ T₁, G.Adj a t
  · right
    
    have hex_len : ∃ L : ℕ, ∃ s t : α, (s = u₁ ∨ s = u₂) ∧ ∃ P : G.Walk s t,
        P.IsPath ∧ P.length = L ∧ (∀ z ∈ P.support, z ∈ B) ∧ ∃ p ∈ T₀ ∪ T₁, G.Adj t p := by
      obtain ⟨a, haB, p, hpT, hap⟩ := hreach
      obtain ⟨_, W, hW⟩ := (mem_compIn_iff G).mp haB
      refine ⟨W.toPath.val.length, u₁, a, Or.inl rfl, W.toPath.val, W.toPath.property, rfl, fun z hz => ?_, p, hpT, hap⟩
      have hzW := Walk.support_toPath_subset_support W hz
      exact (mem_compIn_iff G).mpr ⟨hW z hzW, W.takeUntil z hzW,
        fun w hw => hW w (Walk.support_takeUntil_subset_support W hzW hw)⟩
    let L := Nat.find hex_len
    obtain ⟨s, t, hs, P, hPp, hPlen, hPsub, p, hpT, htp⟩ := Nat.find_spec hex_len
    have hRmin : ∀ {s' t' : α}, (s' = u₁ ∨ s' = u₂) → ∀ (P' : G.Walk s' t'),
        P'.IsPath → (∀ z ∈ P'.support, z ∈ B) → (∃ p' ∈ T₀ ∪ T₁, G.Adj t' p') → L ≤ P'.length :=
      fun {s' t'} hs' P' hP'p hsub' htp' => Nat.find_min' hex_len ⟨s', t', hs', P', hP'p, rfl, hsub', htp'⟩
    
    let s' := if s = u₁ then u₂ else u₁
    have hs'_or : s' = u₁ ∨ s' = u₂ := by dsimp [s']; split_ifs <;> simp
    have hs'_ne : s' ≠ s := by
      dsimp [s']; rcases hs with rfl | rfl
      · simp [hu₁₂.ne.symm]
      · simp [hu₁₂.ne, hu₁₂.ne.symm]
    have hs's : G.Adj s' s := by
      dsimp [s']; rcases hs with rfl | rfl
      · simp [hu₁₂.symm]
      · simp [hu₁₂.ne.symm, hu₁₂]
    have hrs : G.Adj r s := hs.elim (fun e => e ▸ hru₁) (fun e => e ▸ hru₂)
    have hrs' : G.Adj r s' := by
      dsimp [s']; split_ifs; exact hru₂; exact hru₁
    have hs'B : s' ∈ B := hs'_or.elim (fun e => e ▸ hu₁B) (fun e => e ▸ hu₂B)
    have hs'_notP : s' ∉ P.support := by
      intro hm
      let Q := P.dropUntil s' hm
      have hQp : Q.IsPath := hPp.dropUntil hm
      have hQsub : ∀ z ∈ Q.support, z ∈ B := fun z hz => hPsub z (Walk.support_dropUntil_subset_support P hm hz)
      have hspec := congrArg Walk.length (P.take_spec hm)
      rw [Walk.length_append] at hspec
      have htake_pos : 0 < (P.takeUntil s' hm).length := by
        by_contra! h0
        have hnil := Walk.eq_of_length_eq_zero (show (P.takeUntil s' hm).length = 0 by omega)
        exact hs'_ne hnil.symm
      have hminQ := hRmin hs'_or Q hQp hQsub ⟨p, hpT, htp⟩
      change L ≤ (P.dropUntil s' hm).length at hminQ
      omega
    
    have hex_R' : ∃ (s₀ : α) (R' : G.Walk s₀ t), R'.IsPath ∧ G.Adj r s₀ ∧
        (∀ z ∈ R'.support, z ∈ B) ∧ decide (R'.length % 2 = 0) = !(decide (p ∈ T₁)) := by
      by_cases hpar : decide (P.length % 2 = 0) = !(decide (p ∈ T₁))
      · exact ⟨s, P, hPp, hrs, hPsub, hpar⟩
      · refine ⟨s', .cons hs's P, (Walk.cons_isPath_iff hs's P).mpr ⟨hPp, hs'_notP⟩, hrs', ?_, ?_⟩
        · intro z hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          exact hz.elim (fun e => e ▸ hs'B) (hPsub z)
        · rw [Walk.length_cons]
          by_cases hp1 : p ∈ T₁ <;> simp [hp1] at hpar ⊢ <;> omega
    obtain ⟨s₀, R', hR'p, hrs₀, hR'sub, hR'par⟩ := hex_R'
    obtain ⟨hP₁sub, hQ₁sub, hPQ₁, hmem, hint⟩ := path_alt_color G R' hR'p hR'sub false
    refine ⟨_, _, hP₁sub, hQ₁sub, hPQ₁,
      ⟨R'.getVert 0, (hmem 0 (Nat.zero_le _)).2 (by decide), by rw [R'.getVert_zero]; exact hrs₀⟩, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      obtain ⟨hir, hip⟩ := mem_filter.mp hi
      have hiL := mem_range.mp hir
      have h0 : 0 < i := by
        by_contra! h
        have hi0 : i = 0 := by omega
        rw [hi0] at hip; simp at hip
      by_cases hL : i = R'.length
      · subst i
        have hpT₁ : p ∈ T₁ := by
          rw [hip] at hR'par
          by_contra hn; simp [hn] at hR'par
        have hprev := (R'.adj_getVert_succ (i := R'.length - 1) (by omega)).symm
        rw [show R'.length - 1 + 1 = R'.length by omega] at hprev
        have hprev_mem : R'.getVert (R'.length - 1) ∈
            ((range (R'.length + 1)).filter (fun i => decide (i % 2 = 0) = !false)).image R'.getVert :=
          (hmem (R'.length - 1) (by omega)).2 (by simp at hip ⊢; omega)
        have hne : R'.getVert (R'.length - 1) ≠ p := fun e =>
          Finset.disjoint_left.mp hUT₁ (compIn_subset G (hQ₁sub hprev_mem)) (e ▸ hpT₁)
        exact ⟨R'.getVert (R'.length - 1), p, hprev, by rw [R'.getVert_length]; exact htp, hne,
          Or.inl hprev_mem, Or.inr hpT₁⟩
      · obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := (hint i h0 (by omega)).1 hip
        exact ⟨a, b, hza, hzb, hab, Or.inl ha, Or.inl hb⟩
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      obtain ⟨hir, hip⟩ := mem_filter.mp hi
      have hiL := mem_range.mp hir
      by_cases h0 : i = 0
      · subst i
        by_cases hL0 : R'.length = 0
        · have hpT₀ : p ∈ T₀ := by
            rw [hL0] at hR'par
            have hnp1 : p ∉ T₁ := fun h => by simp [h] at hR'par
            exact (mem_union.mp hpT).resolve_right hnp1
          have ht0 : R'.getVert 0 = t := by rw [← hL0, R'.getVert_length]
          exact ⟨r, p, by rw [R'.getVert_zero]; exact hrs₀.symm, by rw [ht0]; exact htp,
            fun e => hrT₀ (e ▸ hpT₀), Or.inr (Or.inr rfl), Or.inr (Or.inl hpT₀)⟩
        · have h1_mem : R'.getVert 1 ∈
              ((range (R'.length + 1)).filter (fun i => decide (i % 2 = 0) = false)).image R'.getVert :=
            (hmem 1 (by omega)).1 (by decide)
          have hne : r ≠ R'.getVert 1 := fun e =>
            hrU (e ▸ compIn_subset G (hP₁sub h1_mem))
          exact ⟨r, R'.getVert 1, by rw [R'.getVert_zero]; exact hrs₀.symm,
            R'.adj_getVert_succ (i := 0) (by omega), hne, Or.inr (Or.inr rfl), Or.inl h1_mem⟩
      · by_cases hL : i = R'.length
        · subst i
          have hpT₀ : p ∈ T₀ := by
            rw [hip] at hR'par
            have hnp1 : p ∉ T₁ := fun h => by simp [h] at hR'par
            exact (mem_union.mp hpT).resolve_right hnp1
          have hprev := (R'.adj_getVert_succ (i := R'.length - 1) (by omega)).symm
          rw [show R'.length - 1 + 1 = R'.length by omega] at hprev
          have hprev_mem : R'.getVert (R'.length - 1) ∈
              ((range (R'.length + 1)).filter (fun i => decide (i % 2 = 0) = false)).image R'.getVert :=
            (hmem (R'.length - 1) (by omega)).1 (by simp at hip ⊢; omega)
          have hne : R'.getVert (R'.length - 1) ≠ p := fun e =>
            Finset.disjoint_left.mp hUT₀ (compIn_subset G (hP₁sub hprev_mem)) (e ▸ hpT₀)
          exact ⟨R'.getVert (R'.length - 1), p, hprev, by rw [R'.getVert_length]; exact htp, hne,
            Or.inl hprev_mem, Or.inr (Or.inl hpT₀)⟩
        · obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := (hint i (by omega) (by omega)).2 hip
          exact ⟨a, b, hza, hzb, hab, Or.inl ha, Or.inl hb⟩
  · left; push Not at hreach; exact hreach

 


theorem split_EarPinCap_ear_doubling_one_free_tri {e r₁ r₂ v : α}
    (he : e ∉ core G) (hv : v ∈ core G) (hvr₁ : v ≠ r₁) (hvr₂ : v ≠ r₂)
    (her₁ : G.Adj e r₁) (her₂ : G.Adj e r₂) (hr₁₂ : r₁ ≠ r₂)
    (heN : G.neighborFinset e = {r₁, r₂})
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    {T₀ T₁ : Finset α}
    (hT₀sub : T₀ ⊆ (core G).erase v) (hT₁sub : T₁ ⊆ (core G).erase v)
    (hTdisj : Disjoint T₀ T₁) (hr₁T₀ : r₁ ∈ T₀)
    (hr₂W : r₂ ∈ (core G).erase v) (hr₂T₀ : r₂ ∉ T₀) (hr₂T₁ : r₂ ∉ T₁)
    (hvT₀ : 2 ≤ (T₀.filter (G.Adj v)).card) (hvT₁ : 2 ≤ (T₁.filter (G.Adj v)).card)
    (hsupT₀ : ∀ w ∈ T₀, ∃ a b, G.Adj w a ∧ G.Adj w b ∧ a ≠ b ∧
      (a ∈ T₁ ∨ a ∉ core G) ∧ (b ∈ T₁ ∨ b ∉ core G))
    (hsupT₁ : ∀ w ∈ T₁, ∃ a b, G.Adj w a ∧ G.Adj w b ∧ a ≠ b ∧
      (a ∈ T₀ ∨ a ∉ core G) ∧ (b ∈ T₀ ∨ b ∉ core G))
    {u₁ u₂ : α} (hu₁W : u₁ ∈ (core G).erase v) (hu₂W : u₂ ∈ (core G).erase v)
    (hu₁T : u₁ ∉ T₀ ∪ T₁) (hu₂T : u₂ ∉ T₀ ∪ T₁)
    (hr₂u₁ : G.Adj r₂ u₁) (hr₂u₂ : G.Adj r₂ u₂) (hu₁₂ : G.Adj u₁ u₂) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
  classical
  let W := (core G).erase v
  let U := W \ (insert r₂ (T₀ ∪ T₁))
  have hUT₀ : Disjoint U T₀ := Finset.disjoint_left.mpr fun z hzU hz0 =>
    (mem_sdiff.mp hzU).2 (mem_insert_of_mem (mem_union_left _ hz0))
  have hUT₁ : Disjoint U T₁ := Finset.disjoint_left.mpr fun z hzU hz1 =>
    (mem_sdiff.mp hzU).2 (mem_insert_of_mem (mem_union_right _ hz1))
  have hr₂U : r₂ ∉ U := fun h => (mem_sdiff.mp h).2 (mem_insert_self ..)
  have hu₁U : u₁ ∈ U := mem_sdiff.mpr ⟨hu₁W, by simp [hr₂u₁.ne.symm, hu₁T]⟩
  have hu₂U : u₂ ∈ U := mem_sdiff.mpr ⟨hu₂W, by simp [hr₂u₂.ne.symm, hu₂T]⟩
  rcases pin_from_free_tri G hUT₀ hUT₁ hr₂U hr₂T₀ hu₁U hu₂U hr₂u₁ hr₂u₂ hu₁₂ with
    hnoedge | ⟨P₁, Q₁, hP₁B, hQ₁B, hPQ₁, ⟨s, hsQ₁, hr₂s⟩, hsupP₁, hsupQ₁⟩
  · 
    
    set B := compIn G U u₁
    let P := insert r₂ T₀ ∪ T₁
    obtain ⟨c, hce, hc⟩ := exists_minimalCut G W P (fun z => decide (z ∈ T₁))
    have hcT₀ (z : α) (hz : z ∈ T₀) : c z = false := by
      have h1 : z ∉ T₁ := Finset.disjoint_left.mp hTdisj hz
      simpa [h1] using hce z (mem_union_left _ (mem_insert_of_mem hz))
    have hcT₁ (z : α) (hz : z ∈ T₁) : c z = true := by
      simpa [hz] using hce z (mem_union_right _ hz)
    have hcr₂ : c r₂ = false := by
      simpa [hr₂T₁] using hce r₂ (mem_union_left _ (mem_insert_self ..))
    have hcr₁ : c r₁ = false := hcT₀ r₁ hr₁T₀
    have hv0 : 2 ≤ ((side W c false).filter (G.Adj v)).card :=
      hvT₀.trans (card_le_card fun z hz => by
        obtain ⟨hz0, hvz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hT₀sub hz0, hcT₀ z hz0⟩, hvz⟩)
    have hv1 : 2 ≤ ((side W c true).filter (G.Adj v)).card :=
      hvT₁.trans (card_le_card fun z hz => by
        obtain ⟨hz1, hvz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hT₁sub hz1, hcT₁ z hz1⟩, hvz⟩)
    have hnot_side (b : Bool) (a : α) (ha : (if b then a ∈ T₀ else a ∈ T₁) ∨ a ∉ core G) :
        a ∉ insert v (side W c b) := by
      intro hm
      rcases mem_insert.mp hm with rfl | hm
      · rcases ha with ha | ha
        · cases b
          · exact (mem_erase.mp (hT₁sub ha)).1 rfl
          · exact (mem_erase.mp (hT₀sub ha)).1 rfl
        · exact ha hv
      · obtain ⟨haW, hab⟩ := mem_filter.mp hm
        rcases ha with ha | ha
        · cases b
          · have := hcT₁ a ha; simp [hab] at this
          · have := hcT₀ a ha; simp [hab] at this
        · exact ha (mem_of_mem_erase haW)
    have hBW : B ⊆ W := (compIn_subset G).trans sdiff_subset
    have hBP : Disjoint B P := Finset.disjoint_left.mpr fun z hzB hzP => by
      have hzU := compIn_subset G hzB
      have hnot := (mem_sdiff.mp hzU).2
      rcases mem_union.mp hzP with h1 | h2
      · rcases mem_insert.mp h1 with rfl | h1
        · exact hnot (mem_insert_self ..)
        · exact hnot (mem_insert_of_mem (mem_union_left _ h1))
      · exact hnot (mem_insert_of_mem (mem_union_right _ h2))
    have hr₂_notB : r₂ ∉ B := fun h => hr₂U (compIn_subset G h)
    have hattach : ∀ a ∈ B, ∀ b ∈ W \ B, G.Adj a b → b = r₂ := by
      intro a haB b hbWB hab
      obtain ⟨hbW, hb_notB⟩ := mem_sdiff.mp hbWB
      by_contra hbr₂
      have hbT : b ∉ T₀ ∪ T₁ := fun h => hnoedge a haB b h hab
      have hbU : b ∈ U := mem_sdiff.mpr ⟨hbW, by simp [hbr₂, hbT]⟩
      exact hb_notB (compIn_closed G haB hbU hab)
    obtain ⟨u, huB, hr₂u, hcu⟩ := hc.branch_support G hBW (mem_sdiff.mpr ⟨hr₂W, hr₂_notB⟩)
      (self_mem_compIn G hu₁U) hr₂u₁ hBP hattach
    refine ear_doubling_cut G he hv hvr₁ hvr₂ her₁ her₂ hr₁₂ heN hnopiv hc hcr₁ hcr₂ hv0 hv1 ?_
    intro w hwP
    rcases mem_union.mp hwP with h1 | h2
    · rcases mem_insert.mp h1 with rfl | hwT₀
      · rw [hcr₂]
        have hu_not : u ∉ insert v (side W c false) := by
          intro hm
          rcases mem_insert.mp hm with rfl | hm
          · exact (mem_erase.mp (hBW huB)).1 rfl
          · exact hcu ((mem_filter.mp hm).2.trans hcr₂.symm)
        have he_not : e ∉ insert v (side W c false) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm
          · exact he hv
          · exact he (mem_of_mem_erase (mem_filter.mp hm).1)
        exact ⟨e, u, her₂.symm, hr₂u, fun h => he (h ▸ mem_of_mem_erase (hBW huB)), he_not, hu_not⟩
      · rw [hcT₀ w hwT₀]
        obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupT₀ w hwT₀
        exact ⟨a, b, hwa, hwb, hab, hnot_side false a ha, hnot_side false b hb⟩
    · rw [hcT₁ w h2]
      obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupT₁ w h2
      exact ⟨a, b, hwa, hwb, hab, hnot_side true a ha, hnot_side true b hb⟩
  · 
    have hP₁U : P₁ ⊆ U := hP₁B.trans (compIn_subset G)
    have hQ₁U : Q₁ ⊆ U := hQ₁B.trans (compIn_subset G)
    let P₀ := insert r₂ T₀ ∪ P₁
    let Q₀ := T₁ ∪ Q₁
    have hP₀sub : P₀ ⊆ W := union_subset (insert_subset hr₂W hT₀sub) (hP₁U.trans sdiff_subset)
    have hQ₀sub : Q₀ ⊆ W := union_subset hT₁sub (hQ₁U.trans sdiff_subset)
    have hPQ₀ : Disjoint P₀ Q₀ := by
      rw [Finset.disjoint_left]; intro z hzP hzQ
      rcases mem_union.mp hzP with h1 | h2 <;> rcases mem_union.mp hzQ with h3 | h4
      · rcases mem_insert.mp h1 with rfl | h1
        · exact hr₂T₁ h3
        · exact Finset.disjoint_left.mp hTdisj h1 h3
      · rcases mem_insert.mp h1 with rfl | h1
        · exact hr₂U (hQ₁U h4)
        · exact Finset.disjoint_left.mp hUT₀ (hQ₁U h4) h1
      · exact Finset.disjoint_left.mp hUT₁ (hP₁U h2) h3
      · exact Finset.disjoint_left.mp hPQ₁ h2 h4
    have hvP₀ : 2 ≤ (P₀.filter (G.Adj v)).card :=
      hvT₀.trans (card_le_card fun z hz => by
        obtain ⟨hz0, hvz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_union_left _ (mem_insert_of_mem hz0), hvz⟩)
    have hvQ₀ : 2 ≤ (Q₀.filter (G.Adj v)).card :=
      hvT₁.trans (card_le_card fun z hz => by
        obtain ⟨hz1, hvz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_union_left _ hz1, hvz⟩)
    refine ear_doubling_PQ G he hv hvr₁ hvr₂ her₁ her₂ hr₁₂ heN hnopiv
      hP₀sub hQ₀sub hPQ₀ (mem_union_left _ (mem_insert_of_mem hr₁T₀))
      (mem_union_left _ (mem_insert_self ..)) hvP₀ hvQ₀ ?_ ?_
    · intro w hw
      rcases mem_union.mp hw with h1 | h2
      · rcases mem_insert.mp h1 with rfl | hwT₀
        · exact ⟨e, s, her₂.symm, hr₂s,
            fun h => he (h ▸ mem_of_mem_erase (sdiff_subset (hQ₁U hsQ₁))),
            Or.inr he, Or.inl (mem_union_right _ hsQ₁)⟩
        · obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupT₀ w hwT₀
          exact ⟨a, b, hwa, hwb, hab, ha.imp (mem_union_left _) id, hb.imp (mem_union_left _) id⟩
      · obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupP₁ w h2
        exact ⟨a, b, hwa, hwb, hab,
          Or.inl (ha.elim (mem_union_right _) (mem_union_left _)),
          Or.inl (hb.elim (mem_union_right _) (mem_union_left _))⟩
    · intro w hw
      rcases mem_union.mp hw with h1 | h2
      · obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupT₁ w h1
        exact ⟨a, b, hwa, hwb, hab,
          ha.imp (fun h => mem_union_left _ (mem_insert_of_mem h)) id,
          hb.imp (fun h => mem_union_left _ (mem_insert_of_mem h)) id⟩
      · obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupQ₁ w h2
        exact ⟨a, b, hwa, hwb, hab,
          Or.inl (ha.elim (mem_union_right _) (fun h => h.elim
            (fun h0 => mem_union_left _ (mem_insert_of_mem h0))
            (fun hr => hr ▸ mem_union_left _ (mem_insert_self ..)))),
          Or.inl (hb.elim (mem_union_right _) (fun h => h.elim
            (fun h0 => mem_union_left _ (mem_insert_of_mem h0))
            (fun hr => hr ▸ mem_union_left _ (mem_insert_self ..))))⟩

 



theorem split_EarPinCap_ear_doubling_one_from_two_or_free {e r₁ r₂ v : α}
    (he : e ∉ core G) (hv : v ∈ core G) (hvr₁ : v ≠ r₁) (hvr₂ : v ≠ r₂)
    (her₁ : G.Adj e r₁) (her₂ : G.Adj e r₂) (hr₁₂ : r₁ ≠ r₂)
    (heN : G.neighborFinset e = {r₁, r₂})
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    {C₀ T₀ C₁ : Finset α}
    (hC₀T₀ : C₀ ⊆ T₀)
    (hT₀sub : T₀ ⊆ (core G).erase v) (hC₁sub : C₁ ⊆ (core G).erase v)
    (hTdisj : Disjoint T₀ C₁) (hr₁T₀ : r₁ ∈ T₀)
    (hr₂W : r₂ ∈ (core G).erase v) (hr₂T₀ : r₂ ∉ T₀) (hr₂C₁ : r₂ ∉ C₁)
    (hvT₀ : 2 ≤ (T₀.filter (G.Adj v)).card) (hvC₁ : 2 ≤ (C₁.filter (G.Adj v)).card)
    (hsupT₀ : ∀ w ∈ T₀, ∃ a b, G.Adj w a ∧ G.Adj w b ∧ a ≠ b ∧
      (a ∈ C₁ ∨ a ∉ core G) ∧ (b ∈ C₁ ∨ b ∉ core G))
    (hsupC₁ : ∀ w ∈ C₁, ∃ a b, G.Adj w a ∧ G.Adj w b ∧ a ≠ b ∧
      (a ∈ T₀ ∨ a ∉ core G) ∧ (b ∈ T₀ ∨ b ∉ core G))
    (hchord : ∀ {a b c d : α}, a ∈ C₀ → b ∈ C₀ → c ∈ C₀ → d ∈ C₀ →
      G.Adj a b → G.Adj c d → ({a, b} : Finset α) = {c, d})
    (hcond : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj r₂ e') ∨
      (∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧
        u₁ ∉ T₀ ∪ C₁ ∧ u₂ ∉ T₀ ∪ C₁ ∧ G.Adj r₂ u₁ ∧ G.Adj r₂ u₂ ∧ G.Adj u₁ u₂) ∨
      2 ≤ ((coreTri G r₂).filter (fun t => v ∉ t ∧ ∀ a ∈ t, a ≠ r₂ → a ∉ T₀ \ C₀)).card) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
  let W := (core G).erase v
  
  have do_direct (w : α) (hr₂w : G.Adj r₂ w) (hw_ne : w ≠ e) (hw_ok : w ∈ C₁ ∨ w ∉ core G) :
      ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
    refine ear_doubling_PQ G he hv hvr₁ hvr₂ her₁ her₂ hr₁₂ heN hnopiv
      (insert_subset hr₂W hT₀sub) hC₁sub (disjoint_insert_left.mpr ⟨hr₂C₁, hTdisj⟩)
      (mem_insert_of_mem hr₁T₀) (mem_insert_self ..)
      (hvT₀.trans (card_le_card fun z hz => by
        obtain ⟨hz0, hvz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_insert_of_mem hz0, hvz⟩)) hvC₁ ?_ ?_
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz0
      · exact ⟨e, w, her₂.symm, hr₂w, hw_ne.symm, Or.inr he, hw_ok⟩
      · exact hsupT₀ z hz0
    · intro z hz
      obtain ⟨a, b, hza, hzb, hab, ha, hb⟩ := hsupC₁ z hz
      exact ⟨a, b, hza, hzb, hab, ha.imp mem_insert_of_mem id, hb.imp mem_insert_of_mem id⟩
  
  by_cases hsee1 : ∃ w ∈ C₁, G.Adj r₂ w
  · obtain ⟨w, hwC₁, hr₂w⟩ := hsee1
    exact do_direct w hr₂w (fun h => he (h ▸ mem_of_mem_erase (hC₁sub hwC₁))) (Or.inl hwC₁)
  push Not at hsee1
  rcases hcond with ⟨e', he', he'ne, hr₂e'⟩ | ⟨u₁, u₂, hu₁W, hu₂W, hu₁T, hu₂T, hr₂u₁, hr₂u₂, hu₁₂⟩ | h2tri
  · exact do_direct e' hr₂e' he'ne (Or.inr he')
  · exact split_EarPinCap_ear_doubling_one_free_tri G he hv hvr₁ hvr₂ her₁ her₂ hr₁₂ heN hnopiv
      hT₀sub hC₁sub hTdisj hr₁T₀ hr₂W hr₂T₀ hr₂C₁ hvT₀ hvC₁ hsupT₀ hsupC₁
      hu₁W hu₂W hu₁T hu₂T hr₂u₁ hr₂u₂ hu₁₂
  · 
    
    let S := (coreTri G r₂).filter (fun t => v ∉ t ∧ ∀ a ∈ t, a ≠ r₂ → a ∉ T₀ \ C₀)
    obtain ⟨t₁, ht₁S, t₂, ht₂S, ht₁₂⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) h2tri)
    
    have extract_tri (t : Finset α) (htS : t ∈ S) :
        ∃ a b, t = {r₂, a, b} ∧ a ∈ W ∧ b ∈ W ∧ a ≠ b ∧ a ≠ r₂ ∧ b ≠ r₂ ∧
          a ∉ C₁ ∧ b ∉ C₁ ∧ a ∉ T₀ \ C₀ ∧ b ∉ T₀ \ C₀ ∧ G.Adj r₂ a ∧ G.Adj r₂ b ∧ G.Adj a b := by
      obtain ⟨ht_tri, hvt, hnot_diff⟩ := mem_filter.mp htS
      obtain ⟨ht_th, hsubc⟩ := mem_filter.mp ht_tri
      obtain ⟨ht_cl3, hr₂t⟩ := mem_filter.mp ht_th
      obtain ⟨ht_cl, hcard3⟩ := G.mem_cliqueFinset_iff.mp ht_cl3
      have hcard2 : (t.erase r₂).card = 2 := by rw [card_erase_of_mem hr₂t, hcard3]
      obtain ⟨a, b, hab_ne, her_eq⟩ := card_eq_two.mp hcard2
      have ha_er : a ∈ t.erase r₂ := by rw [her_eq]; simp
      have hb_er : b ∈ t.erase r₂ := by rw [her_eq]; simp
      have hat : a ∈ t := mem_of_mem_erase ha_er
      have hbt : b ∈ t := mem_of_mem_erase hb_er
      have har₂ : a ≠ r₂ := ne_of_mem_erase ha_er
      have hbr₂ : b ≠ r₂ := ne_of_mem_erase hb_er
      have ht_eq : t = {r₂, a, b} := by rw [← insert_erase hr₂t, her_eq]
      have hr₂a : G.Adj r₂ a := ht_cl hr₂t hat har₂.symm
      have hr₂b : G.Adj r₂ b := ht_cl hr₂t hbt hbr₂.symm
      have hab : G.Adj a b := ht_cl hat hbt hab_ne
      have haW : a ∈ W := mem_erase.mpr ⟨fun h => hvt (h ▸ hat), hsubc hat⟩
      have hbW : b ∈ W := mem_erase.mpr ⟨fun h => hvt (h ▸ hbt), hsubc hbt⟩
      exact ⟨a, b, ht_eq, haW, hbW, hab_ne, har₂, hbr₂,
        fun h => hsee1 a h hr₂a, fun h => hsee1 b h hr₂b,
        hnot_diff a hat har₂, hnot_diff b hbt hbr₂, hr₂a, hr₂b, hab⟩
    obtain ⟨a₁, b₁, ht₁_eq, ha₁W, hb₁W, hab₁_ne, ha₁r₂, hb₁r₂, ha₁C₁, hb₁C₁, ha₁d, hb₁d, hr₂a₁, hr₂b₁, ha₁b₁⟩ :=
      extract_tri t₁ ht₁S
    obtain ⟨a₂, b₂, ht₂_eq, ha₂W, hb₂W, hab₂_ne, ha₂r₂, hb₂r₂, ha₂C₁, hb₂C₁, ha₂d, hb₂d, hr₂a₂, hr₂b₂, ha₂b₂⟩ :=
      extract_tri t₂ ht₂S
    
    have close_good (a b : α) (haW : a ∈ W) (hbW : b ∈ W) (haC₁ : a ∉ C₁) (hbC₁ : b ∉ C₁)
        (had : a ∉ T₀ \ C₀) (hbd : b ∉ T₀ \ C₀) (hr₂a : G.Adj r₂ a) (hr₂b : G.Adj r₂ b) (hab : G.Adj a b)
        (hnotboth : ¬ (a ∈ C₀ ∧ b ∈ C₀)) :
        ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
      have do_one_in (u w : α) (huW : u ∈ W) (huC₁ : u ∉ C₁) (huT₀ : u ∉ T₀) (hwC₀ : w ∈ C₀)
          (hr₂u : G.Adj r₂ u) (huw : G.Adj u w) :
          ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
        have hwT₀ : w ∈ T₀ := hC₀T₀ hwC₀
        have hur₂ : u ≠ r₂ := hr₂u.ne.symm
        have hr₂w_ne : r₂ ≠ w := fun h => hr₂T₀ (h ▸ hwT₀)
        refine ear_doubling_PQ G he hv hvr₁ hvr₂ her₁ her₂ hr₁₂ heN hnopiv
          (insert_subset hr₂W hT₀sub) (insert_subset huW hC₁sub) ?_
          (mem_insert_of_mem hr₁T₀) (mem_insert_self ..)
          (hvT₀.trans (card_le_card fun z hz => by
            obtain ⟨hz0, hvz⟩ := mem_filter.mp hz
            exact mem_filter.mpr ⟨mem_insert_of_mem hz0, hvz⟩))
          (hvC₁.trans (card_le_card fun z hz => by
            obtain ⟨hz1, hvz⟩ := mem_filter.mp hz
            exact mem_filter.mpr ⟨mem_insert_of_mem hz1, hvz⟩)) ?_ ?_
        · rw [Finset.disjoint_left]; intro z hzP hzQ
          rcases mem_insert.mp hzP with rfl | hz0 <;> rcases mem_insert.mp hzQ with rfl | hz1
          · exact hur₂ rfl
          · exact hr₂C₁ hz1
          · exact huT₀ hz0
          · exact Finset.disjoint_left.mp hTdisj hz0 hz1
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz0
          · exact ⟨e, u, her₂.symm, hr₂u, fun h => he (h ▸ mem_of_mem_erase huW),
              Or.inr he, Or.inl (mem_insert_self ..)⟩
          · obtain ⟨p, q, hzp, hzq, hpq, hp, hq⟩ := hsupT₀ z hz0
            exact ⟨p, q, hzp, hzq, hpq, hp.imp mem_insert_of_mem id, hq.imp mem_insert_of_mem id⟩
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz1
          · exact ⟨r₂, w, hr₂u.symm, huw, hr₂w_ne,
              Or.inl (mem_insert_self ..), Or.inl (mem_insert_of_mem hwT₀)⟩
          · obtain ⟨p, q, hzp, hzq, hpq, hp, hq⟩ := hsupC₁ z hz1
            exact ⟨p, q, hzp, hzq, hpq, hp.imp mem_insert_of_mem id, hq.imp mem_insert_of_mem id⟩
      by_cases haC₀ : a ∈ C₀
      · have hb_nC₀ : b ∉ C₀ := fun h => hnotboth ⟨haC₀, h⟩
        have hb_nT₀ : b ∉ T₀ := fun h => hbd (mem_sdiff.mpr ⟨h, hb_nC₀⟩)
        exact do_one_in b a hbW hbC₁ hb_nT₀ haC₀ hr₂b hab.symm
      · have ha_nT₀ : a ∉ T₀ := fun h => had (mem_sdiff.mpr ⟨h, haC₀⟩)
        by_cases hbC₀ : b ∈ C₀
        · exact do_one_in a b haW haC₁ ha_nT₀ hbC₀ hr₂a hab
        · have hb_nT₀ : b ∉ T₀ := fun h => hbd (mem_sdiff.mpr ⟨h, hbC₀⟩)
          exact split_EarPinCap_ear_doubling_one_free_tri G he hv hvr₁ hvr₂ her₁ her₂ hr₁₂ heN hnopiv
            hT₀sub hC₁sub hTdisj hr₁T₀ hr₂W hr₂T₀ hr₂C₁ hvT₀ hvC₁ hsupT₀ hsupC₁
            haW hbW (by simp [ha_nT₀, haC₁]) (by simp [hb_nT₀, hbC₁]) hr₂a hr₂b hab
    by_cases hboth1 : a₁ ∈ C₀ ∧ b₁ ∈ C₀
    · have hnot2 : ¬ (a₂ ∈ C₀ ∧ b₂ ∈ C₀) := fun hboth2 => by
        have heq_pair := hchord hboth1.1 hboth1.2 hboth2.1 hboth2.2 ha₁b₁ ha₂b₂
        apply ht₁₂
        rw [ht₁_eq, ht₂_eq, heq_pair]
      exact close_good a₂ b₂ ha₂W hb₂W ha₂C₁ hb₂C₁ ha₂d hb₂d hr₂a₂ hr₂b₂ ha₂b₂ hnot2
    · exact close_good a₁ b₁ ha₁W hb₁W ha₁C₁ hb₁C₁ ha₁d hb₁d hr₂a₁ hr₂b₁ ha₁b₁ hboth1

 


theorem split_EarPinCap_ear_doubling_disjoint_endpoints {e x y v : α}
    (he : e ∉ core G) (hv : v ∈ core G) (hvx : v ≠ x) (hvy : v ≠ y)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : G.Adj x y)
    (heN : G.neighborFinset e = {x, y})
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hq0 : (coreNeighbors G x ∩ coreNeighbors G y).card = 0)
    {C₀ C₁ : Finset α}
    (hC₀sub : C₀ ⊆ (core G).erase v) (hC₁sub : C₁ ⊆ (core G).erase v)
    (hCdisj : Disjoint C₀ C₁)
    (hxW : x ∈ (core G).erase v) (hyW : y ∈ (core G).erase v)
    (hx_notC : x ∉ C₀ ∪ C₁) (hy_notC : y ∉ C₀ ∪ C₁)
    (hx_miss : ∀ z ∈ C₀ ∪ C₁, ¬ G.Adj x z) (hy_miss : ∀ z ∈ C₀ ∪ C₁, ¬ G.Adj y z)
    (hvC₀ : 2 ≤ (C₀.filter (G.Adj v)).card) (hvC₁ : 2 ≤ (C₁.filter (G.Adj v)).card)
    (hsupC₀ : ∀ w ∈ C₀, ∃ a ∈ C₁, ∃ b ∈ C₁, a ≠ b ∧ G.Adj w a ∧ G.Adj w b)
    (hsupC₁ : ∀ w ∈ C₁, ∃ a ∈ C₀, ∃ b ∈ C₀, a ≠ b ∧ G.Adj w a ∧ G.Adj w b)
    (hxs : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj x e') ∨
      ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj x u₁ ∧ G.Adj x u₂ ∧ G.Adj u₁ u₂)
    (hys : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj y e') ∨
      ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj y u₁ ∧ G.Adj y u₂ ∧ G.Adj u₁ u₂) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
  classical
  let W := (core G).erase v
  let V := C₀ ∪ C₁
  let W' := W \ V
  
  by_cases heven_xy : ∃ R : G.Walk x y, R.IsPath ∧ Even R.length ∧ 2 ≤ R.length ∧ ∀ z ∈ R.support, z ∈ W'
  · obtain ⟨R, hRp, hReven, hR2, hRsub⟩ := heven_xy
    obtain ⟨hP₁sub, hQ₁sub, hPQ₁, hmem, hint⟩ := path_alt_color G R hRp hRsub true
    set P₁ := ((range (R.length + 1)).filter (fun i => decide (i % 2 = 0) = true)).image R.getVert
    set Q₁ := ((range (R.length + 1)).filter (fun i => decide (i % 2 = 0) = !true)).image R.getVert
    let P₀ := C₀ ∪ P₁
    let Q₀ := C₁ ∪ Q₁
    have hP₀sub : P₀ ⊆ W := union_subset hC₀sub (hP₁sub.trans sdiff_subset)
    have hQ₀sub : Q₀ ⊆ W := union_subset hC₁sub (hQ₁sub.trans sdiff_subset)
    have hPQ₀ : Disjoint P₀ Q₀ := by
      rw [Finset.disjoint_left]; intro z hzP hzQ
      rcases mem_union.mp hzP with h1 | h2 <;> rcases mem_union.mp hzQ with h3 | h4
      · exact Finset.disjoint_left.mp hCdisj h1 h3
      · exact (mem_sdiff.mp (hQ₁sub h4)).2 (mem_union_left _ h1)
      · exact (mem_sdiff.mp (hP₁sub h2)).2 (mem_union_right _ h3)
      · exact Finset.disjoint_left.mp hPQ₁ h2 h4
    have hxP₁ : x ∈ P₁ := by
      have := (hmem 0 (Nat.zero_le _)).1 (by decide)
      rwa [R.getVert_zero] at this
    have hyP₁ : y ∈ P₁ := by
      have := (hmem R.length le_rfl).1 (by rw [Nat.even_iff] at hReven; simp [hReven])
      rwa [R.getVert_length] at this
    have hvP₀ : 2 ≤ (P₀.filter (G.Adj v)).card :=
      hvC₀.trans (card_le_card fun z hz => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hz; exact mem_filter.mpr ⟨mem_union_left _ h1, h2⟩)
    have hvQ₀ : 2 ≤ (Q₀.filter (G.Adj v)).card :=
      hvC₁.trans (card_le_card fun z hz => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hz; exact mem_filter.mpr ⟨mem_union_left _ h1, h2⟩)
    refine ear_doubling_PQ G he hv hvx hvy hex hey hxy.ne heN hnopiv
      hP₀sub hQ₀sub hPQ₀ (mem_union_right _ hxP₁) (mem_union_right _ hyP₁) hvP₀ hvQ₀ ?_ ?_
    · intro z hz
      rcases mem_union.mp hz with hzC | hzP₁
      · obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := hsupC₀ z hzC
        exact ⟨a, b, hza, hzb, hab, Or.inl (mem_union_left _ ha), Or.inl (mem_union_left _ hb)⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hzP₁
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        by_cases h0 : i = 0
        · subst i
          have h1Q : R.getVert 1 ∈ Q₁ := (hmem 1 (by omega)).2 (by decide)
          exact ⟨e, R.getVert 1, by rw [R.getVert_zero]; exact hex.symm,
            R.adj_getVert_succ (i := 0) (by omega),
            fun h => he (h ▸ mem_of_mem_erase (sdiff_subset (hQ₁sub h1Q))),
            Or.inr he, Or.inl (mem_union_right _ h1Q)⟩
        · by_cases hL : i = R.length
          · subst i
            have hprev := (R.adj_getVert_succ (i := R.length - 1) (by omega)).symm
            rw [show R.length - 1 + 1 = R.length by omega] at hprev
            have hpm : R.getVert (R.length - 1) ∈ Q₁ :=
              (hmem (R.length - 1) (by omega)).2 (by rw [Nat.even_iff] at hReven; simp [show (R.length - 1) % 2 ≠ 0 by omega])
            exact ⟨e, R.getVert (R.length - 1), by rw [R.getVert_length]; exact hey.symm, hprev,
              fun h => he (h ▸ mem_of_mem_erase (sdiff_subset (hQ₁sub hpm))),
              Or.inr he, Or.inl (mem_union_right _ hpm)⟩
          · obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := (hint i (by omega) (by omega)).1 hip
            exact ⟨a, b, hza, hzb, hab, Or.inl (mem_union_right _ ha), Or.inl (mem_union_right _ hb)⟩
    · intro z hz
      rcases mem_union.mp hz with hzC | hzQ₁
      · obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := hsupC₁ z hzC
        exact ⟨a, b, hza, hzb, hab, Or.inl (mem_union_left _ ha), Or.inl (mem_union_left _ hb)⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hzQ₁
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        have h0 : 0 < i := by
          by_contra! h
          have hi0 : i = 0 := by omega
          rw [hi0] at hip; simp at hip
        have hL : i < R.length := by
          by_contra! h
          have hiL' : i = R.length := by omega
          rw [hiL'] at hip; rw [Nat.even_iff] at hReven; simp [hReven] at hip
        obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := (hint i h0 hL).2 hip
        exact ⟨a, b, hza, hzb, hab, Or.inl (mem_union_right _ ha), Or.inl (mem_union_right _ hb)⟩
  
  let U := W' \ {x, y}
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun z hzU hzV =>
    (mem_sdiff.mp (mem_sdiff.mp hzU).1).2 hzV
  have hUC₀ : Disjoint U C₀ := Finset.disjoint_of_subset_right subset_union_left hUV
  have hUC₁ : Disjoint U C₁ := Finset.disjoint_of_subset_right subset_union_right hUV
  
  have no_touch_other : ∀ {r other u₁ u₂ : α}, ({r, other} : Finset α) = {x, y} → r ≠ other →
      u₁ ∈ U → u₂ ∈ U → G.Adj r u₁ → G.Adj r u₂ → G.Adj u₁ u₂ →
      ∀ a ∈ compIn G U u₁, ¬ G.Adj a other := by
    intro r other u₁ u₂ hpair hne hu₁U hu₂U hru₁ hru₂ hu₁₂
    set B := compIn G U u₁
    have hu₁B : u₁ ∈ B := self_mem_compIn G hu₁U
    have hu₂B : u₂ ∈ B := compIn_closed G hu₁B hu₂U hu₁₂
    intro a haB ha_oth
    have hex_len : ∃ L : ℕ, ∃ s t : α, (s = u₁ ∨ s = u₂) ∧ ∃ P : G.Walk s t,
        P.IsPath ∧ P.length = L ∧ (∀ z ∈ P.support, z ∈ B) ∧ G.Adj t other := by
      obtain ⟨_, W₀, hW₀⟩ := (mem_compIn_iff G).mp haB
      refine ⟨W₀.toPath.val.length, u₁, a, Or.inl rfl, W₀.toPath.val, W₀.toPath.property, rfl, fun z hz => ?_, ha_oth⟩
      have hzW := Walk.support_toPath_subset_support W₀ hz
      exact (mem_compIn_iff G).mpr ⟨hW₀ z hzW, W₀.takeUntil z hzW,
        fun w hw => hW₀ w (Walk.support_takeUntil_subset_support W₀ hzW hw)⟩
    let L := Nat.find hex_len
    obtain ⟨s, t, hs, P, hPp, hPlen, hPsub, ht_oth⟩ := Nat.find_spec hex_len
    have hPmin : ∀ {s' t' : α}, (s' = u₁ ∨ s' = u₂) → ∀ (P' : G.Walk s' t'),
        P'.IsPath → (∀ z ∈ P'.support, z ∈ B) → G.Adj t' other → L ≤ P'.length :=
      fun {s' t'} hs' P' hP'p hsub' hto => Nat.find_min' hex_len ⟨s', t', hs', P', hP'p, rfl, hsub', hto⟩
    let s' := if s = u₁ then u₂ else u₁
    have hs'_or : s' = u₁ ∨ s' = u₂ := by dsimp [s']; split_ifs <;> simp
    have hs'_ne : s' ≠ s := by
      dsimp [s']; rcases hs with rfl | rfl
      · simp [hu₁₂.ne.symm]
      · simp [hu₁₂.ne, hu₁₂.ne.symm]
    have hs's : G.Adj s' s := by
      dsimp [s']; rcases hs with rfl | rfl
      · simp [hu₁₂.symm]
      · simp [hu₁₂.ne.symm, hu₁₂]
    have hrs : G.Adj r s := hs.elim (fun e => e ▸ hru₁) (fun e => e ▸ hru₂)
    have hrs' : G.Adj r s' := by dsimp [s']; split_ifs; exact hru₂; exact hru₁
    have hs'B : s' ∈ B := hs'_or.elim (fun e => e ▸ hu₁B) (fun e => e ▸ hu₂B)
    have hs'_notP : s' ∉ P.support := by
      intro hm
      let Q := P.dropUntil s' hm
      have hspec := congrArg Walk.length (P.take_spec hm)
      rw [Walk.length_append] at hspec
      have htake_pos : 0 < (P.takeUntil s' hm).length := by
        by_contra! h0
        exact hs'_ne (Walk.eq_of_length_eq_zero (show (P.takeUntil s' hm).length = 0 by omega)).symm
      have hminQ := hPmin hs'_or Q (hPp.dropUntil hm)
        (fun z hz => hPsub z (Walk.support_dropUntil_subset_support P hm hz)) ht_oth
      change L ≤ (P.dropUntil s' hm).length at hminQ
      omega
    
    have hr_notU : r ∉ U := fun hm => (mem_sdiff.mp hm).2 (hpair ▸ by simp)
    have hoth_notU : other ∉ U := fun hm => (mem_sdiff.mp hm).2 (hpair ▸ by simp)
    have build_ev : ∃ Q : G.Walk r other, Q.IsPath ∧ Even Q.length ∧ 2 ≤ Q.length ∧ ∀ z ∈ Q.support, z ∈ W' := by
      have make_from : ∀ {s₀ : α} (R₀ : G.Walk s₀ t), R₀.IsPath → G.Adj r s₀ →
          (∀ z ∈ R₀.support, z ∈ B) → Even (R₀.length + 2) →
          ∃ Q : G.Walk r other, Q.IsPath ∧ Even Q.length ∧ 2 ≤ Q.length ∧ ∀ z ∈ Q.support, z ∈ W' := by
        intro s₀ R₀ hR₀p hrs₀ hR₀sub hEv
        have hoth_notR : other ∉ R₀.support := fun hm => hoth_notU (compIn_subset G (hR₀sub _ hm))
        have hr_notR : r ∉ R₀.support := fun hm => hr_notU (compIn_subset G (hR₀sub _ hm))
        let R1 := R₀.concat ht_oth
        have hR1p : R1.IsPath := hR₀p.concat hoth_notR ht_oth
        have hr_notR1 : r ∉ R1.support := by
          rw [Walk.support_concat, List.mem_append, List.mem_singleton]
          exact fun h => h.elim hr_notR hne
        let Q := Walk.cons hrs₀ R1
        refine ⟨Q, (Walk.cons_isPath_iff hrs₀ R1).mpr ⟨hR1p, hr_notR1⟩, ?_, ?_, ?_⟩
        · simp only [Q, R1, Walk.length_cons, Walk.length_concat]; exact hEv
        · simp only [Q, R1, Walk.length_cons, Walk.length_concat]; omega
        · intro z hz
          simp only [Q, R1, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
          have hrW' : r ∈ W' := by
            have hrm : r ∈ ({x, y} : Finset α) := hpair ▸ by simp
            simp only [mem_insert, mem_singleton] at hrm
            rcases hrm with rfl | rfl
            · exact mem_sdiff.mpr ⟨hxW, hx_notC⟩
            · exact mem_sdiff.mpr ⟨hyW, hy_notC⟩
          have hothW' : other ∈ W' := by
            have hom : other ∈ ({x, y} : Finset α) := hpair ▸ by simp
            simp only [mem_insert, mem_singleton] at hom
            rcases hom with rfl | rfl
            · exact mem_sdiff.mpr ⟨hxW, hx_notC⟩
            · exact mem_sdiff.mpr ⟨hyW, hy_notC⟩
          rcases hz with rfl | (hzR | rfl)
          · exact hrW'
          · exact (mem_sdiff.mp (compIn_subset G (hR₀sub z hzR))).1
          · exact hothW'
      by_cases hpar : Even P.length
      · exact make_from P hPp hrs hPsub (by rw [Nat.even_iff] at hpar ⊢; omega)
      · exact make_from (.cons hs's P) ((Walk.cons_isPath_iff hs's P).mpr ⟨hPp, hs'_notP⟩) hrs'
          (fun z hz => by simp only [Walk.support_cons, List.mem_cons] at hz; exact hz.elim (fun e => e ▸ hs'B) (hPsub z))
          (by rw [Walk.length_cons, Nat.even_iff]; rw [Nat.even_iff] at hpar; omega)
    obtain ⟨Q, hQp, hQev, hQ2, hQsub⟩ := build_ev
    have hrm : r ∈ ({x, y} : Finset α) := hpair ▸ by simp
    simp only [mem_insert, mem_singleton] at hrm
    rcases hrm with hrx | hry
    · subst r
      have hoth_y : other = y := by
        have hom : other ∈ ({x, y} : Finset α) := hpair ▸ by simp
        simp only [mem_insert, mem_singleton] at hom
        exact hom.resolve_left hne.symm
      subst other
      exact heven_xy ⟨Q, hQp, hQev, hQ2, hQsub⟩
    · subst r
      have hoth_x : other = x := by
        have hom : other ∈ ({x, y} : Finset α) := hpair ▸ by simp
        simp only [mem_insert, mem_singleton] at hom
        exact hom.resolve_right hne.symm
      subst other
      exact heven_xy ⟨Q.reverse, hQp.reverse, by rwa [Walk.length_reverse], by rwa [Walk.length_reverse],
        fun z hz => hQsub z (by simpa [Walk.support_reverse] using hz)⟩
  
  
  have classify (r other : α) (hpair : ({r, other} : Finset α) = {x, y}) (hne : r ≠ other)
      (hrmiss : ∀ z ∈ V, ¬ G.Adj r z) (hr_notC : r ∉ V)
      (hrs : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj r e') ∨
        ∃ u₁ u₂, u₁ ∈ W ∧ u₂ ∈ W ∧ G.Adj r u₁ ∧ G.Adj r u₂ ∧ G.Adj u₁ u₂) :
      ∃ (P₁ Q₁ B : Finset α), P₁ ⊆ B ∧ Q₁ ⊆ B ∧ B ⊆ U ∧ Disjoint P₁ Q₁ ∧
        (B = ∅ ∨ ∃ u ∈ U, B = compIn G U u ∧ G.Adj r u) ∧
        (∀ a ∈ B, ¬ G.Adj a other) ∧
        (∀ a ∈ B, ∀ b ∈ U, G.Adj a b → b ∈ B) ∧
        (∀ z ∈ P₁, ∃ a b, G.Adj z a ∧ G.Adj z b ∧ a ≠ b ∧
          (a ∈ Q₁ ∨ a ∈ C₁) ∧ (b ∈ Q₁ ∨ b ∈ C₁)) ∧
        (∀ z ∈ Q₁, ∃ a b, G.Adj z a ∧ G.Adj z b ∧ a ≠ b ∧
          (a ∈ P₁ ∨ a ∈ C₀ ∨ a = r) ∧ (b ∈ P₁ ∨ b ∈ C₀ ∨ b = r)) ∧
        ((∃ e' ∉ core G, e' ≠ e ∧ G.Adj r e') ∨
         (∃ s ∈ Q₁, G.Adj r s) ∨
         (P₁ = ∅ ∧ Q₁ = ∅ ∧ (∃ u ∈ B, G.Adj r u) ∧ ∀ a ∈ B, ∀ t ∈ V, ¬ G.Adj a t)) := by
    rcases hrs with hex_e | ⟨u₁, u₂, hu₁W, hu₂W, hru₁, hru₂, hu₁₂⟩
    · exact ⟨∅, ∅, ∅, empty_subset _, empty_subset _, empty_subset _, disjoint_empty_left _,
        Or.inl rfl, by simp, by simp, by simp, by simp, Or.inl hex_e⟩
    · 
      have hu_not_oth : u₁ ≠ other ∧ u₂ ≠ other := by
        have hcommon (u : α) (huW : u ∈ W) (hru : G.Adj r u) (hot : G.Adj other u) : False := by
          have hmem : u ∈ coreNeighbors G x ∩ coreNeighbors G y := by
            have huc : u ∈ core G := mem_of_mem_erase huW
            have hrm : r ∈ ({x, y} : Finset α) := hpair ▸ by simp
            simp only [mem_insert, mem_singleton] at hrm
            rcases hrm with rfl | rfl
            · have hyo : other = y := by
                have := hpair ▸ (show other ∈ ({r, other} : Finset α) by simp)
                simp only [mem_insert, mem_singleton] at this
                exact this.resolve_left hne.symm
              subst other; exact mem_inter.mpr ⟨mem_filter.mpr ⟨huc, hru⟩, mem_filter.mpr ⟨huc, hot⟩⟩
            · have hxo : other = x := by
                have := hpair ▸ (show other ∈ ({r, other} : Finset α) by simp)
                simp only [mem_insert, mem_singleton] at this
                exact this.resolve_right hne.symm
              subst other; exact mem_inter.mpr ⟨mem_filter.mpr ⟨huc, hot⟩, mem_filter.mpr ⟨huc, hru⟩⟩
          have := card_pos.mpr ⟨u, hmem⟩; omega
        exact ⟨fun h => hcommon u₂ hu₂W hru₂ (h ▸ hu₁₂), fun h => hcommon u₁ hu₁W hru₁ (h ▸ hu₁₂.symm)⟩
      have hu₁U : u₁ ∈ U := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu₁W, fun h => hrmiss u₁ h hru₁⟩,
        fun h => by rw [← hpair] at h; simp only [mem_insert, mem_singleton] at h; exact h.elim hru₁.ne.symm hu_not_oth.1⟩
      have hu₂U : u₂ ∈ U := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu₂W, fun h => hrmiss u₂ h hru₂⟩,
        fun h => by rw [← hpair] at h; simp only [mem_insert, mem_singleton] at h; exact h.elim hru₂.ne.symm hu_not_oth.2⟩
      set B := compIn G U u₁
      have hBU : B ⊆ U := compIn_subset G
      have hB_no_oth : ∀ a ∈ B, ¬ G.Adj a other := no_touch_other hpair hne hu₁U hu₂U hru₁ hru₂ hu₁₂
      have hB_cl : ∀ a ∈ B, ∀ b ∈ U, G.Adj a b → b ∈ B := fun a ha b hb hab => compIn_closed G ha hb hab
      have hrU : r ∉ U := fun hm => (mem_sdiff.mp hm).2 (hpair ▸ by simp)
      have hrC₀ : r ∉ C₀ := fun hm => hr_notC (mem_union_left _ hm)
      rcases pin_from_free_tri G hUC₀ hUC₁ hrU hrC₀ hu₁U hu₂U hru₁ hru₂ hu₁₂ with
        hnoV | ⟨P₁, Q₁, hP₁B, hQ₁B, hPQ₁, hsQ₁, hsupP₁, hsupQ₁⟩
      · exact ⟨∅, ∅, B, empty_subset _, empty_subset _, hBU, disjoint_empty_left _,
          Or.inr ⟨u₁, hu₁U, rfl, hru₁⟩, hB_no_oth, hB_cl,
          by simp, by simp, Or.inr (Or.inr ⟨rfl, rfl, ⟨u₁, self_mem_compIn G hu₁U, hru₁⟩, hnoV⟩)⟩
      · exact ⟨P₁, Q₁, B, hP₁B, hQ₁B, hBU, hPQ₁, Or.inr ⟨u₁, hu₁U, rfl, hru₁⟩, hB_no_oth, hB_cl,
          hsupP₁, hsupQ₁, Or.inr (Or.inl hsQ₁)⟩
  obtain ⟨Px, Qx, Bx, hPxB, hQxB, hBxU, hPQx, hBx_sh, hBx_ny, hBx_cl, hsupPx, hsupQx, hwx⟩ :=
    classify x y rfl hxy.ne hx_miss hx_notC hxs
  obtain ⟨Py, Qy, By, hPyB, hQyB, hByU, hPQy, hBy_sh, hBy_nx, hBy_cl, hsupPy, hsupQy, hwy⟩ :=
    classify y x (pair_comm y x) hxy.ne.symm hy_miss hy_notC hys
  
  have hBxBy_disj : Disjoint Bx By := by
    rw [Finset.disjoint_left]; intro z hzBx hzBy
    rcases hBx_sh with rfl | ⟨ux, huxU, rfl, _⟩
    · simp at hzBx
    rcases hBy_sh with rfl | ⟨uy, huyU, rfl, hyuy⟩
    · simp at hzBy
    have heq1 := compIn_eq_of_mem G hzBx
    have heq2 := compIn_eq_of_mem G hzBy
    have huy_in : uy ∈ compIn G U ux := by
      rw [← heq1, heq2]; exact self_mem_compIn G huyU
    exact hBx_ny uy huy_in hyuy.symm
  
  let P₀ := C₀ ∪ {x, y} ∪ Px ∪ Py
  let Q₀ := C₁ ∪ Qx ∪ Qy
  have hU_sub_W : U ⊆ W := sdiff_subset.trans sdiff_subset
  have hP₀sub : P₀ ⊆ W :=
    union_subset (union_subset (union_subset hC₀sub (insert_subset hxW (singleton_subset_iff.mpr hyW)))
      (hPxB.trans (hBxU.trans hU_sub_W))) (hPyB.trans (hByU.trans hU_sub_W))
  have hQ₀sub : Q₀ ⊆ W :=
    union_subset (union_subset hC₁sub (hQxB.trans (hBxU.trans hU_sub_W)))
      (hQyB.trans (hByU.trans hU_sub_W))
  have hPQ₀ : Disjoint P₀ Q₀ := by
    rw [Finset.disjoint_left]; intro z hzP hzQ
    simp only [P₀, Q₀, mem_union] at hzP hzQ
    rcases hzQ with (hzC₁ | hzQx) | hzQy
    · rcases hzP with ((hzC₀ | hzxy) | hzPx) | hzPy
      · exact Finset.disjoint_left.mp hCdisj hzC₀ hzC₁
      · simp only [mem_insert, mem_singleton] at hzxy
        exact hzxy.elim (fun e => hx_notC (mem_union_right _ (e ▸ hzC₁)))
          (fun e => hy_notC (mem_union_right _ (e ▸ hzC₁)))
      · exact Finset.disjoint_left.mp hUC₁ (hBxU (hPxB hzPx)) hzC₁
      · exact Finset.disjoint_left.mp hUC₁ (hByU (hPyB hzPy)) hzC₁
    · have hzU := hBxU (hQxB hzQx)
      rcases hzP with ((hzC₀ | hzxy) | hzPx) | hzPy
      · exact Finset.disjoint_left.mp hUC₀ hzU hzC₀
      · exact (mem_sdiff.mp hzU).2 hzxy
      · exact Finset.disjoint_left.mp hPQx hzPx hzQx
      · exact Finset.disjoint_left.mp hBxBy_disj (hQxB hzQx) (hPyB hzPy)
    · have hzU := hByU (hQyB hzQy)
      rcases hzP with ((hzC₀ | hzxy) | hzPx) | hzPy
      · exact Finset.disjoint_left.mp hUC₀ hzU hzC₀
      · exact (mem_sdiff.mp hzU).2 hzxy
      · exact Finset.disjoint_left.mp hBxBy_disj (hPxB hzPx) (hQyB hzQy)
      · exact Finset.disjoint_left.mp hPQy hzPy hzQy
  let P := P₀ ∪ Q₀
  obtain ⟨c, hce, hc⟩ := exists_minimalCut G W P (fun z => decide (z ∈ Q₀))
  have hcP₀ (z : α) (hz : z ∈ P₀) : c z = false := by
    have hn : z ∉ Q₀ := Finset.disjoint_left.mp hPQ₀ hz
    simpa [hn] using hce z (mem_union_left _ hz)
  have hcQ₀ (z : α) (hz : z ∈ Q₀) : c z = true := by
    simpa [hz] using hce z (mem_union_right _ hz)
  have hcx : c x = false := hcP₀ x (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp))))
  have hcy : c y = false := hcP₀ y (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp))))
  have hv0 : 2 ≤ ((side W c false).filter (G.Adj v)).card :=
    hvC₀.trans (card_le_card fun z hz => by
      obtain ⟨hz0, hvz⟩ := mem_filter.mp hz
      have hzP : z ∈ P₀ := mem_union_left _ (mem_union_left _ (mem_union_left _ hz0))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hC₀sub hz0, hcP₀ z hzP⟩, hvz⟩)
  have hv1 : 2 ≤ ((side W c true).filter (G.Adj v)).card :=
    hvC₁.trans (card_le_card fun z hz => by
      obtain ⟨hz1, hvz⟩ := mem_filter.mp hz
      have hzQ : z ∈ Q₀ := mem_union_left _ (mem_union_left _ hz1)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hC₁sub hz1, hcQ₀ z hzQ⟩, hvz⟩)
  have hnot_side (b : Bool) (a : α) (ha : (if b then a ∈ P₀ else a ∈ Q₀) ∨ a ∉ core G) :
      a ∉ insert v (side W c b) := by
    intro hm
    rcases mem_insert.mp hm with rfl | hm
    · rcases ha with ha | ha
      · cases b
        · exact (mem_erase.mp (hQ₀sub ha)).1 rfl
        · exact (mem_erase.mp (hP₀sub ha)).1 rfl
      · exact ha hv
    · obtain ⟨haW, hab⟩ := mem_filter.mp hm
      rcases ha with ha | ha
      · cases b
        · have := hcQ₀ a ha; simp [hab] at this
        · have := hcP₀ a ha; simp [hab] at this
      · exact ha (mem_of_mem_erase haW)
  
  have end_support (r other : α) (hpair : ({r, other} : Finset α) = {x, y})
      (hrW : r ∈ W) (her : G.Adj e r) (hcr : c r = false)
      (P_r Q_r B_r P_o Q_o B_o : Finset α)
      (hP_r_sub : P_r ⊆ B_r) (hQ_r_sub : Q_r ⊆ B_r) (hB_r_U : B_r ⊆ U)
      (hP_o_sub : P_o ⊆ B_o) (hQ_o_sub : Q_o ⊆ B_o)
      (hB_disj : Disjoint B_r B_o) (hQ_r_Q₀ : Q_r ⊆ Q₀)
      (hP_eq : P = C₀ ∪ {x, y} ∪ P_r ∪ P_o ∪ (C₁ ∪ Q_r ∪ Q_o))
      (hB_no_oth : ∀ a ∈ B_r, ¬ G.Adj a other)
      (hB_cl : ∀ a ∈ B_r, ∀ b ∈ U, G.Adj a b → b ∈ B_r)
      (hwr : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj r e') ∨
        (∃ s ∈ Q_r, G.Adj r s) ∨
        (P_r = ∅ ∧ Q_r = ∅ ∧ (∃ u ∈ B_r, G.Adj r u) ∧ ∀ a ∈ B_r, ∀ t ∈ V, ¬ G.Adj a t)) :
      OutsideSupport G r (insert v (side W c false)) := by
    rcases hwr with ⟨e', he', he'ne, hre'⟩ | ⟨s, hsQ, hrs⟩ | ⟨hPr0, hQr0, ⟨u, huB, hru⟩, hnoV⟩
    · exact ⟨e, e', her.symm, hre', he'ne.symm, hnot_side false e (Or.inr he), hnot_side false e' (Or.inr he')⟩
    · exact ⟨e, s, her.symm, hrs, fun h => he (h ▸ mem_of_mem_erase (hQ₀sub (hQ_r_Q₀ hsQ))),
        hnot_side false e (Or.inr he), hnot_side false s (Or.inl (hQ_r_Q₀ hsQ))⟩
    · have hBW : B_r ⊆ W := hB_r_U.trans hU_sub_W
      have hrB : r ∉ B_r := fun h => (mem_sdiff.mp (hB_r_U h)).2 (hpair ▸ by simp)
      have hBP : Disjoint B_r P := by
        rw [hP_eq, hPr0, hQr0, Finset.union_empty, Finset.union_empty]
        rw [Finset.disjoint_left]; intro z hzB hzP
        have hzU := hB_r_U hzB
        have hzW' := (mem_sdiff.mp hzU).1
        have hz_nxy := (mem_sdiff.mp hzU).2
        have hz_nV := (mem_sdiff.mp hzW').2
        simp only [mem_union] at hzP
        rcases hzP with ((h1 | h2) | h3) | (h4 | h5)
        · exact hz_nV (mem_union_left _ h1)
        · exact hz_nxy h2
        · exact Finset.disjoint_left.mp hB_disj hzB (hP_o_sub h3)
        · exact hz_nV (mem_union_right _ h4)
        · exact Finset.disjoint_left.mp hB_disj hzB (hQ_o_sub h5)
      have hattach : ∀ a ∈ B_r, ∀ b ∈ W \ B_r, G.Adj a b → b = r := by
        intro a haB b hbWB hab
        obtain ⟨hbW, hb_nB⟩ := mem_sdiff.mp hbWB
        by_contra hbr
        have hbV : b ∉ V := fun h => hnoV a haB b h hab
        have hboth : b ≠ other := fun h => hB_no_oth a haB (h ▸ hab)
        have hbxy : b ∉ ({x, y} : Finset α) := by
          rw [← hpair]; simp [hbr, hboth]
        have hbU : b ∈ U := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hbW, hbV⟩, hbxy⟩
        exact hb_nB (hB_cl a haB b hbU hab)
      obtain ⟨w, hwB, hrw, hcw⟩ := hc.branch_support G hBW (mem_sdiff.mpr ⟨hrW, hrB⟩) huB hru hBP hattach
      have hw_not : w ∉ insert v (side W c false) := by
        intro hm
        rcases mem_insert.mp hm with rfl | hm
        · exact (mem_erase.mp (hBW hwB)).1 rfl
        · exact hcw ((mem_filter.mp hm).2.trans hcr.symm)
      exact ⟨e, w, her.symm, hrw, fun h => he (h ▸ mem_of_mem_erase (hBW hwB)),
        hnot_side false e (Or.inr he), hw_not⟩
  refine ear_doubling_cut G he hv hvx hvy hex hey hxy.ne heN hnopiv hc hcx hcy hv0 hv1 ?_
  intro w hwP
  rcases mem_union.mp hwP with hwP₀ | hwQ₀
  · rw [hcP₀ w hwP₀]
    rcases mem_union.mp hwP₀ with hw1 | hwPy
    · rcases mem_union.mp hw1 with hw2 | hwPx
      · rcases mem_union.mp hw2 with hwC₀ | hwxy
        · obtain ⟨a, ha, b, hb, hab, hwa, hwb⟩ := hsupC₀ w hwC₀
          exact ⟨a, b, hwa, hwb, hab,
            hnot_side false a (Or.inl (mem_union_left _ (mem_union_left _ ha))),
            hnot_side false b (Or.inl (mem_union_left _ (mem_union_left _ hb)))⟩
        · simp only [mem_insert, mem_singleton] at hwxy
          rcases hwxy with hwx_eq | hwy_eq
          · subst w
            exact end_support x y rfl hxW hex hcx Px Qx Bx Py Qy By
              hPxB hQxB hBxU hPyB hQyB hBxBy_disj (fun z hz => mem_union_left _ (mem_union_right _ hz))
              rfl hBx_ny hBx_cl hwx
          · subst w
            have hP_swap : P = C₀ ∪ {x, y} ∪ Py ∪ Px ∪ (C₁ ∪ Qy ∪ Qx) := by
              dsimp only [P, P₀, Q₀]; ac_rfl
            exact end_support y x (pair_comm y x) hyW hey hcy Py Qy By Px Qx Bx
              hPyB hQyB hByU hPxB hQxB hBxBy_disj.symm (fun z hz => mem_union_right _ hz)
              hP_swap hBy_nx hBy_cl hwy
      · obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupPx w hwPx
        have hlift (u : α) (hu : u ∈ Qx ∨ u ∈ C₁) : u ∈ Q₀ :=
          hu.elim (fun h => mem_union_left _ (mem_union_right _ h))
            (fun h => mem_union_left _ (mem_union_left _ h))
        exact ⟨a, b, hwa, hwb, hab, hnot_side false a (Or.inl (hlift a ha)), hnot_side false b (Or.inl (hlift b hb))⟩
    · obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupPy w hwPy
      have hlift (u : α) (hu : u ∈ Qy ∨ u ∈ C₁) : u ∈ Q₀ :=
        hu.elim (mem_union_right _) (fun h => mem_union_left _ (mem_union_left _ h))
      exact ⟨a, b, hwa, hwb, hab, hnot_side false a (Or.inl (hlift a ha)), hnot_side false b (Or.inl (hlift b hb))⟩
  · rw [hcQ₀ w hwQ₀]
    rcases mem_union.mp hwQ₀ with hw1 | hwQy
    · rcases mem_union.mp hw1 with hwC₁ | hwQx
      · obtain ⟨a, ha, b, hb, hab, hwa, hwb⟩ := hsupC₁ w hwC₁
        have hlift (u : α) (hu : u ∈ C₀) : u ∈ P₀ :=
          mem_union_left _ (mem_union_left _ (mem_union_left _ hu))
        exact ⟨a, b, hwa, hwb, hab, hnot_side true a (Or.inl (hlift a ha)), hnot_side true b (Or.inl (hlift b hb))⟩
      · obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupQx w hwQx
        have hlift (u : α) (hu : u ∈ Px ∨ u ∈ C₀ ∨ u = x) : u ∈ P₀ :=
          hu.elim (fun h => mem_union_left _ (mem_union_right _ h)) (fun h => h.elim
            (fun h0 => mem_union_left _ (mem_union_left _ (mem_union_left _ h0)))
            (fun hx => hx ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp)))))
        exact ⟨a, b, hwa, hwb, hab, hnot_side true a (Or.inl (hlift a ha)), hnot_side true b (Or.inl (hlift b hb))⟩
    · obtain ⟨a, b, hwa, hwb, hab, ha, hb⟩ := hsupQy w hwQy
      have hlift (u : α) (hu : u ∈ Py ∨ u ∈ C₀ ∨ u = y) : u ∈ P₀ :=
        hu.elim (mem_union_right _) (fun h => h.elim
          (fun h0 => mem_union_left _ (mem_union_left _ (mem_union_left _ h0)))
          (fun hy => hy ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp)))))
      exact ⟨a, b, hwa, hwb, hab, hnot_side true a (Or.inl (hlift a ha)), hnot_side true b (Or.inl (hlift b hb))⟩

 


end WrittenOnTheWallII.GraphConjecture384b
