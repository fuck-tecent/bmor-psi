import Conjectures.WrittenOnTheWall.TriangleCountDiversity.EarPinCap.Part000

import Conjectures.WrittenOnTheWall.TriangleCountDiversity.EarBounds

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

 

theorem ear_shortest_even_cycle_cap {e x y v : α}
    (he : e ∉ core G) (hx : x ∈ core G) (hy : y ∈ core G) (hv : v ∈ core G)
    (hvx : v ≠ x) (hvy : v ≠ y)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : G.Adj x y)
    (heN : G.neighborFinset e = {x, y})
    (hvy_nadj : ¬ G.Adj v y)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2)
    (hcond_y : G.Adj v x →
      (∃ e' ∉ core G, e' ≠ e ∧ G.Adj y e') ∨
      (∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧
        u₁ ∉ coreNeighbors G v ∧ u₂ ∉ coreNeighbors G v ∧ G.Adj y u₁ ∧ G.Adj y u₂ ∧ G.Adj u₁ u₂) ∨
      2 ≤ ((coreTri G y).filter (fun t => v ∉ t)).card)
    (hcond_q0 : (coreNeighbors G x ∩ coreNeighbors G y).card = 0 →
      ((∃ e' ∉ core G, e' ≠ e ∧ G.Adj x e') ∨
        ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj x u₁ ∧ G.Adj x u₂ ∧ G.Adj u₁ u₂) ∧
      ((∃ e' ∉ core G, e' ≠ e ∧ G.Adj y e') ∨
        ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj y u₁ ∧ G.Adj y u₂ ∧ G.Adj u₁ u₂) ∧
      (¬ G.Adj v x →
        ((∃ e' ∉ core G, e' ≠ e ∧ G.Adj x e') ∨
          (∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧
            u₁ ∉ coreNeighbors G v ∧ u₂ ∉ coreNeighbors G v ∧ G.Adj x u₁ ∧ G.Adj x u₂ ∧ G.Adj u₁ u₂) ∨
          2 ≤ ((coreTri G x).filter (fun t => v ∉ t)).card) ∨
        ((∃ e' ∉ core G, e' ≠ e ∧ G.Adj y e') ∨
          (∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧
            u₁ ∉ coreNeighbors G v ∧ u₂ ∉ coreNeighbors G v ∧ G.Adj y u₁ ∧ G.Adj y u₂ ∧ G.Adj u₁ u₂) ∨
          2 ≤ ((coreTri G y).filter (fun t => v ∉ t)).card))) :
    (coreTri G v).card ≤ 3 * ((coreNeighbors G v).card - 1) / 2 := by
  classical
  let N := coreNeighbors G v
  let W := (core G).erase v
  have hNW : N ⊆ W := fun z hz => mem_erase.mpr ⟨((mem_filter.mp hz).2).ne.symm, (mem_filter.mp hz).1⟩
  have hxW : x ∈ W := mem_erase.mpr ⟨hvx.symm, hx⟩
  have hyW : y ∈ W := mem_erase.mpr ⟨hvy.symm, hy⟩
  have hyN : y ∉ N := fun h => hvy_nadj (mem_filter.mp h).2
  suffices hnoEven : NoEvenOn G N by
    have := noEven_triangle_cap G v hnoEven; omega
  intro s₀ C₀_any hC_any hCsub_any hCev_any
  
  have hex_L : ∃ L : ℕ, ∃ s : α, ∃ C : G.Walk s s,
      C.IsCycle ∧ (∀ z ∈ C.support, z ∈ N) ∧ Even C.length ∧ C.length = L :=
    ⟨C₀_any.length, s₀, C₀_any, hC_any, hCsub_any, hCev_any, rfl⟩
  let L := Nat.find hex_L
  obtain ⟨s, C, hC, hCsub, hCev, hClen⟩ := Nat.find_spec hex_L
  have hmin : ∀ {s' : α} (C' : G.Walk s' s'), C'.IsCycle → (∀ z ∈ C'.support, z ∈ N) →
      Even C'.length → C.length ≤ C'.length := fun C' h1 h2 h3 => by
    rw [hClen]; exact Nat.find_min' hex_L ⟨_, C', h1, h2, h3, rfl⟩
  set C₀ := ((range C.length).filter (fun i => i % 2 = 0)).image C.getVert
  set C₁ := ((range C.length).filter (fun i => i % 2 = 1)).image C.getVert
  obtain ⟨hC0N, hC1N, hCdisj, hCun, h0_2, h1_2, hs0, hs1⟩ := even_cycle_bipartition G C hC hCsub hCev
  obtain ⟨hch0, hch1⟩ := shortest_even_cycle_one_chord_both G C hC hCsub hCev hmin
  have hC0W : C₀ ⊆ W := hC0N.trans hNW
  have hC1W : C₁ ⊆ W := hC1N.trans hNW
  have hvC0 : 2 ≤ (C₀.filter (G.Adj v)).card := by
    have : C₀.filter (G.Adj v) = C₀ := filter_true_of_mem fun z hz => (mem_filter.mp (hC0N hz)).2
    rwa [this]
  have hvC1 : 2 ≤ (C₁.filter (G.Adj v)).card := by
    have : C₁.filter (G.Adj v) = C₁ := filter_true_of_mem fun z hz => (mem_filter.mp (hC1N hz)).2
    rwa [this]
  have hy_notC0 : y ∉ C₀ := fun h => hyN (hC0N h)
  have hy_notC1 : y ∉ C₁ := fun h => hyN (hC1N h)
  
  
  by_cases hxV : x ∈ C₀ ∪ C₁
  · have hvx_adj : G.Adj v x := (mem_filter.mp ((mem_union.mp hxV).elim (fun h => hC0N h) (fun h => hC1N h))).2
    have hcy := hcond_y hvx_adj
    
    have go_A (A₀ A₁ : Finset α) (hA0N : A₀ ⊆ N) (hA1N : A₁ ⊆ N) (hAdisj : Disjoint A₀ A₁)
        (hxA₀ : x ∈ A₀) (hvA0 : 2 ≤ (A₀.filter (G.Adj v)).card) (hvA1 : 2 ≤ (A₁.filter (G.Adj v)).card)
        (hsA0 : ∀ w ∈ A₀, ∃ a ∈ A₁, ∃ b ∈ A₁, a ≠ b ∧ G.Adj w a ∧ G.Adj w b)
        (hsA1 : ∀ w ∈ A₁, ∃ a ∈ A₀, ∃ b ∈ A₀, a ≠ b ∧ G.Adj w a ∧ G.Adj w b)
        (hchA0 : ∀ {a b c d : α}, a ∈ A₀ → b ∈ A₀ → c ∈ A₀ → d ∈ A₀ → G.Adj a b → G.Adj c d → ({a, b} : Finset α) = {c, d}) :
        False := by
      apply hno
      refine split_EarPinCap_ear_doubling_one_from_two_or_free G he hv hvx hvy hex hey hxy.ne heN hnopiv
        (Subset.refl A₀) (hA0N.trans hNW) (hA1N.trans hNW) hAdisj hxA₀ hyW
        (fun h => hyN (hA0N h)) (fun h => hyN (hA1N h)) hvA0 hvA1
        (fun w hw => by obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hsA0 w hw; exact ⟨a, b, h1, h2, hab, Or.inl ha, Or.inl hb⟩)
        (fun w hw => by obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hsA1 w hw; exact ⟨a, b, h1, h2, hab, Or.inl ha, Or.inl hb⟩)
        hchA0 ?_
      rcases hcy with h1 | ⟨u₁, u₂, hu₁W, hu₂W, hu₁N, hu₂N, hyu₁, hyu₂, hu₁₂⟩ | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨u₁, u₂, hu₁W, hu₂W,
          fun h => (mem_union.mp h).elim (fun hm => hu₁N (hA0N hm)) (fun hm => hu₁N (hA1N hm)),
          fun h => (mem_union.mp h).elim (fun hm => hu₂N (hA0N hm)) (fun hm => hu₂N (hA1N hm)),
          hyu₁, hyu₂, hu₁₂⟩)
      · right; right
        exact h2.trans (card_le_card fun t ht => by
          obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨ht1, ht2, fun a _ _ => by simp⟩)
    rcases mem_union.mp hxV with hx0 | hx1
    · exact go_A C₀ C₁ hC0N hC1N hCdisj hx0 hvC0 hvC1 hs0 hs1 hch0
    · exact go_A C₁ C₀ hC1N hC0N hCdisj.symm hx1 hvC1 hvC0 hs1 hs0 hch1
  
  have hx_notC0 : x ∉ C₀ := fun h => hxV (mem_union_left _ h)
  have hx_notC1 : x ∉ C₁ := fun h => hxV (mem_union_right _ h)
  
  by_cases hq_pos : 0 < (coreNeighbors G x ∩ coreNeighbors G y).card
  · obtain ⟨w, hw_mem⟩ := card_pos.mp hq_pos
    obtain ⟨hwx_m, hwy_m⟩ := mem_inter.mp hw_mem
    have hwc : w ∈ core G := (mem_filter.mp hwx_m).1
    have hxw : G.Adj x w := (mem_filter.mp hwx_m).2
    have hyw : G.Adj y w := (mem_filter.mp hwy_m).2
    have hwv : w ≠ v := fun h => hvy_nadj (h ▸ hyw.symm)
    have hwW : w ∈ W := mem_erase.mpr ⟨hwv, hwc⟩
    have go_B_in (A₀ A₁ : Finset α) (hA0W : A₀ ⊆ W) (hA1W : A₁ ⊆ W) (hAdisj : Disjoint A₀ A₁)
        (hxA0 : x ∉ A₀) (hxA1 : x ∉ A₁) (hyA0 : y ∉ A₀) (hyA1 : y ∉ A₁)
        (hwA1 : w ∈ A₁) (hvA0 : 2 ≤ (A₀.filter (G.Adj v)).card) (hvA1 : 2 ≤ (A₁.filter (G.Adj v)).card)
        (hsA0 : ∀ z ∈ A₀, ∃ a ∈ A₁, ∃ b ∈ A₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b)
        (hsA1 : ∀ z ∈ A₁, ∃ a ∈ A₀, ∃ b ∈ A₀, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) : False := by
      apply hno
      let P₀ := A₀ ∪ {x, y}
      have hPQ : Disjoint P₀ A₁ := by
        rw [Finset.disjoint_left]; intro z hzP hz1
        rcases mem_union.mp hzP with h1 | h2
        · exact Finset.disjoint_left.mp hAdisj h1 hz1
        · simp only [mem_insert, mem_singleton] at h2; exact h2.elim (fun e => hxA1 (e ▸ hz1)) (fun e => hyA1 (e ▸ hz1))
      refine ear_doubling_PQ G he hv hvx hvy hex hey hxy.ne heN hnopiv
        (union_subset hA0W (insert_subset hxW (singleton_subset_iff.mpr hyW))) hA1W hPQ
        (mem_union_right _ (by simp)) (mem_union_right _ (by simp))
        (hvA0.trans (card_le_card fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz; exact mem_filter.mpr ⟨mem_union_left _ h1, h2⟩)) hvA1 ?_ ?_
      · intro z hz
        rcases mem_union.mp hz with hz0 | hzxy
        · obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hsA0 z hz0
          exact ⟨a, b, h1, h2, hab, Or.inl ha, Or.inl hb⟩
        · simp only [mem_insert, mem_singleton] at hzxy
          rcases hzxy with rfl | rfl
          · exact ⟨e, w, hex.symm, hxw, fun h => he (h ▸ hwc), Or.inr he, Or.inl hwA1⟩
          · exact ⟨e, w, hey.symm, hyw, fun h => he (h ▸ hwc), Or.inr he, Or.inl hwA1⟩
      · intro z hz
        obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hsA1 z hz
        exact ⟨a, b, h1, h2, hab, Or.inl (mem_union_left _ ha), Or.inl (mem_union_left _ hb)⟩
    by_cases hw0 : w ∈ C₀
    · exact go_B_in C₁ C₀ hC1W hC0W hCdisj.symm hx_notC1 hx_notC0 hy_notC1 hy_notC0 hw0 hvC1 hvC0 hs1 hs0
    by_cases hw1 : w ∈ C₁
    · exact go_B_in C₀ C₁ hC0W hC1W hCdisj hx_notC0 hx_notC1 hy_notC0 hy_notC1 hw1 hvC0 hvC1 hs0 hs1
    
    apply hno
    let P₀ := C₀ ∪ {x, y}
    let Q₀ := insert w C₁
    have hPQ : Disjoint P₀ Q₀ := by
      rw [Finset.disjoint_left]; intro z hzP hzQ
      rcases mem_insert.mp hzQ with rfl | hz1
      · rcases mem_union.mp hzP with h1 | h2
        · exact hw0 h1
        · simp only [mem_insert, mem_singleton] at h2; exact h2.elim hxw.ne.symm hyw.ne.symm
      · rcases mem_union.mp hzP with h1 | h2
        · exact Finset.disjoint_left.mp hCdisj h1 hz1
        · simp only [mem_insert, mem_singleton] at h2; exact h2.elim (fun e => hx_notC1 (e ▸ hz1)) (fun e => hy_notC1 (e ▸ hz1))
    refine ear_doubling_PQ G he hv hvx hvy hex hey hxy.ne heN hnopiv
      (union_subset hC0W (insert_subset hxW (singleton_subset_iff.mpr hyW))) (insert_subset hwW hC1W) hPQ
      (mem_union_right _ (by simp)) (mem_union_right _ (by simp))
      (hvC0.trans (card_le_card fun z hz => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hz; exact mem_filter.mpr ⟨mem_union_left _ h1, h2⟩))
      (hvC1.trans (card_le_card fun z hz => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hz; exact mem_filter.mpr ⟨mem_insert_of_mem h1, h2⟩)) ?_ ?_
    · intro z hz
      rcases mem_union.mp hz with hz0 | hzxy
      · obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hs0 z hz0
        exact ⟨a, b, h1, h2, hab, Or.inl (mem_insert_of_mem ha), Or.inl (mem_insert_of_mem hb)⟩
      · simp only [mem_insert, mem_singleton] at hzxy
        rcases hzxy with rfl | rfl
        · exact ⟨e, w, hex.symm, hxw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩
        · exact ⟨e, w, hey.symm, hyw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz1
      · exact ⟨x, y, hxw.symm, hyw.symm, hxy.ne, Or.inl (mem_union_right _ (by simp)), Or.inl (mem_union_right _ (by simp))⟩
      · obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hs1 z hz1
        exact ⟨a, b, h1, h2, hab, Or.inl (mem_union_left _ ha), Or.inl (mem_union_left _ hb)⟩
  
  have hq0 : (coreNeighbors G x ∩ coreNeighbors G y).card = 0 := by omega
  obtain ⟨hxs, hys, htwo_u0⟩ := hcond_q0 hq0
  
  have go_C (r₁ r₂ : α) (hpair : ({r₁, r₂} : Finset α) = {x, y}) (hvr₁ : v ≠ r₁) (hvr₂ : v ≠ r₂)
      (her₁ : G.Adj e r₁) (her₂ : G.Adj e r₂) (hr₁₂ : r₁ ≠ r₂) (heN' : G.neighborFinset e = {r₁, r₂})
      (hr₁W : r₁ ∈ W) (hr₂W : r₂ ∈ W) (hr₁_n0 : r₁ ∉ C₀) (hr₁_n1 : r₁ ∉ C₁) (hr₂_n0 : r₂ ∉ C₀) (hr₂_n1 : r₂ ∉ C₁)
      (hsee1 : ∃ z ∈ C₀ ∪ C₁, G.Adj r₁ z)
      (hr₂_ok : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj r₂ e') ∨
        (∃ u₁ u₂, u₁ ∈ W ∧ u₂ ∈ W ∧ u₁ ∉ N ∧ u₂ ∉ N ∧ G.Adj r₂ u₁ ∧ G.Adj r₂ u₂ ∧ G.Adj u₁ u₂) ∨
        2 ≤ ((coreTri G r₂).filter (fun t => v ∉ t)).card ∨
        ((∀ z ∈ C₀ ∪ C₁, ¬ G.Adj r₂ z) ∧
          ∃ u₁ u₂, u₁ ∈ W ∧ u₂ ∈ W ∧ G.Adj r₂ u₁ ∧ G.Adj r₂ u₂ ∧ G.Adj u₁ u₂)) : False := by
    
    have hnot_r₁ (u : α) (huW : u ∈ W) (h1 : G.Adj r₁ u) (h2 : G.Adj r₂ u) : False := by
      have huc : u ∈ core G := mem_of_mem_erase huW
      have hmem : u ∈ coreNeighbors G x ∩ coreNeighbors G y := by
        have hrm : r₁ ∈ ({x, y} : Finset α) := hpair ▸ by simp
        simp only [mem_insert, mem_singleton] at hrm
        rcases hrm with h1x | h1y
        · subst r₁
          have h2y : r₂ = y := by
            have := hpair ▸ (show r₂ ∈ ({x, r₂} : Finset α) by simp)
            simp only [mem_insert, mem_singleton] at this
            exact this.resolve_left hr₁₂.symm
          subst r₂; exact mem_inter.mpr ⟨mem_filter.mpr ⟨huc, h1⟩, mem_filter.mpr ⟨huc, h2⟩⟩
        · subst r₁
          have h2x : r₂ = x := by
            have := hpair ▸ (show r₂ ∈ ({y, r₂} : Finset α) by simp)
            simp only [mem_insert, mem_singleton] at this
            exact this.resolve_right hr₁₂.symm
          subst r₂; exact mem_inter.mpr ⟨mem_filter.mpr ⟨huc, h2⟩, mem_filter.mpr ⟨huc, h1⟩⟩
      have := card_pos.mpr ⟨u, hmem⟩; omega
    
    have orient_C (A₀ A₁ : Finset α) (hA0N : A₀ ⊆ N) (hA1N : A₁ ⊆ N) (hAdisj : Disjoint A₀ A₁)
        (hr₁A0 : r₁ ∉ A₀) (hr₁A1 : r₁ ∉ A₁) (hr₂A0 : r₂ ∉ A₀) (hr₂A1 : r₂ ∉ A₁)
        (hvA0 : 2 ≤ (A₀.filter (G.Adj v)).card) (hvA1 : 2 ≤ (A₁.filter (G.Adj v)).card)
        (hsA0 : ∀ z ∈ A₀, ∃ a ∈ A₁, ∃ b ∈ A₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b)
        (hsA1 : ∀ z ∈ A₁, ∃ a ∈ A₀, ∃ b ∈ A₀, a ≠ b ∧ G.Adj z a ∧ G.Adj z b)
        (hchA0 : ∀ {a b c d : α}, a ∈ A₀ → b ∈ A₀ → c ∈ A₀ → d ∈ A₀ → G.Adj a b → G.Adj c d → ({a, b} : Finset α) = {c, d})
        (w₁ : α) (hw₁A1 : w₁ ∈ A₁) (hr₁w₁ : G.Adj r₁ w₁) (hAun : A₀ ∪ A₁ = C₀ ∪ C₁) : False := by
      apply hno
      let T₀ := insert r₁ A₀
      refine split_EarPinCap_ear_doubling_one_from_two_or_free G he hv hvr₁ hvr₂ her₁ her₂ hr₁₂ heN' hnopiv
        (subset_insert r₁ A₀) (insert_subset hr₁W (hA0N.trans hNW)) (hA1N.trans hNW)
        (disjoint_insert_left.mpr ⟨hr₁A1, hAdisj⟩) (mem_insert_self ..) hr₂W
        (by simp [hr₁₂.symm, hr₂A0]) hr₂A1
        (hvA0.trans (card_le_card fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz; exact mem_filter.mpr ⟨mem_insert_of_mem h1, h2⟩)) hvA1
        (fun z hz => by
          rcases mem_insert.mp hz with rfl | hz0
          · exact ⟨e, w₁, her₁.symm, hr₁w₁, fun h => he (h ▸ mem_of_mem_erase (hNW (hA1N hw₁A1))),
              Or.inr he, Or.inl hw₁A1⟩
          · obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hsA0 z hz0
            exact ⟨a, b, h1, h2, hab, Or.inl ha, Or.inl hb⟩)
        (fun z hz => by
          obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hsA1 z hz
          exact ⟨a, b, h1, h2, hab, Or.inl (mem_insert_of_mem ha), Or.inl (mem_insert_of_mem hb)⟩)
        hchA0 ?_
      rcases hr₂_ok with h1 | ⟨u₁, u₂, hu₁W, hu₂W, hu₁N, hu₂N, hr₂u₁, hr₂u₂, hu₁₂⟩ | h2 | ⟨hmiss, u₁, u₂, hu₁W, hu₂W, hr₂u₁, hr₂u₂, hu₁₂⟩
      · exact Or.inl h1
      · refine Or.inr (Or.inl ⟨u₁, u₂, hu₁W, hu₂W, ?_, ?_, hr₂u₁, hr₂u₂, hu₁₂⟩)
        · intro h
          rcases mem_union.mp h with hT | hA
          · rcases mem_insert.mp hT with rfl | h0
            · exact hnot_r₁ u₂ hu₂W hu₁₂ hr₂u₂
            · exact hu₁N (hA0N h0)
          · exact hu₁N (hA1N hA)
        · intro h
          rcases mem_union.mp h with hT | hA
          · rcases mem_insert.mp hT with rfl | h0
            · exact hnot_r₁ u₁ hu₁W hu₁₂.symm hr₂u₁
            · exact hu₂N (hA0N h0)
          · exact hu₂N (hA1N hA)
      · right; right
        refine h2.trans (card_le_card fun t ht => ?_)
        obtain ⟨ht_tri, hvt⟩ := mem_filter.mp ht
        refine mem_filter.mpr ⟨ht_tri, hvt, fun a hat har₂ ha_diff => ?_⟩
        have har₁ : a = r₁ := by
          have haT := (mem_sdiff.mp ha_diff).1
          have ha_n0 := (mem_sdiff.mp ha_diff).2
          exact (mem_insert.mp haT).resolve_right ha_n0
        subst a
        
        obtain ⟨ht_th, hsubc⟩ := mem_filter.mp ht_tri
        obtain ⟨ht_cl3, hr₂t⟩ := mem_filter.mp ht_th
        obtain ⟨ht_cl, hcard3⟩ := G.mem_cliqueFinset_iff.mp ht_cl3
        have hpos : 0 < ((t.erase r₂).erase r₁).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hr₁₂, hat⟩), card_erase_of_mem hr₂t, hcard3]; omega
        obtain ⟨u, hu⟩ := card_pos.mp hpos
        have hur₁ : u ≠ r₁ := ne_of_mem_erase hu
        have hu' := mem_of_mem_erase hu
        have hur₂ : u ≠ r₂ := ne_of_mem_erase hu'
        have hut : u ∈ t := mem_of_mem_erase hu'
        have huW : u ∈ W := mem_erase.mpr ⟨fun h => hvt (h ▸ hut), hsubc hut⟩
        exact hnot_r₁ u huW (ht_cl hat hut hur₁.symm) (ht_cl hr₂t hut hur₂.symm)
      · refine Or.inr (Or.inl ⟨u₁, u₂, hu₁W, hu₂W, ?_, ?_, hr₂u₁, hr₂u₂, hu₁₂⟩)
        · intro h
          rcases mem_union.mp h with hT | hA
          · rcases mem_insert.mp hT with rfl | h0
            · exact hnot_r₁ u₂ hu₂W hu₁₂ hr₂u₂
            · exact hmiss u₁ (hAun ▸ mem_union_left _ h0) hr₂u₁
          · exact hmiss u₁ (hAun ▸ mem_union_right _ hA) hr₂u₁
        · intro h
          rcases mem_union.mp h with hT | hA
          · rcases mem_insert.mp hT with rfl | h0
            · exact hnot_r₁ u₁ hu₁W hu₁₂.symm hr₂u₁
            · exact hmiss u₂ (hAun ▸ mem_union_left _ h0) hr₂u₂
          · exact hmiss u₂ (hAun ▸ mem_union_right _ hA) hr₂u₂
    obtain ⟨w₁, hw₁V, hr₁w₁⟩ := hsee1
    rcases mem_union.mp hw₁V with hw₁0 | hw₁1
    · exact orient_C C₁ C₀ hC1N hC0N hCdisj.symm hr₁_n1 hr₁_n0 hr₂_n1 hr₂_n0 hvC1 hvC0 hs1 hs0 hch1 w₁ hw₁0 hr₁w₁ (union_comm C₁ C₀)
    · exact orient_C C₀ C₁ hC0N hC1N hCdisj hr₁_n0 hr₁_n1 hr₂_n0 hr₂_n1 hvC0 hvC1 hs0 hs1 hch0 w₁ hw₁1 hr₁w₁ rfl
  by_cases hx_see : ∃ z ∈ C₀ ∪ C₁, G.Adj x z
  · by_cases hy_see : ∃ z ∈ C₀ ∪ C₁, G.Adj y z
    · 
      by_cases hvx_adj : G.Adj v x
      · exact go_C x y rfl hvx hvy hex hey hxy.ne heN hxW hyW hx_notC0 hx_notC1 hy_notC0 hy_notC1 hx_see
          (by rcases hcond_y hvx_adj with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
      · rcases htwo_u0 hvx_adj with htx | hty
        · exact go_C y x (pair_comm y x) hvy hvx hey hex hxy.ne.symm (by rw [heN, pair_comm])
            hyW hxW hy_notC0 hy_notC1 hx_notC0 hx_notC1 hy_see
            (by rcases htx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
        · exact go_C x y rfl hvx hvy hex hey hxy.ne heN hxW hyW hx_notC0 hx_notC1 hy_notC0 hy_notC1 hx_see
            (by rcases hty with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
    · 
      push Not at hy_see
      exact go_C x y rfl hvx hvy hex hey hxy.ne heN hxW hyW hx_notC0 hx_notC1 hy_notC0 hy_notC1 hx_see
        (by rcases hys with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨hy_see, h⟩)))
  · push Not at hx_see
    by_cases hy_see : ∃ z ∈ C₀ ∪ C₁, G.Adj y z
    · 
      exact go_C y x (pair_comm y x) hvy hvx hey hex hxy.ne.symm (by rw [heN, pair_comm])
        hyW hxW hy_notC0 hy_notC1 hx_notC0 hx_notC1 hy_see
        (by rcases hxs with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨hx_see, h⟩)))
    · 
      push Not at hy_see
      exact hno (split_EarPinCap_ear_doubling_disjoint_endpoints G he hv hvx hvy hex hey hxy heN hnopiv hq0
        hC0W hC1W hCdisj hxW hyW hxV (by simp [hy_notC0, hy_notC1]) hx_see hy_see hvC0 hvC1 hs0 hs1 hxs hys)

 

 
def pinCap (d u q : ℕ) (low : Bool) : ℕ :=
  if u = 2 then
    if q = 1 then (d - 1).choose 2 + 1
    else if q = 2 then 2 * d - 3
    else 3 * (d - 2) / 2 + 2
  else
    let cap := if u = 1 ∧ low then 2 * d - 3 else 3 * (d - 1) / 2
    if u = 1 ∧ q = 0 then max cap ((d - 1).choose 2 + 1) else cap

 

theorem split_EarPinCap_ear_u1_q0_dense_contra {e a b v z : α}
    (he : e ∉ core G) (ha : a ∈ core G) (hb : b ∈ core G) (hv : v ∈ core G)
    (hva : v ≠ a) (hvb : v ≠ b) (hea : G.Adj e a) (heb : G.Adj e b) (hab : G.Adj a b)
    (heN : G.neighborFinset e = {a, b})
    (hva_adj : G.Adj v a) (hvb_nadj : ¬ G.Adj v b)
    (hd4 : 4 ≤ (coreNeighbors G v).card)
    (hzN : z ∈ coreNeighbors G v) (hza : z ≠ a) (hbz : G.Adj b z)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    (coreTri G v).card ≤ max (2 * (coreNeighbors G v).card - 3) (((coreNeighbors G v).card - 1).choose 2 + 1) := by
  let N := coreNeighbors G v
  let d := N.card
  by_contra! hgt
  have harcs_gt : 2 * max (2 * d - 3) ((d - 1).choose 2 + 1) < arcs N G.Adj := by
    have h1 := coreTri_arcs G v
    change 2 * (coreTri G v).card ≤ arcs N G.Adj at h1
    change max (2 * d - 3) ((d - 1).choose 2 + 1) < (coreTri G v).card at hgt
    omega
  have haN : a ∈ N := mem_filter.mpr ⟨ha, hva_adj⟩
  obtain ⟨w₀, w₂, w₃, hw₀N, hw₂N, hw₃N, hz0, hz2, hz3, h02, h03, h23, hza0, h03a, h32a, h2za, hcase⟩ :=
    four_cycle_from_dense_N G haN hzN hza.symm (show 4 ≤ N.card from hd4) harcs_gt
  have hNW : N ⊆ (core G).erase v := fun w hw =>
    mem_erase.mpr ⟨((mem_filter.mp hw).2).ne.symm, (mem_filter.mp hw).1⟩
  have hbW : b ∈ (core G).erase v := mem_erase.mpr ⟨hvb.symm, hb⟩
  have hb_notN : b ∉ N := fun h => hvb_nadj (mem_filter.mp h).2
  let P₀ : Finset α := {w₀, w₂, a, b}
  let Q₀ : Finset α := {z, w₃}
  have hP₀sub : P₀ ⊆ (core G).erase v := by
    simp only [P₀, insert_subset_iff, singleton_subset_iff]
    exact ⟨hNW hw₀N, hNW hw₂N, hNW haN, hbW⟩
  have hQ₀sub : Q₀ ⊆ (core G).erase v := by
    simp only [Q₀, insert_subset_iff, singleton_subset_iff]
    exact ⟨hNW hzN, hNW hw₃N⟩
  have ha_ne_w3 : a ≠ w₃ := by
    rcases hcase with rfl | ⟨_, _, hne3, _⟩; exact h03; exact hne3
  have hPQ₀ : Disjoint P₀ Q₀ := by
    rw [Finset.disjoint_left]; intro w hwP hwQ
    simp only [P₀, Q₀, mem_insert, mem_singleton] at hwP hwQ
    rcases hwQ with rfl | rfl
    · rcases hwP with rfl | rfl | rfl | rfl
      · exact hz0 rfl
      · exact hz2 rfl
      · exact hza rfl
      · exact hb_notN hzN
    · rcases hwP with rfl | rfl | rfl | rfl
      · exact h03 rfl
      · exact h23 rfl
      · exact ha_ne_w3 rfl
      · exact hb_notN hw₃N
  have hvP₀ : 2 ≤ (P₀.filter (G.Adj v)).card := by
    have hsub : ({w₀, w₂} : Finset α) ⊆ P₀.filter (G.Adj v) := by
      simp only [P₀, insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨by simp, (mem_filter.mp hw₀N).2⟩, ⟨by simp, (mem_filter.mp hw₂N).2⟩⟩
    exact (by rw [card_pair h02] : 2 ≤ ({w₀, w₂} : Finset α).card).trans (card_le_card hsub)
  have hvQ₀ : 2 ≤ (Q₀.filter (G.Adj v)).card := by
    have hsub : ({z, w₃} : Finset α) ⊆ Q₀.filter (G.Adj v) := by
      simp only [Q₀, insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨by simp, (mem_filter.mp hzN).2⟩, ⟨by simp, (mem_filter.mp hw₃N).2⟩⟩
    exact (by rw [card_pair hz3.symm] : 2 ≤ ({z, w₃} : Finset α).card).trans (card_le_card hsub)
  apply hno
  refine ear_doubling_PQ G he hv hva hvb hea heb hab.ne heN hnopiv
    hP₀sub hQ₀sub hPQ₀ (by simp [P₀]) (by simp [P₀]) hvP₀ hvQ₀ ?_ ?_
  · intro w hw
    simp only [P₀, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨z, w₃, hza0.symm, h03a, hz3.symm, Or.inl (by simp [Q₀]), Or.inl (by simp [Q₀])⟩
    · exact ⟨z, w₃, h2za, h32a.symm, hz3.symm, Or.inl (by simp [Q₀]), Or.inl (by simp [Q₀])⟩
    · rcases hcase with rfl | ⟨_, _, _, hadj⟩
      · exact ⟨z, w₃, hza0.symm, h03a, hz3.symm, Or.inl (by simp [Q₀]), Or.inl (by simp [Q₀])⟩
      · rcases hadj with haz | haw3
        · exact ⟨e, z, hea.symm, haz, fun h => he (h ▸ (mem_filter.mp hzN).1),
            Or.inr he, Or.inl (by simp [Q₀])⟩
        · exact ⟨e, w₃, hea.symm, haw3, fun h => he (h ▸ (mem_filter.mp hw₃N).1),
            Or.inr he, Or.inl (by simp [Q₀])⟩
    · exact ⟨e, z, heb.symm, hbz, fun h => he (h ▸ (mem_filter.mp hzN).1),
        Or.inr he, Or.inl (by simp [Q₀])⟩
  · intro w hw
    simp only [Q₀, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨w₀, w₂, hza0, h2za.symm, h02, Or.inl (by simp [P₀]), Or.inl (by simp [P₀])⟩
    · exact ⟨w₀, w₂, h03a.symm, h32a, h02, Or.inl (by simp [P₀]), Or.inl (by simp [P₀])⟩

 


theorem ear_pin_cap (hE : EarCore G) {e x y v : α}
    (heL : e ∈ lowTri G) (hx : x ∈ core G) (hy : y ∈ core G) (hv : v ∈ core G)
    (hvx : v ≠ x) (hvy : v ≠ y)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : G.Adj x y)
    (heN : G.neighborFinset e = {x, y})
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    let d := (coreNeighbors G v).card
    let u := ((coreNeighbors G v).filter (fun w => w = x ∨ w = y)).card
    let q := min 3 (coreNeighbors G x ∩ coreNeighbors G y).card
    let low := decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
      (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))
    (coreTri G v).card ≤ pinCap d u q low := by
  classical
  dsimp only
  let N := coreNeighbors G v
  let d := N.card
  let u := (N.filter (fun w => w = x ∨ w = y)).card
  let q_raw := (coreNeighbors G x ∩ coreNeighbors G y).card
  let q := min 3 q_raw
  let low := decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
    (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))
  have he : e ∉ core G := ((mem_lowTri G).mp heL).1
  have htriv : (coreTri G v).card ≤ d.choose 2 := by
    have h1 := coreTri_arcs G v
    change 2 * (coreTri G v).card ≤ arcs N G.Adj at h1
    have h2 : arcs N G.Adj ≤ N.card * (N.card - 1) := by
      unfold arcs
      calc ∑ a ∈ N, ∑ b ∈ N, (if G.Adj a b then 1 else 0)
          ≤ ∑ a ∈ N, (N.erase a).card := by
            apply Finset.sum_le_sum; intro a ha
            calc ∑ b ∈ N, (if G.Adj a b then 1 else 0)
                = (N.filter (G.Adj a)).card := (card_filter ..).symm
              _ ≤ (N.erase a).card := card_le_card fun b hb => by
                  obtain ⟨hbN, hab⟩ := mem_filter.mp hb
                  exact mem_erase.mpr ⟨hab.ne.symm, hbN⟩
        _ = ∑ _a ∈ N, (N.card - 1) := Finset.sum_congr rfl fun a ha => card_erase_of_mem ha
        _ = N.card * (N.card - 1) := by simp
    have hch : d.choose 2 * 2 = d * (d - 1) := by
      rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self d)]
    have h12 : 2 * (coreTri G v).card ≤ d * (d - 1) := h1.trans h2
    omega
  
  have extra_of_b2 (r : α) (her : G.Adj e r) (hb2 : 2 ≤ ((lowTri G).filter (G.Adj r)).card) :
      ∃ e' ∉ core G, e' ≠ e ∧ G.Adj r e' := by
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp (show 1 < ((lowTri G).filter (G.Adj r)).card by omega)
    by_cases h1 : e₁ = e
    · subst e₁
      obtain ⟨he₂L, hre₂⟩ := mem_filter.mp he₂
      exact ⟨e₂, ((mem_lowTri G).mp he₂L).1, hne.symm, hre₂⟩
    · obtain ⟨he₁L, hre₁⟩ := mem_filter.mp he₁
      exact ⟨e₁, ((mem_lowTri G).mp he₁L).1, h1, hre₁⟩
  
  have b_pos (r : α) (her : G.Adj e r) : 1 ≤ ((lowTri G).filter (G.Adj r)).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, her.symm⟩⟩
  
  have tri_to_pair (r : α) (t : Finset α) (ht : t ∈ coreTri G r) (hvt : v ∉ t) :
      ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj r u₁ ∧ G.Adj r u₂ ∧ G.Adj u₁ u₂ := by
    obtain ⟨ht_th, hsubc⟩ := mem_filter.mp ht
    obtain ⟨ht_cl3, hrt⟩ := mem_filter.mp ht_th
    obtain ⟨ht_cl, hcard3⟩ := G.mem_cliqueFinset_iff.mp ht_cl3
    have hcard2 : (t.erase r).card = 2 := by rw [card_erase_of_mem hrt, hcard3]
    obtain ⟨a, b, hab_ne, her_eq⟩ := card_eq_two.mp hcard2
    have ha_er : a ∈ t.erase r := by rw [her_eq]; simp
    have hb_er : b ∈ t.erase r := by rw [her_eq]; simp
    have hat : a ∈ t := mem_of_mem_erase ha_er
    have hbt : b ∈ t := mem_of_mem_erase hb_er
    exact ⟨a, b, mem_erase.mpr ⟨fun h => hvt (h ▸ hat), hsubc hat⟩,
      mem_erase.mpr ⟨fun h => hvt (h ▸ hbt), hsubc hbt⟩,
      ht_cl hrt hat (ne_of_mem_erase ha_er).symm,
      ht_cl hrt hbt (ne_of_mem_erase hb_er).symm,
      ht_cl hat hbt hab_ne⟩
  
  have v_not_mem_tri (r : α) (hvr_ne : v ≠ r) (hvr : ¬ G.Adj v r) {t : Finset α} (ht : t ∈ coreTri G r) :
      v ∉ t := fun hvt => by
    obtain ⟨ht_th, _⟩ := mem_filter.mp ht
    obtain ⟨ht_cl3, hrt⟩ := mem_filter.mp ht_th
    obtain ⟨ht_cl, _⟩ := G.mem_cliqueFinset_iff.mp ht_cl3
    exact hvr (ht_cl hvt hrt hvr_ne)
  have filter_all_of_nadj (r : α) (hvr_ne : v ≠ r) (hvr : ¬ G.Adj v r) :
      ((coreTri G r).filter (fun t => v ∉ t)) = coreTri G r :=
    filter_true_of_mem fun _ ht => v_not_mem_tri r hvr_ne hvr ht
  
  have do_u1 (a b : α) (ha : a ∈ core G) (hb : b ∈ core G) (hva : v ≠ a) (hvb : v ≠ b)
      (hea : G.Adj e a) (heb : G.Adj e b) (hab : G.Adj a b) (heN' : G.neighborFinset e = {a, b})
      (hva_adj : G.Adj v a) (hvb_nadj : ¬ G.Adj v b)
      (hpair_eq : ({a, b} : Finset α) = {x, y}) :
      (coreTri G v).card ≤ pinCap d 1 q low := by
    have hq_eq : (coreNeighbors G a ∩ coreNeighbors G b).card = q_raw := by
      have : coreNeighbors G a ∩ coreNeighbors G b = coreNeighbors G x ∩ coreNeighbors G y := by
        have hax : a ∈ ({x, y} : Finset α) := hpair_eq ▸ by simp
        simp only [mem_insert, mem_singleton] at hax
        rcases hax with h1 | h1
        · subst a
          have h2 : b = y := by
            have := hpair_eq ▸ (show b ∈ ({x, b} : Finset α) by simp)
            simp only [mem_insert, mem_singleton] at this
            exact this.resolve_left hab.ne.symm
          subst b; rfl
        · subst a
          have h2 : b = x := by
            have := hpair_eq ▸ (show b ∈ ({y, b} : Finset α) by simp)
            simp only [mem_insert, mem_singleton] at this
            exact this.resolve_right hab.ne.symm
          subst b; exact inter_comm ..
      rw [this]
    have hlow_iff : low = true ↔ (G.numTrianglesAtVertex a = 2 ∧ ((lowTri G).filter (G.Adj a)).card = 1) ∨
        (G.numTrianglesAtVertex b = 2 ∧ ((lowTri G).filter (G.Adj b)).card = 1) := by
      have hax : a ∈ ({x, y} : Finset α) := hpair_eq ▸ by simp
      simp only [mem_insert, mem_singleton] at hax
      rcases hax with h1 | h1
      · subst a
        have h2 : b = y := by
          have := hpair_eq ▸ (show b ∈ ({x, b} : Finset α) by simp)
          simp only [mem_insert, mem_singleton] at this
          exact this.resolve_left hab.ne.symm
        subst b; simp [low]
      · subst a
        have h2 : b = x := by
          have := hpair_eq ▸ (show b ∈ ({y, b} : Finset α) by simp)
          simp only [mem_insert, mem_singleton] at this
          exact this.resolve_right hab.ne.symm
        subst b; simp [low, or_comm]
    
    by_cases hd3 : d ≤ 3
    · have h1 : d.choose 2 ≤ pinCap d 1 q low := by
        have hd_ge1 : 1 ≤ d := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hva_adj⟩⟩
        interval_cases d <;> (cases low <;> simp [pinCap])
      exact htriv.trans h1
    have hd4 : 4 ≤ d := by omega
    have hta := (earCore_counts_and_ears G hE ha).1
    have htb := (earCore_counts_and_ears G hE hb).1
    have hba_pos := b_pos a hea
    have hbb_pos := b_pos b heb
    have hta2 := hE.ge_two a ha
    have htb2 := hE.ge_two b hb
    
    by_cases hq_pos : 0 < q_raw
    · have hq_ne0 : q ≠ 0 := by dsimp [q]; omega
      by_cases hlow : low = true
      · have hcap : pinCap d 1 q low = 2 * d - 3 := by unfold pinCap; simp [hlow, hq_ne0]
        rw [hcap]
        exact ear_u1_qpos_cap G he ha hb hv hvb hea heb hab heN' hva_adj hvb_nadj
          (hq_eq ▸ hq_pos) (show 3 ≤ (coreNeighbors G v).card by change 3 ≤ d; omega) hnopiv hno
      · have hlow_f : low = false := Bool.eq_false_iff.mpr hlow
        have hcap : pinCap d 1 q low = 3 * (d - 1) / 2 := by unfold pinCap; simp [hlow_f, hq_ne0]
        rw [hcap]
        have hb_not_low : ¬ (G.numTrianglesAtVertex b = 2 ∧ ((lowTri G).filter (G.Adj b)).card = 1) :=
          fun h => hlow (hlow_iff.mpr (Or.inr h))
        refine ear_shortest_even_cycle_cap G he ha hb hv hva hvb hea heb hab heN' hvb_nadj hnopiv hno ?_
          (fun h0 => absurd h0 (by omega))
        intro _
        by_cases hbb2 : 2 ≤ ((lowTri G).filter (G.Adj b)).card
        · exact Or.inl (extra_of_b2 b heb hbb2)
        · right; right
          rw [filter_all_of_nadj b hvb hvb_nadj]
          have hbb1 : ((lowTri G).filter (G.Adj b)).card = 1 := by omega
          have htb3 : 3 ≤ G.numTrianglesAtVertex b := by
            by_contra! h; exact hb_not_low ⟨by omega, hbb1⟩
          omega
    
    have hq0 : q_raw = 0 := by omega
    have hq_zero : q = 0 := by simp [q, hq0]
    have hcap_le : max (if low = true then 2 * d - 3 else 3 * (d - 1) / 2) ((d - 1).choose 2 + 1) =
        pinCap d 1 q low := by unfold pinCap; simp [hq_zero]
    rw [← hcap_le]
    
    by_cases ha_exc : ((lowTri G).filter (G.Adj a)).card = 1 ∧ ∀ t ∈ coreTri G a, v ∈ t
    · exact (ear_exceptional_q0_cap G (mem_filter.mpr ⟨ha, hva_adj⟩) ha_exc.2).trans (le_max_right ..)
    
    have ha_surv : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj a e') ∨
        ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj a u₁ ∧ G.Adj a u₂ ∧ G.Adj u₁ u₂ := by
      by_cases hba2 : 2 ≤ ((lowTri G).filter (G.Adj a)).card
      · exact Or.inl (extra_of_b2 a hea hba2)
      · have hba1 : ((lowTri G).filter (G.Adj a)).card = 1 := by omega
        have hnot_all : ¬ ∀ t ∈ coreTri G a, v ∈ t := fun h => ha_exc ⟨hba1, h⟩
        push Not at hnot_all
        obtain ⟨t, ht, hvt⟩ := hnot_all
        exact Or.inr (tri_to_pair a t ht hvt)
    
    have hb_surv : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj b e') ∨
        ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj b u₁ ∧ G.Adj b u₂ ∧ G.Adj u₁ u₂ := by
      by_cases hbb2 : 2 ≤ ((lowTri G).filter (G.Adj b)).card
      · exact Or.inl (extra_of_b2 b heb hbb2)
      · have hpos : 0 < (coreTri G b).card := by omega
        obtain ⟨t, ht⟩ := card_pos.mp hpos
        exact Or.inr (tri_to_pair b t ht (v_not_mem_tri b hvb hvb_nadj ht))
    
    have hL_le : 3 * (d - 1) / 2 ≤ max (if low = true then 2 * d - 3 else 3 * (d - 1) / 2) ((d - 1).choose 2 + 1) := by
      cases low
      · simp
      · simp only [↓reduceIte]; exact (by omega : 3 * (d - 1) / 2 ≤ 2 * d - 3).trans (le_max_left ..)
    
    by_cases hb_two : 2 ≤ ((lowTri G).filter (G.Adj b)).card ∨ 2 ≤ (coreTri G b).card
    · refine (ear_shortest_even_cycle_cap G he ha hb hv hva hvb hea heb hab heN' hvb_nadj hnopiv hno ?_ ?_).trans hL_le
      · intro _
        rcases hb_two with hbb2 | hct2
        · exact Or.inl (extra_of_b2 b heb hbb2)
        · right; right; rw [filter_all_of_nadj b hvb hvb_nadj]; exact hct2
      · intro _; exact ⟨ha_surv, hb_surv, fun h => absurd hva_adj h⟩
    
    push Not at hb_two
    have hbb1 : ((lowTri G).filter (G.Adj b)).card = 1 := by omega
    have hctb1 : (coreTri G b).card = 1 := by omega
    have htb_eq2 : G.numTrianglesAtVertex b = 2 := by omega
    have hlow_t : low = true := hlow_iff.mpr (Or.inr ⟨htb_eq2, hbb1⟩)
    rw [hlow_t]; simp only [↓reduceIte]
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (coreTri G b).card by omega)
    obtain ⟨u₁, u₂, hu₁W, hu₂W, hbu₁, hbu₂, hu₁₂⟩ := tri_to_pair b t ht (v_not_mem_tri b hvb hvb_nadj ht)
    by_cases hfree : u₁ ∉ N ∧ u₂ ∉ N
    · 
      have hcap_le' : 3 * (d - 1) / 2 ≤ max (2 * d - 3) ((d - 1).choose 2 + 1) := by omega
      refine (ear_shortest_even_cycle_cap G he ha hb hv hva hvb hea heb hab heN' hvb_nadj hnopiv hno ?_ ?_).trans hcap_le'
      · intro _; exact Or.inr (Or.inl ⟨u₁, u₂, hu₁W, hu₂W, hfree.1, hfree.2, hbu₁, hbu₂, hu₁₂⟩)
      · intro _; exact ⟨ha_surv, hb_surv, fun h => absurd hva_adj h⟩
    · 
      have hex_z : ∃ z ∈ N, z ≠ a ∧ G.Adj b z := by
        have hnot_a (u w : α) (hwW : w ∈ (core G).erase v) (hbw : G.Adj b w) (huw : G.Adj u w) (hua : u = a) : False := by
          subst u
          have hmem : w ∈ coreNeighbors G a ∩ coreNeighbors G b :=
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_of_mem_erase hwW, huw⟩, mem_filter.mpr ⟨mem_of_mem_erase hwW, hbw⟩⟩
          have := card_pos.mpr ⟨w, hmem⟩; omega
        by_cases hu₁N : u₁ ∈ N
        · exact ⟨u₁, hu₁N, hnot_a u₁ u₂ hu₂W hbu₂ hu₁₂, hbu₁⟩
        · have hu₂N : u₂ ∈ N := by_contra fun h => hfree ⟨hu₁N, h⟩
          exact ⟨u₂, hu₂N, hnot_a u₂ u₁ hu₁W hbu₁ hu₁₂.symm, hbu₂⟩
      obtain ⟨z, hzN, hza, hbz⟩ := hex_z
      exact split_EarPinCap_ear_u1_q0_dense_contra G he ha hb hv hva hvb hea heb hab heN' hva_adj hvb_nadj
        hd4 hzN hza hbz hnopiv hno
  
  change (coreTri G v).card ≤ pinCap d u q low
  by_cases hvx_adj : G.Adj v x
  · by_cases hvy_adj : G.Adj v y
    · 
      have hu2 : u = 2 := by
        have hfilt : N.filter (fun w => w = x ∨ w = y) = {x, y} := by
          ext w; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl)
            · exact ⟨mem_filter.mpr ⟨hx, hvx_adj⟩, Or.inl rfl⟩
            · exact ⟨mem_filter.mpr ⟨hy, hvy_adj⟩, Or.inr rfl⟩
        dsimp [u]; rw [hfilt, card_pair hxy.ne]
      rw [hu2]
      have hq_ge1 : 1 ≤ q_raw :=
        card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨hv, hvx_adj.symm⟩, mem_filter.mpr ⟨hv, hvy_adj.symm⟩⟩⟩
      by_cases hq1 : q_raw = 1
      · have hq_eq1 : q = 1 := by simp [q, hq1]
        rw [hq_eq1]; unfold pinCap; simp only [↓reduceIte]
        exact ear_u2_q1_cap G hv (mem_filter.mpr ⟨hx, hvx_adj⟩) (mem_filter.mpr ⟨hy, hvy_adj⟩) hxy.ne hq1
      by_cases hq2 : q_raw = 2
      · have hq_eq2 : q = 2 := by simp [q, hq2]
        rw [hq_eq2]; unfold pinCap; simp only [↓reduceIte, OfNat.ofNat_ne_one]
        exact ear_u2_q2_cap G he hx hy hv hex hey hxy heN hvx_adj hvy_adj hq2 hnopiv hno
      · have hq3 : 3 ≤ q_raw := by omega
        have hq_eq3 : q = 3 := by dsimp [q]; omega
        rw [hq_eq3]; unfold pinCap; simp only [↓reduceIte, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
        exact ear_u2_q3_cap G he hx hy hv hex hey hxy heN hvx_adj hvy_adj hq3 hnopiv hno
    · 
      have hu1 : u = 1 := by
        have hfilt : N.filter (fun w => w = x ∨ w = y) = {x} := by
          ext w; simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hwN, rfl | rfl⟩; rfl; exact absurd (mem_filter.mp hwN).2 hvy_adj
          · rintro rfl; exact ⟨mem_filter.mpr ⟨hx, hvx_adj⟩, Or.inl rfl⟩
        dsimp [u]; rw [hfilt, card_singleton]
      rw [hu1]
      exact do_u1 x y hx hy hvx hvy hex hey hxy heN hvx_adj hvy_adj rfl
  · by_cases hvy_adj : G.Adj v y
    · 
      have hu1 : u = 1 := by
        have hfilt : N.filter (fun w => w = x ∨ w = y) = {y} := by
          ext w; simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hwN, rfl | rfl⟩; exact absurd (mem_filter.mp hwN).2 hvx_adj; rfl
          · rintro rfl; exact ⟨mem_filter.mpr ⟨hy, hvy_adj⟩, Or.inr rfl⟩
        dsimp [u]; rw [hfilt, card_singleton]
      rw [hu1]
      exact do_u1 y x hy hx hvy hvx hey hex hxy.symm (by rw [heN, pair_comm]) hvy_adj hvx_adj (pair_comm y x)
    · 
      have hu0 : u = 0 := by
        have hfilt : N.filter (fun w => w = x ∨ w = y) = ∅ := by
          ext w; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hwN hxyw
          rcases hxyw with rfl | rfl
          · exact hvx_adj (mem_filter.mp hwN).2
          · exact hvy_adj (mem_filter.mp hwN).2
        dsimp [u]; rw [hfilt, card_empty]
      rw [hu0]
      have hcap0 : pinCap d 0 q low = 3 * (d - 1) / 2 := by unfold pinCap; simp
      rw [hcap0]
      refine ear_shortest_even_cycle_cap G he hx hy hv hvx hvy hex hey hxy heN hvy_adj hnopiv hno
        (fun h => absurd h hvx_adj) ?_
      intro _
      have htx := (earCore_counts_and_ears G hE hx).1
      have hty := (earCore_counts_and_ears G hE hy).1
      have hbx_pos := b_pos x hex
      have hby_pos := b_pos y hey
      have htx2 := hE.ge_two x hx
      have hty2 := hE.ge_two y hy
      have hxs : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj x e') ∨
          ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj x u₁ ∧ G.Adj x u₂ ∧ G.Adj u₁ u₂ := by
        by_cases hbx2 : 2 ≤ ((lowTri G).filter (G.Adj x)).card
        · exact Or.inl (extra_of_b2 x hex hbx2)
        · obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (coreTri G x).card by omega)
          exact Or.inr (tri_to_pair x t ht (v_not_mem_tri x hvx hvx_adj ht))
      have hys : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj y e') ∨
          ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj y u₁ ∧ G.Adj y u₂ ∧ G.Adj u₁ u₂ := by
        by_cases hby2 : 2 ≤ ((lowTri G).filter (G.Adj y)).card
        · exact Or.inl (extra_of_b2 y hey hby2)
        · obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (coreTri G y).card by omega)
          exact Or.inr (tri_to_pair y t ht (v_not_mem_tri y hvy hvy_adj ht))
      refine ⟨hxs, hys, fun _ => ?_⟩
      have hne_t : G.numTrianglesAtVertex x ≠ G.numTrianglesAtVertex y := fun h =>
        hxy.ne (hE.inj_counts hx hy h)
      by_cases htx3 : 3 ≤ G.numTrianglesAtVertex x
      · left
        by_cases hbx2 : 2 ≤ ((lowTri G).filter (G.Adj x)).card
        · exact Or.inl (extra_of_b2 x hex hbx2)
        · right; right; rw [filter_all_of_nadj x hvx hvx_adj]; omega
      · right
        have hty3 : 3 ≤ G.numTrianglesAtVertex y := by omega
        by_cases hby2 : 2 ≤ ((lowTri G).filter (G.Adj y)).card
        · exact Or.inl (extra_of_b2 y hey hby2)
        · right; right; rw [filter_all_of_nadj y hvy hvy_adj]; omega

end WrittenOnTheWallII.GraphConjecture384b
