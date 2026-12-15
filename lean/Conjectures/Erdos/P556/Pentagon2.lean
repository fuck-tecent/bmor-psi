import Conjectures.Erdos.P556.Pentagon1
import Mathlib
-- Adapted from @Oceanswave, Open Math Agents, dd4c89f5 (Apache-2.0).
-- Reorganized for 4.36, using a graph cover. Credits and license in P556.

namespace Erdos556C5
open SimpleGraph Finset
open scoped SimpleGraph
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma four_mindeg2_has_c4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hSc : S.card = 4) (hmin : ∀ u ∈ S, 2 ≤ (G.neighborFinset u ∩ S).card) :
    ∃ v1 v2 v3 v4 : V, v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧
      S = {v1, v2, v3, v4} ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧ G.Adj v4 v1 := by
  classical
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨u2, hu2m⟩ := Finset.card_pos.mp (by have := hmin u1 hu1; omega : 0 < (G.neighborFinset u1 ∩ S).card)
  have hu2 : u2 ∈ S := (Finset.mem_inter.mp hu2m).2
  have he12 : G.Adj u1 u2 := (SimpleGraph.mem_neighborFinset G u1 u2).mp (Finset.mem_inter.mp hu2m).1
  have h12 : u1 ≠ u2 := G.ne_of_adj he12
  have hremc : ((S.erase u1).erase u2).card = 2 := by
    have h1 := Finset.card_erase_add_one hu1
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12.symm, hu2⟩)
    omega
  obtain ⟨a, b, hab, hremeq⟩ := Finset.card_eq_two.mp hremc
  have ha_er : a ∈ (S.erase u1).erase u2 := by rw [hremeq]; simp
  have hb_er : b ∈ (S.erase u1).erase u2 := by rw [hremeq]; simp
  have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
  have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
  have ha1 : a ≠ u1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha_er)
  have ha2 : a ≠ u2 := Finset.ne_of_mem_erase ha_er
  have hb1 : b ≠ u1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb_er)
  have hb2 : b ≠ u2 := Finset.ne_of_mem_erase hb_er
  have hSeq : S = {u1, u2, a, b} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_cases hx1 : x = u1
      · simp [hx1]
      · by_cases hx2 : x = u2
        · simp [hx2]
        · have hx_er : x ∈ (S.erase u1).erase u2 :=
            Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩
          rw [hremeq] at hx_er
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_er ⊢
          rcases hx_er with rfl | rfl <;> simp
    · rw [Finset.card_insert_of_notMem (by simp [h12, ha1.symm, hb1.symm]),
        Finset.card_insert_of_notMem (by simp [ha2.symm, hb2.symm]),
        Finset.card_pair hab, hSc]
  have hdeg_other : ∀ x y1 y2 y3 : V, x ∈ S → S = {x, y1, y2, y3} →
      x ≠ y1 → x ≠ y2 → x ≠ y3 → y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
      (G.Adj x y1 ∧ G.Adj x y2) ∨ (G.Adj x y1 ∧ G.Adj x y3) ∨ (G.Adj x y2 ∧ G.Adj x y3) := by
    intro x y1 y2 y3 hx hS' h1 h2 h3 _ _ _
    have hd2 := hmin x hx
    by_contra hno
    push Not at hno
    have hsub : G.neighborFinset x ∩ S ⊆ {y1, y2, y3} := by
      intro z hz; have hz' := Finset.mem_inter.mp hz
      have hxz := (SimpleGraph.mem_neighborFinset G x z).mp hz'.1
      rw [hS'] at hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
      rcases hz'.2 with rfl | rfl | rfl | rfl
      · exact False.elim (G.ne_of_adj hxz rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset x ∩ S).card)
    have hm1 := hsub hw1; have hm2 := hsub hw2
    have e1 := (SimpleGraph.mem_neighborFinset G x w1).mp (Finset.mem_inter.mp hw1).1
    have e2 := (SimpleGraph.mem_neighborFinset G x w2).mp (Finset.mem_inter.mp hw2).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl
    · exact hw12 rfl
    · exact hno.1 e1 e2
    · exact hno.2.1 e1 e2
    · exact hno.1 e2 e1
    · exact hw12 rfl
    · exact hno.2.2 e1 e2
    · exact hno.2.1 e2 e1
    · exact hno.2.2 e2 e1
    · exact hw12 rfl
  have hS_a : S = {a, u1, u2, b} := hSeq.trans (quad_cabd u1 u2 a b)
  have hS_b : S = {b, u1, u2, a} := hSeq.trans (quad_dabc u1 u2 a b)
  have hS_u2 : S = {u2, u1, a, b} := hSeq.trans (quad_bacd u1 u2 a b)
  by_cases heab : G.Adj a b
  ·
    have h1 := hdeg_other u1 u2 a b hu1 hSeq h12 ha1.symm hb1.symm ha2.symm hb2.symm hab
    have h2 := hdeg_other u2 u1 a b hu2 hS_u2 h12.symm ha2.symm hb2.symm ha1.symm hb1.symm hab
    have hb_deg := hdeg_other b u1 u2 a hbS hS_b hb1 hb2 hab.symm h12 ha1.symm ha2.symm
    have ha_deg := hdeg_other a u1 u2 b haS hS_a ha1 ha2 hab h12 hb1.symm hb2.symm
    by_cases h1a_2b : G.Adj u1 a ∧ G.Adj u2 b
    · exact ⟨u1, u2, b, a, h12, hb1.symm, ha1.symm, hb2.symm, ha2.symm, hab.symm,
        hSeq.trans (quad_abdc u1 u2 a b), he12, h1a_2b.2, heab.symm, h1a_2b.1.symm⟩
    · by_cases h1b_2a : G.Adj u1 b ∧ G.Adj u2 a
      · refine ⟨u1, u2, a, b, h12, ha1.symm, hb1.symm, ha2.symm, hb2.symm, hab, hSeq, he12, h1b_2a.2, heab, h1b_2a.1.symm⟩
      ·
        exfalso
        push Not at h1a_2b h1b_2a
        rcases hb_deg with ⟨hbu1, _⟩ | ⟨hbu1, _⟩ | ⟨hbu2, _⟩
        · have hnot2a : ¬ G.Adj u2 a := h1b_2a hbu1.symm
          rcases ha_deg with ⟨hau1, hau2⟩ | ⟨hau1, _⟩ | ⟨hau2, _⟩
          · exact hnot2a hau2.symm
          · rcases h2 with ⟨_, h2a⟩ | ⟨_, h2b⟩ | ⟨h2a, _⟩
            · exact hnot2a h2a
            · exact h1a_2b hau1.symm h2b
            · exact hnot2a h2a
          · exact hnot2a hau2.symm
        · have hnot2a : ¬ G.Adj u2 a := h1b_2a hbu1.symm
          rcases ha_deg with ⟨hau1, hau2⟩ | ⟨hau1, _⟩ | ⟨hau2, _⟩
          · exact hnot2a hau2.symm
          · rcases h2 with ⟨_, h2a⟩ | ⟨_, h2b⟩ | ⟨h2a, _⟩
            · exact hnot2a h2a
            · exact h1a_2b hau1.symm h2b
            · exact hnot2a h2a
          · exact hnot2a hau2.symm
        · have hnot1a : ¬ G.Adj u1 a := fun h => h1a_2b h hbu2.symm
          rcases ha_deg with ⟨hau1, _⟩ | ⟨hau1, _⟩ | ⟨hau2, _⟩
          · exact hnot1a hau1.symm
          · exact hnot1a hau1.symm
          · rcases h1 with ⟨_, h1a⟩ | ⟨_, h1b⟩ | ⟨h1a, _⟩
            · exact hnot1a h1a
            · exact h1b_2a h1b hau2.symm
            · exact hnot1a h1a
  ·
    have ha_deg := hdeg_other a u1 u2 b haS hS_a ha1 ha2 hab h12 hb1.symm hb2.symm
    have hb_deg := hdeg_other b u1 u2 a hbS hS_b hb1 hb2 hab.symm h12 ha1.symm ha2.symm
    have ha12 : G.Adj a u1 ∧ G.Adj a u2 := by
      rcases ha_deg with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact False.elim (heab h)
      · exact False.elim (heab h)
    have hb12 : G.Adj b u1 ∧ G.Adj b u2 := by
      rcases hb_deg with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact False.elim (heab h.symm)
      · exact False.elim (heab h.symm)
    exact ⟨u1, a, u2, b, ha1.symm, h12, hb1.symm, ha2, hab, hb2.symm,
      hSeq.trans (quad_acbd u1 u2 a b), ha12.1.symm, ha12.2, hb12.2.symm, hb12.1⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma bad_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A0 B2s : Finset V}
    (hdeg2 : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card)
    {u1 u2 : V}
    (hdisj_edge : ∀ b1 ∈ B2s, ∀ b2 ∈ B2s, b1 ≠ b2 → G.Adj u1 b1 → G.Adj u2 b2 →
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0))
    (hT1ne : (G.neighborFinset u1 ∩ B2s).Nonempty)
    (hT2ne : (G.neighborFinset u2 ∩ B2s).Nonempty)
    (hTge2 : 2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card) :
    let T1 := G.neighborFinset u1 ∩ B2s
    let T2 := G.neighborFinset u2 ∩ B2s
    let p := (T1 \ T2).card
    let qv := (T2 \ T1).card
    let r := (T1 ∩ T2).card
    let m := p + qv + r
    let k := r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0)
    let mx := max p (max qv 1)
    T1.card + T2.card = m + r ∧ m ≤ B2s.card ∧ 2 ≤ m ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
      2 ≤ k ∧ 2 * k ≤ A0.card ∧
      crossSum G B2s A0 + m * A0.card + 2 * k * mx ≤ B2s.card * A0.card + mx * A0.card + 2 * m := by
  classical
  intro T1 T2 p qv r m k mx
  let P := T1 \ T2
  let Q := T2 \ T1
  let R := T1 ∩ T2
  let T := T1 ∪ T2
  have hT1_split : P ∪ R = T1 := by
    ext x; simp only [P, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hT2_split : Q ∪ R = T2 := by
    ext x; simp only [Q, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdPR : Disjoint P R := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdQR : Disjoint Q R := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hdPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hT1c : T1.card = p + r := by rw [← hT1_split, Finset.card_union_of_disjoint hdPR]
  have hT2c : T2.card = qv + r := by rw [← hT2_split, Finset.card_union_of_disjoint hdQR]
  have hTsplit : P ∪ (Q ∪ R) = T := by
    ext x; simp only [P, Q, R, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hTc : T.card = m := by
    rw [← hTsplit, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdPQ, hdPR⟩),
      Finset.card_union_of_disjoint hdQR]
    dsimp only [P, Q, R, p, qv, r, m]
    omega
  have hTB2s : T ⊆ B2s := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hm_le : m ≤ B2s.card := by rw [← hTc]; exact Finset.card_le_card hTB2s
  have h1pr : 1 ≤ p + r := by rw [← hT1c]; exact Finset.card_pos.mpr hT1ne
  have h1qr : 1 ≤ qv + r := by rw [← hT2c]; exact Finset.card_pos.mpr hT2ne
  have hm_ge2 : 2 ≤ m := by rw [← hTc]; exact hTge2
  have hk_ge2 : 2 ≤ k := by
    dsimp only [k]
    by_cases hp : 0 < p <;> by_cases hq : 0 < qv <;> simp only [hp, hq, if_true, if_false] <;> omega
  let grp : Fin 2 ⊕ V → Finset V := fun
    | Sum.inl 0 => P
    | Sum.inl 1 => Q
    | Sum.inr b => {b}
  let J0 : Finset (Fin 2 ⊕ V) := if 0 < p then {Sum.inl 0} else ∅
  let J1 : Finset (Fin 2 ⊕ V) := if 0 < qv then {Sum.inl 1} else ∅
  let J2 : Finset (Fin 2 ⊕ V) := R.image Sum.inr
  let J : Finset (Fin 2 ⊕ V) := J0 ∪ (J1 ∪ J2)
  have hdJ01 : Disjoint J0 J1 := by
    rw [Finset.disjoint_left]; intro x h0 h1
    dsimp only [J0, J1] at h0 h1
    split_ifs at h0 h1
    · rw [Finset.mem_singleton] at h0 h1; rw [h0] at h1
      exact absurd (Sum.inl.inj h1) (by decide)
    · exact Finset.notMem_empty x h1
    · exact Finset.notMem_empty x h0
    · exact Finset.notMem_empty x h0
  have hdJ02 : Disjoint J0 J2 := by
    rw [Finset.disjoint_left]; intro x h0 h2
    dsimp only [J0, J2] at h0 h2
    split_ifs at h0
    · rw [Finset.mem_singleton] at h0; subst x
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩; cases hb
    · exact Finset.notMem_empty x h0
  have hdJ12 : Disjoint J1 J2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    dsimp only [J1, J2] at h1 h2
    split_ifs at h1
    · rw [Finset.mem_singleton] at h1; subst x
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩; cases hb
    · exact Finset.notMem_empty x h1
  have hJc : J.card = k := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdJ01, hdJ02⟩)
    have h2 := Finset.card_union_of_disjoint hdJ12
    have hc0 : J0.card = if 0 < p then 1 else 0 := by dsimp only [J0]; split_ifs <;> simp
    have hc1 : J1.card = if 0 < qv then 1 else 0 := by dsimp only [J1]; split_ifs <;> simp
    have hc2 : J2.card = r := Finset.card_image_of_injective R (fun _ _ h => Sum.inr.inj h)
    dsimp only [J, k]; omega
  have hJne : ∀ j ∈ J, (grp j).Nonempty := by
    intro j hj
    simp only [J, J0, J1, J2, Finset.mem_union] at hj
    rcases hj with h0 | h1 | h2
    · split_ifs at h0 with hp
      · rw [Finset.mem_singleton] at h0; subst j; exact Finset.card_pos.mp hp
      · exact False.elim (Finset.notMem_empty j h0)
    · split_ifs at h1 with hq
      · rw [Finset.mem_singleton] at h1; subst j; exact Finset.card_pos.mp hq
      · exact False.elim (Finset.notMem_empty j h1)
    · rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
      exact Finset.singleton_nonempty b
  have hJdisj : (J : Set (Fin 2 ⊕ V)).PairwiseDisjoint grp := by
    intro i hi j hj hij
    have hi' : i = Sum.inl 0 ∨ i = Sum.inl 1 ∨ ∃ b ∈ R, i = Sum.inr b := by
      simp only [Finset.mem_coe, J, J0, J1, J2, Finset.mem_union] at hi
      rcases hi with h0 | h1 | h2
      · split_ifs at h0; exact Or.inl (Finset.mem_singleton.mp h0); exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1; exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)); exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    have hj' : j = Sum.inl 0 ∨ j = Sum.inl 1 ∨ ∃ b ∈ R, j = Sum.inr b := by
      simp only [Finset.mem_coe, J, J0, J1, J2, Finset.mem_union] at hj
      rcases hj with h0 | h1 | h2
      · split_ifs at h0; exact Or.inl (Finset.mem_singleton.mp h0); exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1; exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)); exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    rcases hi' with rfl | rfl | ⟨b1, hb1R, rfl⟩ <;> rcases hj' with rfl | rfl | ⟨b2, hb2R, rfl⟩
    · exact False.elim (hij rfl)
    · exact hdPQ
    · exact Finset.disjoint_singleton_right.mpr (fun h => Finset.disjoint_left.mp hdPR h hb2R)
    · exact hdPQ.symm
    · exact False.elim (hij rfl)
    · exact Finset.disjoint_singleton_right.mpr (fun h => Finset.disjoint_left.mp hdQR h hb2R)
    · exact Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp hdPR h hb1R)
    · exact Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp hdQR h hb1R)
    · dsimp only [grp]
      exact Finset.disjoint_singleton_left.mpr (by rw [Finset.mem_singleton]; intro h; exact hij (congrArg Sum.inr h))
  have hJcov : J.biUnion grp = T := by
    ext x
    simp only [Finset.mem_biUnion, ← hTsplit, Finset.mem_union]
    constructor
    · rintro ⟨j, hj, hxj⟩
      simp only [J, J0, J1, J2, Finset.mem_union] at hj
      rcases hj with h0 | h1 | h2
      · split_ifs at h0
        · rw [Finset.mem_singleton] at h0; subst j; exact Or.inl hxj
        · exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1
        · rw [Finset.mem_singleton] at h1; subst j; exact Or.inr (Or.inl hxj)
        · exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩
        rw [Finset.mem_singleton] at hxj; subst x; exact Or.inr (Or.inr hb)
    · rintro (hxP | hxQ | hxR)
      · have hp : 0 < p := Finset.card_pos.mpr ⟨x, hxP⟩
        exact ⟨Sum.inl 0, Finset.mem_union_left _ (by simp [J0, hp]), hxP⟩
      · have hq : 0 < qv := Finset.card_pos.mpr ⟨x, hxQ⟩
        exact ⟨Sum.inl 1, Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [J1, hq])), hxQ⟩
      · exact ⟨Sum.inr x, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxR)),
          Finset.mem_singleton_self x⟩
  have hJpair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ b1 ∈ grp i, ∀ b2 ∈ grp j,
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0) := by
    intro i hi j hj hij b1 hb1 b2 hb2
    have hb12 : b1 ≠ b2 := fun h => Finset.disjoint_left.mp (hJdisj hi hj hij) hb1 (h ▸ hb2)
    have hP1 : ∀ b ∈ P, b ∈ B2s ∧ G.Adj u1 b := fun b hb =>
      let h := Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1
      ⟨h.2, (SimpleGraph.mem_neighborFinset G u1 b).mp h.1⟩
    have hQ2 : ∀ b ∈ Q, b ∈ B2s ∧ G.Adj u2 b := fun b hb =>
      let h := Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1
      ⟨h.2, (SimpleGraph.mem_neighborFinset G u2 b).mp h.1⟩
    have hR12 : ∀ b ∈ R, b ∈ B2s ∧ G.Adj u1 b ∧ G.Adj u2 b := fun b hb =>
      let h1 := Finset.mem_inter.mp (Finset.mem_inter.mp hb).1
      let h2 := Finset.mem_inter.mp (Finset.mem_inter.mp hb).2
      ⟨h1.2, (SimpleGraph.mem_neighborFinset G u1 b).mp h1.1, (SimpleGraph.mem_neighborFinset G u2 b).mp h2.1⟩
    have hi' : i = Sum.inl 0 ∨ i = Sum.inl 1 ∨ ∃ b ∈ R, i = Sum.inr b := by
      simp only [J, J0, J1, J2, Finset.mem_union] at hi
      rcases hi with h0 | h1 | h2
      · split_ifs at h0; exact Or.inl (Finset.mem_singleton.mp h0); exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1; exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)); exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    have hj' : j = Sum.inl 0 ∨ j = Sum.inl 1 ∨ ∃ b ∈ R, j = Sum.inr b := by
      simp only [J, J0, J1, J2, Finset.mem_union] at hj
      rcases hj with h0 | h1 | h2
      · split_ifs at h0; exact Or.inl (Finset.mem_singleton.mp h0); exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1; exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)); exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    rcases hi' with rfl | rfl | ⟨c1, hc1R, rfl⟩ <;> rcases hj' with rfl | rfl | ⟨c2, hc2R, rfl⟩
    · exact False.elim (hij rfl)
    · exact hdisj_edge b1 (hP1 b1 hb1).1 b2 (hQ2 b2 hb2).1 hb12 (hP1 b1 hb1).2 (hQ2 b2 hb2).2
    · rw [Finset.mem_singleton] at hb2; subst b2
      exact hdisj_edge b1 (hP1 b1 hb1).1 c2 (hR12 c2 hc2R).1 hb12 (hP1 b1 hb1).2 (hR12 c2 hc2R).2.2
    · exact (hdisj_edge b2 (hP1 b2 hb2).1 b1 (hQ2 b1 hb1).1 hb12.symm (hP1 b2 hb2).2 (hQ2 b1 hb1).2).symm
    · exact False.elim (hij rfl)
    · rw [Finset.mem_singleton] at hb2; subst b2
      exact (hdisj_edge c2 (hR12 c2 hc2R).1 b1 (hQ2 b1 hb1).1 hb12.symm (hR12 c2 hc2R).2.1 (hQ2 b1 hb1).2).symm
    · rw [Finset.mem_singleton] at hb1; subst b1
      exact (hdisj_edge b2 (hP1 b2 hb2).1 c1 (hR12 c1 hc1R).1 hb12.symm (hP1 b2 hb2).2 (hR12 c1 hc1R).2.2).symm
    · rw [Finset.mem_singleton] at hb1; subst b1
      exact hdisj_edge c1 (hR12 c1 hc1R).1 b2 (hQ2 b2 hb2).1 hb12 (hR12 c1 hc1R).2.1 (hQ2 b2 hb2).2
    · rw [Finset.mem_singleton] at hb1 hb2; subst b1; subst b2
      exact hdisj_edge c1 (hR12 c1 hc1R).1 c2 (hR12 c2 hc2R).1 hb12 (hR12 c1 hc1R).2.1 (hR12 c2 hc2R).2.2
  have hJM : ∀ j ∈ J, (grp j).card ≤ mx := by
    intro j hj
    simp only [J, J0, J1, J2, Finset.mem_union] at hj
    rcases hj with h0 | h1 | h2
    · split_ifs at h0
      · rw [Finset.mem_singleton] at h0; subst j; dsimp only [grp, P, mx, p]; omega
      · exact False.elim (Finset.notMem_empty _ h0)
    · split_ifs at h1
      · rw [Finset.mem_singleton] at h1; subst j; dsimp only [grp, Q, mx, qv]; omega
      · exact False.elim (Finset.notMem_empty _ h1)
    · rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
      dsimp only [grp, mx]; simp only [Finset.card_singleton]; omega
  obtain ⟨h2k, hbound⟩ := disjoint_group_edge_bound hTB2s (fun b hb => hdeg2 b (hTB2s hb))
    grp hJne hJdisj hJcov hJpair hJM
  rw [hJc] at h2k hbound
  rw [hTc] at hbound
  exact ⟨by omega, hm_le, hm_ge2, h1pr, h1qr, hk_ge2, h2k, hbound⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b0_case_A1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {B2s B2p B1 B0 U Q : Finset V}
    (hdisj_02s : Disjoint B0 B2s) (hdisj_001 : Disjoint B0 B1) (hdisj_2s1 : Disjoint B2s B1)
    {d : ℕ} (hdeg_B0 : ∀ u ∈ B0,
      (G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card +
        (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card ≤ d)
    (hno_empty_B2_6 : B2s.card = 6 → B2p.card = 0 → ∀ u ∈ B0, 0 < (G.neighborFinset u ∩ B2s).card)
    (he0_pos : 1 ≤ edgeCount G B0)
    (hUB0 : U ⊆ B0) (hQB0 : Q ⊆ B0) (hUQ : Disjoint U Q) (hUQu : U ∪ Q = B0)
    (hQ_def : Q = B0 \ U)
    (hQ_y0 : ∀ q ∈ Q, (G.neighborFinset q ∩ B2s).card = 0)
    (hy_eq_U : crossSum G B0 B2s = crossSum G U B2s)
    (hUind : IsIndepOn G U) :
    let e0 := edgeCount G B0
    let y := crossSum G B0 B2s
    let z := crossSum G B0 B2p
    let w := crossSum G B0 B1
    let b2s := B2s.card
    let b2p := B2p.card
    let b1 := B1.card
    let b0 := B0.card
    ∃ u_cnt eU : ℕ, u_cnt < b0 ∧
      e0 ≤ u_cnt * (b0 - u_cnt) + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
      ¬ (b2s = 6 ∧ b2p = 0) ∧
      e0 ≤ eU + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
      y ≤ u_cnt * b2s ∧ y + eU ≤ u_cnt * d ∧
      y + z + w + eU ≤ u_cnt * d + (b0 - u_cnt) * (b2p + b1) ∧
      ((b0 = 3 ∧ e0 = 2 ∧ u_cnt = 2) → (y ≤ b2s ∨ w ≤ 2 * b1)) := by
  intro e0 y z w b2s b2p b1 b0
  have hQc : Q.card = b0 - U.card := by rw [hQ_def]; exact Finset.card_sdiff_of_subset hUB0
  have hUlt : U.card < b0 := by
    by_contra hge
    have hUeq : U = B0 := Finset.eq_of_subset_of_card_le hUB0 (by dsimp only [b0] at hge; omega)
    have h0 : e0 = 0 := (edgeCount_eq_zero_iff G B0).mpr (hUeq ▸ hUind)
    dsimp only [e0] at h0; omega
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega : 0 < Q.card)
  have hnot60 : ¬ (b2s = 6 ∧ b2p = 0) := by
    rintro ⟨h6, h0⟩
    obtain ⟨q, hq⟩ := hQne
    have := hno_empty_B2_6 h6 h0 q (hQB0 hq)
    have := hQ_y0 q hq
    omega
  have heU_eq : e0 = crossSum G U Q + edgeCount G Q := by
    dsimp only [e0]
    rw [← hUQu, edgeCount_union G hUQ, (edgeCount_eq_zero_iff G U).mpr hUind, zero_add]
    omega
  have heQ_le : edgeCount G Q ≤ (b0 - U.card) * (b0 - U.card - 1) / 2 := by
    have := two_mul_edgeCount_le G Q; rw [hQc] at this; omega
  have hcross_UQ_le : crossSum G U Q ≤ U.card * (b0 - U.card) := by
    have := crossSum_le_mul G U Q; rwa [hQc] at this
  have hy_le : y ≤ U.card * b2s := by dsimp only [y]; rw [hy_eq_U]; exact crossSum_le_mul G U B2s
  have hsumU : crossSum G U Q + y + crossSum G U B2p + crossSum G U B1 ≤ U.card * d := by
    dsimp only [y]; rw [hy_eq_U]
    have h1 : ∀ u ∈ U, (G.neighborFinset u ∩ B0).card = (G.neighborFinset u ∩ Q).card := by
      intro u hu
      congr 1; ext v
      rw [hQ_def]
      simp only [Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨huv, hvB0⟩; exact ⟨huv, hvB0, fun hvU => hUind u hu v hvU huv⟩
      · rintro ⟨huv, hvB0, _⟩; exact ⟨huv, hvB0⟩
    unfold crossSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ u ∈ U, (((G.neighborFinset u ∩ Q).card + (G.neighborFinset u ∩ B2s).card) +
            (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card)
        ≤ ∑ _u ∈ U, d := Finset.sum_le_sum fun u hu => by
          have := hdeg_B0 u (hUB0 hu); rw [h1 u hu] at this; omega
      _ = U.card * d := by simp
  have hQ_zw : crossSum G Q B2p + crossSum G Q B1 ≤ (b0 - U.card) * (b2p + b1) := by
    have h1 : crossSum G Q B2p ≤ Q.card * b2p := crossSum_le_mul G Q B2p
    have h2 : crossSum G Q B1 ≤ Q.card * b1 := crossSum_le_mul G Q B1
    rw [hQc] at h1 h2
    have : (b0 - U.card) * b2p + (b0 - U.card) * b1 = (b0 - U.card) * (b2p + b1) := by ring
    omega
  have hz_split : z = crossSum G U B2p + crossSum G Q B2p := by
    dsimp only [z]; rw [← hUQu, crossSum_union_left G hUQ]
  have hw_split : w = crossSum G U B1 + crossSum G Q B1 := by
    dsimp only [w]; rw [← hUQu, crossSum_union_left G hUQ]
  refine ⟨U.card, crossSum G U Q, hUlt, by omega, hnot60, by omega, hy_le, by omega, by omega, ?_⟩
  rintro ⟨hb3, he2, hUc2⟩
  obtain ⟨u1, u2, hu12, hUeq⟩ := Finset.card_eq_two.mp hUc2
  have hQc1 : Q.card = 1 := by omega
  obtain ⟨u3, hQeq⟩ := Finset.card_eq_one.mp hQc1
  have hu1U : u1 ∈ U := by rw [hUeq]; simp
  have hu2U : u2 ∈ U := by rw [hUeq]; simp
  have hu3Q : u3 ∈ Q := by rw [hQeq]; simp
  have hu13 : u1 ≠ u3 := fun h => Finset.disjoint_left.mp hUQ hu1U (h ▸ hu3Q)
  have hu23 : u2 ≠ u3 := fun h => Finset.disjoint_left.mp hUQ hu2U (h ▸ hu3Q)
  have hcross2 : crossSum G U Q = 2 := by
    have heQ0 : edgeCount G Q = 0 := by
      have := two_mul_edgeCount_le G Q; rw [hQc1] at this; omega
    omega
  have he13 : G.Adj u1 u3 := by
    by_contra hn
    have h1 : (G.neighborFinset u1 ∩ Q).card = 0 := by
      rw [hQeq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht; have ht' := Finset.mem_inter.mp ht
      have htu : t = u3 := Finset.mem_singleton.mp ht'.2
      subst t; exact hn ((SimpleGraph.mem_neighborFinset G u1 u3).mp ht'.1)
    have h2 : (G.neighborFinset u2 ∩ Q).card ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u2) (s₂ := Q)); omega
    unfold crossSum at hcross2; rw [hUeq, Finset.sum_pair hu12] at hcross2; omega
  have he23 : G.Adj u2 u3 := by
    by_contra hn
    have h2 : (G.neighborFinset u2 ∩ Q).card = 0 := by
      rw [hQeq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht; have ht' := Finset.mem_inter.mp ht
      have htu : t = u3 := Finset.mem_singleton.mp ht'.2
      subst t; exact hn ((SimpleGraph.mem_neighborFinset G u2 u3).mp ht'.1)
    have h1 : (G.neighborFinset u1 ∩ Q).card ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u1) (s₂ := Q)); omega
    unfold crossSum at hcross2; rw [hUeq, Finset.sum_pair hu12] at hcross2; omega
  by_cases hshare : ((G.neighborFinset u1 ∩ B2s) ∩ (G.neighborFinset u2 ∩ B2s)).Nonempty
  · right
    obtain ⟨bs, hbs⟩ := hshare
    have hbsB2s : bs ∈ B2s := (Finset.mem_inter.mp (Finset.mem_inter.mp hbs).1).2
    have h1bs := (SimpleGraph.mem_neighborFinset G u1 bs).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hbs).1).1
    have h2bs := (SimpleGraph.mem_neighborFinset G u2 bs).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hbs).2).1
    have hdeg_z : ∀ t ∈ B1, (G.neighborFinset t ∩ B0).card ≤ 2 := by
      intro t ht
      by_cases h3t : G.Adj u3 t
      · have hnot1 : ¬ G.Adj u1 t := fun h1t => by
          have hne01 : ∀ a ∈ B0, a ≠ t := fun a ha h => Finset.disjoint_left.mp hdisj_001 ha (h ▸ ht)
          have hne02 : ∀ a ∈ B0, a ≠ bs := fun a ha h => Finset.disjoint_left.mp hdisj_02s ha (h ▸ hbsB2s)
          have hne12 : t ≠ bs := fun h => Finset.disjoint_right.mp hdisj_2s1 ht (h ▸ hbsB2s)
          exact hfree (five_cycle_of_vertices
            (hne01 u3 (hQB0 hu3Q)) hu13.symm (hne02 u3 (hQB0 hu3Q)) hu23.symm
            (hne01 u1 (hUB0 hu1U)).symm hne12 (hne01 u2 (hUB0 hu2U)).symm
            (hne02 u1 (hUB0 hu1U)) hu12 (hne02 u2 (hUB0 hu2U)).symm
            h3t h1t.symm h1bs h2bs.symm he23)
        have hsub : G.neighborFinset t ∩ B0 ⊆ B0.erase u1 := fun a ha => by
          have ha' := Finset.mem_inter.mp ha
          refine Finset.mem_erase.mpr ⟨?_, ha'.2⟩
          intro h; rw [h] at ha'; exact hnot1 ((SimpleGraph.mem_neighborFinset G t u1).mp ha'.1).symm
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (hUB0 hu1U)] at this
        change _ ≤ b0 - 1 at this; omega
      · have hsub : G.neighborFinset t ∩ B0 ⊆ B0.erase u3 := fun a ha => by
          have ha' := Finset.mem_inter.mp ha
          refine Finset.mem_erase.mpr ⟨?_, ha'.2⟩
          intro h; rw [h] at ha'; exact h3t ((SimpleGraph.mem_neighborFinset G t u3).mp ha'.1).symm
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (hQB0 hu3Q)] at this
        change _ ≤ b0 - 1 at this; omega
    dsimp only [w]; rw [crossSum_comm]
    calc ∑ t ∈ B1, (G.neighborFinset t ∩ B0).card
        ≤ ∑ _t ∈ B1, 2 := Finset.sum_le_sum hdeg_z
      _ = 2 * b1 := by dsimp only [b1]; simp [mul_comm]
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hshare
    have hdisj12 : Disjoint (G.neighborFinset u1 ∩ B2s) (G.neighborFinset u2 ∩ B2s) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hshare
    dsimp only [y]; rw [hy_eq_U]; unfold crossSum; rw [hUeq, Finset.sum_pair hu12, ← Finset.card_union_of_disjoint hdisj12]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b0_case_BK4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {A0 B2s B2p B1 B0 U : Finset V}
    (hdisj_02s : Disjoint B0 B2s)
    {d : ℕ} (hdeg_B0 : ∀ u ∈ B0,
      (G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card +
        (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card ≤ d)
    (hdeg2_B2s : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card)
    (hdisj_edge : ∀ u1 ∈ B0, ∀ u2 ∈ B0, G.Adj u1 u2 →
      ∀ b1 ∈ B2s, ∀ b2 ∈ B2s, b1 ≠ b2 → G.Adj u1 b1 → G.Adj u2 b2 →
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0))
    (hU_def : U = B0.filter (fun u => 0 < (G.neighborFinset u ∩ B2s).card))
    (hUB0 : U ⊆ B0)
    (hy_eq_U : crossSum G B0 B2s = crossSum G U B2s)
    (hUind : ¬ IsIndepOn G U)
    (hb4 : B0.card = 4) (he6 : edgeCount G B0 = 6) :
    let e0 := edgeCount G B0
    let x := crossSum G B2s A0
    let y := crossSum G B0 B2s
    let a0 := A0.card
    let b2s := B2s.card
    let b0 := B0.card
    b0 = 4 ∧ e0 = 6 ∧ 2 ≤ y ∧ y ≤ b2s ∧
      ∃ g m1 : ℕ, 2 ≤ g ∧ g ≤ 4 ∧ 2 * g ≤ a0 ∧
      y ≤ g * (d - 3) ∧ m1 + 1 ≤ y ∧ m1 ≤ d - 3 ∧
      x + y * a0 + 2 * g * m1 ≤ b2s * a0 + m1 * a0 + 2 * y := by
  classical
  intro e0 x y a0 b2s b0
  have hB0_cliq : IsCliqueOn G B0 := clique_of_two_mul_edgeCount_eq G (by rw [hb4, he6])
  have hUc_ge2 : 2 ≤ U.card := by
    by_contra hlt; push Not at hlt
    apply hUind; intro u hu v hv huv
    have heq := Finset.card_le_one.mp (by omega : U.card ≤ 1) u hu v hv
    exact G.ne_of_adj huv heq
  have hUc_le4 : U.card ≤ 4 := (Finset.card_le_card hUB0).trans (by omega)
  have hU_pos : ∀ u ∈ U, 0 < (G.neighborFinset u ∩ B2s).card := fun u hu => by
    rw [hU_def] at hu; exact (Finset.mem_filter.mp hu).2
  have hdisj_U : (U : Set V).PairwiseDisjoint (fun u => G.neighborFinset u ∩ B2s) := by
    intro u1 hu1 u2 hu2 hu12
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro b hb1 hb2
    have hbB2s := (Finset.mem_inter.mp hb1).2
    have he1 := (SimpleGraph.mem_neighborFinset G u1 b).mp (Finset.mem_inter.mp hb1).1
    have he2 := (SimpleGraph.mem_neighborFinset G u2 b).mp (Finset.mem_inter.mp hb2).1
    have hb_not : b ∉ B0 := fun h => Finset.disjoint_left.mp hdisj_02s h hbB2s
    have hsub : ({u1, u2} : Finset V) ⊆ G.neighborFinset b ∩ B0 := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h
      · rw [h]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G b u1).mpr he1.symm, hUB0 hu1⟩
      · rw [h]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G b u2).mpr he2.symm, hUB0 hu2⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hu12] at h2
    have h1 := k4_ext_le_one hfree hb4 hB0_cliq hb_not
    omega
  let T := U.biUnion (fun u => G.neighborFinset u ∩ B2s)
  have hTB2s : T ⊆ B2s := by
    intro b hb; rcases Finset.mem_biUnion.mp hb with ⟨u, _, hbu⟩; exact (Finset.mem_inter.mp hbu).2
  have hTc_eq_y : T.card = y := by
    dsimp only [y]; rw [Finset.card_biUnion hdisj_U, hy_eq_U]; rfl
  have hy_ge2 : 2 ≤ y := by
    dsimp only [y]; rw [hy_eq_U]; unfold crossSum
    calc 2 ≤ U.card := hUc_ge2
      _ = ∑ _u ∈ U, 1 := by simp
      _ ≤ ∑ u ∈ U, (G.neighborFinset u ∩ B2s).card := Finset.sum_le_sum fun u hu => hU_pos u hu
  have hy_le_b2s : y ≤ b2s := by rw [← hTc_eq_y]; exact Finset.card_le_card hTB2s
  have hdu_le_d3 : ∀ u ∈ U, (G.neighborFinset u ∩ B2s).card ≤ d - 3 := by
    intro u hu
    have h3 : (G.neighborFinset u ∩ B0).card = 3 := by
      have heq : G.neighborFinset u ∩ B0 = B0.erase u := by
        ext t; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hut, ht⟩; exact ⟨(G.ne_of_adj hut).symm, ht⟩
        · rintro ⟨htu, ht⟩; exact ⟨hB0_cliq u (hUB0 hu) t ht htu.symm, ht⟩
      rw [heq, Finset.card_erase_of_mem (hUB0 hu), hb4]
    have := hdeg_B0 u (hUB0 hu)
    omega
  have hdu_lt_y : ∀ u ∈ U, (G.neighborFinset u ∩ B2s).card + 1 ≤ y := by
    intro u hu
    obtain ⟨u', hu', hu'u⟩ := exists_mem_ne hUc_ge2 u
    have hpos' : 1 ≤ (G.neighborFinset u' ∩ B2s).card := hU_pos u' hu'
    have hsub2 : ({u, u'} : Finset V) ⊆ U := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => Nat.zero_le _)
      (f := fun t => (G.neighborFinset t ∩ B2s).card)
    rw [Finset.sum_pair hu'u.symm] at hle
    dsimp only [y]; rw [hy_eq_U]; unfold crossSum; omega
  obtain ⟨u_max, hu_max, hm1_max⟩ := U.exists_max_image (fun u => (G.neighborFinset u ∩ B2s).card)
    (Finset.card_pos.mp (by omega))
  let m1 := (G.neighborFinset u_max ∩ B2s).card
  have hy_le_gd : y ≤ U.card * (d - 3) := by
    dsimp only [y]; rw [hy_eq_U]; unfold crossSum
    calc ∑ u ∈ U, (G.neighborFinset u ∩ B2s).card
        ≤ ∑ _u ∈ U, (d - 3) := Finset.sum_le_sum hdu_le_d3
      _ = U.card * (d - 3) := by simp
  have hpair_U : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 →
      ∀ b1 ∈ G.neighborFinset u1 ∩ B2s, ∀ b2 ∈ G.neighborFinset u2 ∩ B2s,
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0) := by
    intro u1 hu1 u2 hu2 hu12 b1 hb1 b2 hb2
    have hb12 : b1 ≠ b2 := fun h => Finset.disjoint_left.mp (hdisj_U hu1 hu2 hu12) hb1 (h ▸ hb2)
    exact hdisj_edge u1 (hUB0 hu1) u2 (hUB0 hu2) (hB0_cliq u1 (hUB0 hu1) u2 (hUB0 hu2) hu12)
      b1 (Finset.mem_inter.mp hb1).2 b2 (Finset.mem_inter.mp hb2).2 hb12
      ((SimpleGraph.mem_neighborFinset G u1 b1).mp (Finset.mem_inter.mp hb1).1)
      ((SimpleGraph.mem_neighborFinset G u2 b2).mp (Finset.mem_inter.mp hb2).1)
  obtain ⟨h2g, hbound⟩ := disjoint_group_edge_bound hTB2s (fun b hb => hdeg2_B2s b (hTB2s hb))
    (fun u => G.neighborFinset u ∩ B2s)
    (fun u hu => Finset.card_pos.mp (hU_pos u hu)) hdisj_U rfl hpair_U hm1_max
  rw [hTc_eq_y] at hbound
  exact ⟨hb4, he6, hy_ge2, hy_le_b2s, U.card, m1, hUc_ge2, hUc_le4, h2g, hy_le_gd,
    hdu_lt_y u_max hu_max, hdu_le_d3 u_max hu_max, hbound⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b0_case_Bedge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A0 B2s B0 U : Finset V}
    (hdeg2_B2s : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card)
    (hdisj_edge : ∀ u1 ∈ B0, ∀ u2 ∈ B0, G.Adj u1 u2 →
      ∀ b1 ∈ B2s, ∀ b2 ∈ B2s, b1 ≠ b2 → G.Adj u1 b1 → G.Adj u2 b2 →
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0))
    (is_mindeg2 : Prop)
    (hmindeg2_4 : B0.card = 4 → is_mindeg2 → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card)
    (hU_def : U = B0.filter (fun u => 0 < (G.neighborFinset u ∩ B2s).card))
    (hUB0 : U ⊆ B0) (hUind : ¬ IsIndepOn G U)
    (hk4 : ¬ (B0.card = 4 ∧ edgeCount G B0 = 6))
    (hbad : ∃ u1 ∈ U, ∃ u2 ∈ U, G.Adj u1 u2 ∧
      2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card) :
    let e0 := edgeCount G B0
    let x := crossSum G B2s A0
    let y := crossSum G B0 B2s
    let a0 := A0.card
    let b2s := B2s.card
    let b0 := B0.card
    ¬ (b0 = 4 ∧ e0 = 6) ∧ 4 ≤ a0 ∧
      ((b0 = 3 ∧ e0 = 3 ∧ y ≤ 3) ∨
       (b0 = 4 ∧ is_mindeg2 ∧ y ≤ 4) ∨
       (∃ p qv r k mx : ℕ,
         p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
         k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
         2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
         x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
         (b0 = 2 → y ≤ p + qv + r + r) ∧
         ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
         ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧
         y ≤ p + qv + r + r + (b0 - 2) * b2s)) := by
  classical
  intro e0 x y a0 b2s b0
  have hU_pos : ∀ u ∈ U, 0 < (G.neighborFinset u ∩ B2s).card := fun u hu => by
    rw [hU_def] at hu; exact (Finset.mem_filter.mp hu).2
  rcases hbad with ⟨u1_0, hu1_0, u2_0, hu2_0, he_0, hge2_0⟩
  have ha0_ge4 : 4 ≤ a0 := by
    have hb := bad_edge_bound hdeg2_B2s (hdisj_edge u1_0 (hUB0 hu1_0) u2_0 (hUB0 hu2_0) he_0)
      (Finset.card_pos.mp (hU_pos u1_0 hu1_0)) (Finset.card_pos.mp (hU_pos u2_0 hu2_0)) hge2_0
    have h1 := hb.2.2.2.2.2.1
    have h2 := hb.2.2.2.2.2.2.1
    dsimp only [a0]; omega
  refine ⟨hk4, ha0_ge4, ?_⟩
  by_cases hk3_small : b0 = 3 ∧ e0 = 3 ∧ y ≤ 3
  · exact Or.inl hk3_small
  · by_cases h4_small : b0 = 4 ∧ is_mindeg2 ∧ y ≤ 4
    · exact Or.inr (Or.inl h4_small)
    · right; right
      have hfinish : ∀ u1 ∈ B0, ∀ u2 ∈ B0, G.Adj u1 u2 →
          (G.neighborFinset u1 ∩ B2s).Nonempty → (G.neighborFinset u2 ∩ B2s).Nonempty →
          2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card →
          let d12 := (G.neighborFinset u1 ∩ B2s).card + (G.neighborFinset u2 ∩ B2s).card
          ((b0 = 2 → y ≤ d12) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * d12) ∧
            ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * d12) ∧ y ≤ d12 + (b0 - 2) * b2s) →
          ∃ p qv r k mx : ℕ,
            p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
            k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
            2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
            x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
            (b0 = 2 → y ≤ p + qv + r + r) ∧
            ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
            ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧
            y ≤ p + qv + r + r + (b0 - 2) * b2s := by
        intro u1 hu1 u2 hu2 hu12 h1ne h2ne hge2 d12 hyb
        have hb := bad_edge_bound hdeg2_B2s (hdisj_edge u1 hu1 u2 hu2 hu12) h1ne h2ne hge2
        let T1 := G.neighborFinset u1 ∩ B2s
        let T2 := G.neighborFinset u2 ∩ B2s
        have hsum12 : T1.card + T2.card = (T1 \ T2).card + (T2 \ T1).card + (T1 ∩ T2).card + (T1 ∩ T2).card := hb.1
        dsimp only [T1, T2] at hsum12
        refine ⟨(T1 \ T2).card, (T2 \ T1).card, (T1 ∩ T2).card,
          (T1 ∩ T2).card + (if 0 < (T1 \ T2).card then 1 else 0) + (if 0 < (T2 \ T1).card then 1 else 0),
          max (T1 \ T2).card (max (T2 \ T1).card 1),
          hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, rfl, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, rfl,
          hb.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
        · intro h; have := hyb.1 h; dsimp only [d12] at this; dsimp only [T1, T2]; omega
        · intro h; have := hyb.2.1 h; dsimp only [d12] at this; dsimp only [T1, T2]; omega
        · intro h; have := hyb.2.2.1 h; dsimp only [d12] at this; dsimp only [T1, T2]; omega
        · have := hyb.2.2.2; dsimp only [d12] at this; dsimp only [T1, T2]; omega
      have hy_gen : ∀ u1 ∈ B0, ∀ u2 ∈ B0, u1 ≠ u2 →
          y ≤ (G.neighborFinset u1 ∩ B2s).card + (G.neighborFinset u2 ∩ B2s).card + (b0 - 2) * b2s := by
        intro u1 hu1 u2 hu2 hu12
        have hsub2 : ({u1, u2} : Finset V) ⊆ B0 := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        have hsp := crossSum_union_left G (A := {u1, u2}) (B := B0 \ {u1, u2}) (C := B2s) Finset.disjoint_sdiff
        rw [Finset.union_sdiff_of_subset hsub2] at hsp
        have hleft : crossSum G {u1, u2} B2s = (G.neighborFinset u1 ∩ B2s).card + (G.neighborFinset u2 ∩ B2s).card := by
          unfold crossSum; rw [Finset.sum_pair hu12]
        have hright : crossSum G (B0 \ {u1, u2}) B2s ≤ (b0 - 2) * b2s := by
          have := crossSum_le_mul G (B0 \ {u1, u2}) B2s
          rwa [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hu12] at this
        dsimp only [y]; omega
      have hge2_of_sum3 : ∀ u1 u2 : V, 3 ≤ (G.neighborFinset u1 ∩ B2s).card + (G.neighborFinset u2 ∩ B2s).card →
          2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card := by
        intro u1 u2 h3
        have h1 := Finset.card_le_card (Finset.subset_union_left (s₁ := G.neighborFinset u1 ∩ B2s) (s₂ := G.neighborFinset u2 ∩ B2s))
        have h2 := Finset.card_le_card (Finset.subset_union_right (s₁ := G.neighborFinset u1 ∩ B2s) (s₂ := G.neighborFinset u2 ∩ B2s))
        omega
      by_cases hk3 : b0 = 3 ∧ e0 = 3
      · have hy_ge4 : 4 ≤ y := by omega
        have hB0k : IsCliqueOn G B0 := clique_of_two_mul_edgeCount_eq G (by change 2 * e0 = b0 * (b0 - 1); rw [hk3.1, hk3.2])
        obtain ⟨v1, v2, v3, h12, h13, h23, hB0eq⟩ := Finset.card_eq_three.mp hk3.1
        have hv1 : v1 ∈ B0 := by rw [hB0eq]; simp
        have hv2 : v2 ∈ B0 := by rw [hB0eq]; simp
        have hv3 : v3 ∈ B0 := by rw [hB0eq]; simp
        have hy_sum : y = (G.neighborFinset v1 ∩ B2s).card + (G.neighborFinset v2 ∩ B2s).card + (G.neighborFinset v3 ∩ B2s).card := by
          dsimp only [y]; unfold crossSum
          rw [hB0eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; omega
        have hpick3 : ∀ a b c : V, a ∈ B0 → b ∈ B0 → c ∈ B0 → a ≠ b → a ≠ c → b ≠ c →
            y = (G.neighborFinset a ∩ B2s).card + (G.neighborFinset b ∩ B2s).card + (G.neighborFinset c ∩ B2s).card →
            (G.neighborFinset c ∩ B2s).card ≤ (G.neighborFinset a ∩ B2s).card →
            (G.neighborFinset c ∩ B2s).card ≤ (G.neighborFinset b ∩ B2s).card →
            ∃ p qv r k mx : ℕ,
              p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
              k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
              2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
              x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
              (b0 = 2 → y ≤ p + qv + r + r) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
              ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧ y ≤ p + qv + r + r + (b0 - 2) * b2s := by
          intro a b c ha hb hc hab hac hbc hys hca hcb
          have h2y : 2 * y ≤ 3 * ((G.neighborFinset a ∩ B2s).card + (G.neighborFinset b ∩ B2s).card) := by omega
          have h3ab : 3 ≤ (G.neighborFinset a ∩ B2s).card + (G.neighborFinset b ∩ B2s).card := by omega
          have hB0abc : B0 = {a, b, c} := by
            symm
            apply Finset.eq_of_subset_of_card_le _ (by change b0 ≤ _; rw [hk3.1, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc])
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
          have ha_pos : 0 < (G.neighborFinset a ∩ B2s).card := by
            by_contra h0; have : (G.neighborFinset a ∩ B2s).card = 0 := by omega
            have : (G.neighborFinset c ∩ B2s).card = 0 := by omega
            apply hUind; intro p hp q hq hpq
            have hpB0 := hUB0 hp; have hqB0 := hUB0 hq
            have hpa : p ≠ a := fun h => by have := hU_pos p hp; rw [h] at this; omega
            have hpc : p ≠ c := fun h => by have := hU_pos p hp; rw [h] at this; omega
            have hqa : q ≠ a := fun h => by have := hU_pos q hq; rw [h] at this; omega
            have hqc : q ≠ c := fun h => by have := hU_pos q hq; rw [h] at this; omega
            rw [hB0abc] at hpB0 hqB0; simp only [Finset.mem_insert, Finset.mem_singleton] at hpB0 hqB0
            rcases hpB0 with rfl | rfl | rfl <;> rcases hqB0 with rfl | rfl | rfl <;>
              first | exact hpa rfl | exact hpc rfl | exact hqa rfl | exact hqc rfl | exact G.ne_of_adj hpq rfl
          have hb_pos : 0 < (G.neighborFinset b ∩ B2s).card := by
            by_contra h0; have : (G.neighborFinset b ∩ B2s).card = 0 := by omega
            have : (G.neighborFinset c ∩ B2s).card = 0 := by omega
            apply hUind; intro p hp q hq hpq
            have hpB0 := hUB0 hp; have hqB0 := hUB0 hq
            have hpb : p ≠ b := fun h => by have := hU_pos p hp; rw [h] at this; omega
            have hpc : p ≠ c := fun h => by have := hU_pos p hp; rw [h] at this; omega
            have hqb : q ≠ b := fun h => by have := hU_pos q hq; rw [h] at this; omega
            have hqc : q ≠ c := fun h => by have := hU_pos q hq; rw [h] at this; omega
            rw [hB0abc] at hpB0 hqB0; simp only [Finset.mem_insert, Finset.mem_singleton] at hpB0 hqB0
            rcases hpB0 with rfl | rfl | rfl <;> rcases hqB0 with rfl | rfl | rfl <;>
              first | exact hpb rfl | exact hpc rfl | exact hqb rfl | exact hqc rfl | exact G.ne_of_adj hpq rfl
          exact hfinish a ha b hb (hB0k a ha b hb hab) (Finset.card_pos.mp ha_pos) (Finset.card_pos.mp hb_pos)
            (hge2_of_sum3 a b h3ab) ⟨fun h => by omega, fun _ => h2y, fun h => by omega, hy_gen a ha b hb hab⟩
        by_cases h3le : (G.neighborFinset v3 ∩ B2s).card ≤ (G.neighborFinset v1 ∩ B2s).card ∧
            (G.neighborFinset v3 ∩ B2s).card ≤ (G.neighborFinset v2 ∩ B2s).card
        · exact hpick3 v1 v2 v3 hv1 hv2 hv3 h12 h13 h23 hy_sum h3le.1 h3le.2
        · by_cases h2le : (G.neighborFinset v2 ∩ B2s).card ≤ (G.neighborFinset v1 ∩ B2s).card ∧
              (G.neighborFinset v2 ∩ B2s).card ≤ (G.neighborFinset v3 ∩ B2s).card
          · exact hpick3 v1 v3 v2 hv1 hv3 hv2 h13 h12 h23.symm (by omega) h2le.1 h2le.2
          · exact hpick3 v2 v3 v1 hv2 hv3 hv1 h23 h12.symm h13.symm (by omega) (by omega) (by omega)
      · by_cases h4m : b0 = 4 ∧ is_mindeg2
        · have hy_ge5 : 5 ≤ y := by
            have : ¬ y ≤ 4 := fun hy => h4_small ⟨h4m.1, h4m.2, hy⟩
            omega
          obtain ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hB0eq, e12, e23, e34, e41⟩ :=
            four_mindeg2_has_c4 h4m.1 (hmindeg2_4 h4m.1 h4m.2)
          have hv1 : v1 ∈ B0 := by rw [hB0eq]; simp
          have hv2 : v2 ∈ B0 := by rw [hB0eq]; simp
          have hv3 : v3 ∈ B0 := by rw [hB0eq]; simp
          have hv4 : v4 ∈ B0 := by rw [hB0eq]; simp
          let d1 := (G.neighborFinset v1 ∩ B2s).card
          let d2 := (G.neighborFinset v2 ∩ B2s).card
          let d3 := (G.neighborFinset v3 ∩ B2s).card
          let d4 := (G.neighborFinset v4 ∩ B2s).card
          have hy_sum : y = d1 + d2 + d3 + d4 := by
            dsimp only [y, d1, d2, d3, d4]; unfold crossSum
            rw [hB0eq, Finset.sum_insert (by simp [h12, h13, h14]),
              Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]
            omega
          have huse : ∀ a b : V, a ∈ B0 → b ∈ B0 → G.Adj a b →
              0 < (G.neighborFinset a ∩ B2s).card → 0 < (G.neighborFinset b ∩ B2s).card →
              y ≤ 2 * ((G.neighborFinset a ∩ B2s).card + (G.neighborFinset b ∩ B2s).card) →
              ∃ p qv r k mx : ℕ,
                p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
                k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
                2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
                x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
                (b0 = 2 → y ≤ p + qv + r + r) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
                ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧ y ≤ p + qv + r + r + (b0 - 2) * b2s := by
            intro a b ha hb hab ha_p hb_p h2y
            exact hfinish a ha b hb hab (Finset.card_pos.mp ha_p) (Finset.card_pos.mp hb_p)
              (hge2_of_sum3 a b (by omega))
              ⟨fun h => by omega, fun h => by omega, fun _ => h2y, hy_gen a ha b hb (G.ne_of_adj hab)⟩
          have hdiag : ∀ a c b1' b2' : V, a ∈ B0 → c ∈ B0 → a ≠ c →
              B0 = {a, b1', c, b2'} →
              (G.neighborFinset b1' ∩ B2s).card = 0 → (G.neighborFinset b2' ∩ B2s).card = 0 →
              y = (G.neighborFinset a ∩ B2s).card + (G.neighborFinset c ∩ B2s).card →
              ∃ p qv r k mx : ℕ,
                p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
                k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
                2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
                x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
                (b0 = 2 → y ≤ p + qv + r + r) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
                ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧ y ≤ p + qv + r + r + (b0 - 2) * b2s := by
            intro a c b1' b2' ha hc hac hBeq h01 h02 hya
            have hsubU : U ⊆ {a, c} := by
              intro t ht
              have htB0 := hUB0 ht; have htpos := hU_pos t ht
              rw [hBeq] at htB0; simp only [Finset.mem_insert, Finset.mem_singleton] at htB0 ⊢
              rcases htB0 with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · omega
              · exact Or.inr rfl
              · omega
            have heac : G.Adj a c ∧ 0 < (G.neighborFinset a ∩ B2s).card ∧ 0 < (G.neighborFinset c ∩ B2s).card := by
              by_contra hno
              apply hUind; intro p hp q hq hpq
              have hp2 := hsubU hp; have hq2 := hsubU hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp2 hq2
              rcases hp2 with rfl | rfl <;> rcases hq2 with rfl | rfl
              · exact G.ne_of_adj hpq rfl
              · exact hno ⟨hpq, hU_pos p hp, hU_pos q hq⟩
              · exact hno ⟨hpq.symm, hU_pos q hq, hU_pos p hp⟩
              · exact G.ne_of_adj hpq rfl
            exact huse a c ha hc heac.1 heac.2.1 heac.2.2 (by omega)
          by_cases h12m : y ≤ 2 * (d1 + d2) ∧ 0 < d1 ∧ 0 < d2
          · exact huse v1 v2 hv1 hv2 e12 h12m.2.1 h12m.2.2 h12m.1
          · by_cases h23m : y ≤ 2 * (d2 + d3) ∧ 0 < d2 ∧ 0 < d3
            · exact huse v2 v3 hv2 hv3 e23 h23m.2.1 h23m.2.2 h23m.1
            · by_cases h34m : y ≤ 2 * (d3 + d4) ∧ 0 < d3 ∧ 0 < d4
              · exact huse v3 v4 hv3 hv4 e34 h34m.2.1 h34m.2.2 h34m.1
              · by_cases h41m : y ≤ 2 * (d4 + d1) ∧ 0 < d4 ∧ 0 < d1
                · exact huse v4 v1 hv4 hv1 e41 h41m.2.1 h41m.2.2 h41m.1
                · by_cases h24_0 : d2 = 0 ∧ d4 = 0
                  · exact hdiag v1 v3 v2 v4 hv1 hv3 h13 hB0eq h24_0.1 h24_0.2 (by dsimp only [d1, d2, d3, d4] at hy_sum h24_0; omega)
                  · have h13_0 : d1 = 0 ∧ d3 = 0 := by omega
                    exact hdiag v2 v4 v1 v3 hv2 hv4 h24 (hB0eq.trans (quad_badc v1 v2 v3 v4))
                      h13_0.1 h13_0.2 (by dsimp only [d1, d2, d3, d4] at hy_sum h13_0; omega)
        · refine hfinish u1_0 (hUB0 hu1_0) u2_0 (hUB0 hu2_0) he_0
            (Finset.card_pos.mp (hU_pos u1_0 hu1_0))
            (Finset.card_pos.mp (hU_pos u2_0 hu2_0)) hge2_0
            ⟨?_, fun h => False.elim (hk3 h), fun h => False.elim (h4m h),
             hy_gen u1_0 (hUB0 hu1_0) u2_0 (hUB0 hu2_0) (G.ne_of_adj he_0)⟩
          intro hb2
          have h := hy_gen u1_0 (hUB0 hu1_0) u2_0 (hUB0 hu2_0) (G.ne_of_adj he_0)
          rw [hb2] at h; simp only [Nat.sub_self, zero_mul, add_zero] at h; exact h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b0_case_A2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {B2s B2p B0 U Q : Finset V}
    (hno_empty_B2_6 : B2s.card = 6 → B2p.card = 0 → ∀ u ∈ B0, 0 < (G.neighborFinset u ∩ B2s).card)
    (is_mindeg2 : Prop)
    (hmindeg2_4 : B0.card = 4 → is_mindeg2 → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card)
    (hU_def : U = B0.filter (fun u => 0 < (G.neighborFinset u ∩ B2s).card))
    (hQ_def : Q = B0 \ U)
    (hUB0 : U ⊆ B0) (hQB0 : Q ⊆ B0) (hUQ : Disjoint U Q) (hUQu : U ∪ Q = B0)
    (hQ_y0 : ∀ q ∈ Q, (G.neighborFinset q ∩ B2s).card = 0)
    (hy_eq_U : crossSum G B0 B2s = crossSum G U B2s)
    (hUind : ¬ IsIndepOn G U)
    (hk4 : ¬ (B0.card = 4 ∧ edgeCount G B0 = 6))
    (hbad : ¬ ∃ u1 ∈ U, ∃ u2 ∈ U, G.Adj u1 u2 ∧
      2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card) :
    let e0 := edgeCount G B0
    let y := crossSum G B0 B2s
    let b2s := B2s.card
    let b2p := B2p.card
    let b0 := B0.card
    ¬ (b0 = 4 ∧ e0 = 6) ∧ 1 ≤ b2s ∧
      ∃ u1 u2 : ℕ, 2 ≤ u1 ∧ u1 + u2 ≤ b0 ∧
      e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2) ∧
      (is_mindeg2 → b0 = 4 → u2 = 0) ∧
      (1 ≤ b0 - u1 - u2 → ¬ (b2s = 6 ∧ b2p = 0)) ∧
      y ≤ u1 + u2 * b2s := by
  classical
  intro e0 y b2s b2p b0
  have hQc : Q.card = b0 - U.card := by rw [hQ_def]; exact Finset.card_sdiff_of_subset hUB0
  have hU_pos : ∀ u ∈ U, 0 < (G.neighborFinset u ∩ B2s).card := fun u hu => by
    rw [hU_def] at hu; exact (Finset.mem_filter.mp hu).2
  push Not at hbad
  let U1 := U.filter (fun u => ∃ v ∈ U, G.Adj u v)
  let U2 := U \ U1
  have hU1U : U1 ⊆ U := Finset.filter_subset _ U
  have hU2U : U2 ⊆ U := Finset.sdiff_subset
  have hU12 : Disjoint U1 U2 := Finset.disjoint_sdiff
  have hU12u : U1 ∪ U2 = U := Finset.union_sdiff_of_subset hU1U
  have hU1_ge2 : 2 ≤ U1.card := by
    have hex : ∃ u ∈ U, ∃ v ∈ U, G.Adj u v := by
      by_contra hno; push Not at hno; exact hUind hno
    obtain ⟨u, hu, v, hv, huv⟩ := hex
    have hsub : ({u, v} : Finset V) ⊆ U1 := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu, v, hv, huv⟩
      · exact Finset.mem_filter.mpr ⟨hv, u, hu, huv.symm⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair (G.ne_of_adj huv)] at this
  have hU12_le : U1.card + U2.card ≤ b0 := by
    rw [← Finset.card_union_of_disjoint hU12, hU12u]
    exact Finset.card_le_card hUB0
  have hb2s_pos : 1 ≤ b2s := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U1.card)
    have hpos := hU_pos u (hU1U hu)
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u) (s₂ := B2s))
    dsimp only [b2s]; omega
  have hU1_deg1 : ∀ u ∈ U1, (G.neighborFinset u ∩ B2s).card = 1 := by
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    obtain ⟨v, hvU, huv⟩ := hu'.2
    have hlt2 := hbad u hu'.1 v hvU huv
    have hle1 : (G.neighborFinset u ∩ B2s).card ≤ 1 := by
      have := Finset.card_le_card (Finset.subset_union_left (s₁ := G.neighborFinset u ∩ B2s) (s₂ := G.neighborFinset v ∩ B2s))
      omega
    have hge1 : 1 ≤ (G.neighborFinset u ∩ B2s).card := hU_pos u hu'.1
    omega
  have hy_le : y ≤ U1.card + U2.card * b2s := by
    dsimp only [y]; rw [hy_eq_U, ← hU12u, crossSum_union_left G hU12]
    have h1 : crossSum G U1 B2s = U1.card := by
      unfold crossSum; rw [Finset.sum_congr rfl hU1_deg1]; simp
    have h2 : crossSum G U2 B2s ≤ U2.card * b2s := crossSum_le_mul G U2 B2s
    omega
  have hU2_noU : ∀ u ∈ U2, ∀ v ∈ U, ¬ G.Adj u v := by
    intro u hu v hv huv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨hU2U hu, v, hv, huv⟩)
  have hB0_split : (U1 ∪ Q) ∪ U2 = B0 := by
    rw [← hUQu, ← hU12u]; ext t; simp only [Finset.mem_union]; tauto
  have hd_U1Q_U2 : Disjoint (U1 ∪ Q) U2 :=
    Finset.disjoint_union_left.mpr ⟨hU12, (hUQ.mono_left hU2U).symm⟩
  have hU1Qc : (U1 ∪ Q).card = b0 - U2.card := by
    have h1 := Finset.card_union_of_disjoint hd_U1Q_U2
    rw [hB0_split] at h1; change b0 = (U1 ∪ Q).card + U2.card at h1; omega
  have hQc' : Q.card = b0 - U1.card - U2.card := by
    have := Finset.card_union_of_disjoint hU12; rw [hU12u] at this; omega
  have he0_le : e0 ≤ (b0 - U2.card) * (b0 - U2.card - 1) / 2 + U2.card * (b0 - U1.card - U2.card) := by
    have hsp := edgeCount_union G hd_U1Q_U2
    rw [hB0_split] at hsp
    have heU2 : edgeCount G U2 = 0 :=
      (edgeCount_eq_zero_iff G U2).mpr fun a ha b hb => hU2_noU a ha b (hU2U hb)
    have hcr1 : crossSum G (U1 ∪ Q) U2 = crossSum G Q U2 := by
      rw [crossSum_union_left G (hUQ.mono_left hU1U)]
      have h0 : crossSum G U1 U2 = 0 :=
        (crossSum_eq_zero_iff G U1 U2).mpr fun a ha b hb hab => hU2_noU b hb a (hU1U ha) hab.symm
      omega
    have h1 : edgeCount G (U1 ∪ Q) ≤ (b0 - U2.card) * (b0 - U2.card - 1) / 2 := by
      have := two_mul_edgeCount_le G (U1 ∪ Q); rw [hU1Qc] at this; omega
    have h2 : crossSum G Q U2 ≤ U2.card * (b0 - U1.card - U2.card) := by
      rw [crossSum_comm]; have := crossSum_le_mul G U2 Q; rwa [hQc'] at this
    dsimp only [e0]; omega
  have hu2_zero : is_mindeg2 → b0 = 4 → U2.card = 0 := by
    intro hm hb4
    by_contra hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < U2.card)
    have hsub : G.neighborFinset w ∩ B0 ⊆ Q := by
      intro t ht; have ht' := Finset.mem_inter.mp ht
      have hwt := (SimpleGraph.mem_neighborFinset G w t).mp ht'.1
      rw [hQ_def]
      exact Finset.mem_sdiff.mpr ⟨ht'.2, fun htU => hU2_noU w hw t htU hwt⟩
    have h2 := (hmindeg2_4 hb4 hm w (hUB0 (hU2U hw))).trans (Finset.card_le_card hsub)
    omega
  have hq_not60 : 1 ≤ b0 - U1.card - U2.card → ¬ (b2s = 6 ∧ b2p = 0) := by
    intro hq ⟨h6, h0⟩
    obtain ⟨q, hqmem⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    have := hno_empty_B2_6 h6 h0 q (hQB0 hqmem)
    have := hQ_y0 q hqmem
    omega
  exact ⟨hk4, hb2s_pos, U1.card, U2.card, hU1_ge2, hU12_le, he0_le, hu2_zero, hq_not60, hy_le⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b0_structure_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {A0 B2s B2p B1 B0 : Finset V}
    (hdisj_02s : Disjoint B0 B2s) (hdisj_02p : Disjoint B0 B2p) (hdisj_001 : Disjoint B0 B1)
    (hdisj_2s1 : Disjoint B2s B1) (hdisj_2sA : Disjoint B2s A0) (hdisj_0A : Disjoint B0 A0)
    {d : ℕ} (hdeg_B0 : ∀ u ∈ B0,
      (G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card +
        (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card ≤ d)
    (hdeg2_B2s : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card)
    (hno_empty_B2_6 : B2s.card = 6 → B2p.card = 0 → ∀ u ∈ B0, 0 < (G.neighborFinset u ∩ B2s).card)
    (is_mindeg2 : Prop)
    (hmindeg2_4 : B0.card = 4 → is_mindeg2 → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card)
    (he0_pos : 1 ≤ edgeCount G B0) :
    let e0 := edgeCount G B0
    let x := crossSum G B2s A0
    let y := crossSum G B0 B2s
    let z := crossSum G B0 B2p
    let w := crossSum G B0 B1
    let a0 := A0.card
    let b2s := B2s.card
    let b2p := B2p.card
    let b1 := B1.card
    let b0 := B0.card
    (∃ u_cnt eU : ℕ, u_cnt < b0 ∧
      e0 ≤ u_cnt * (b0 - u_cnt) + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
      ¬ (b2s = 6 ∧ b2p = 0) ∧
      e0 ≤ eU + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
      y ≤ u_cnt * b2s ∧ y + eU ≤ u_cnt * d ∧
      y + z + w + eU ≤ u_cnt * d + (b0 - u_cnt) * (b2p + b1) ∧
      ((b0 = 3 ∧ e0 = 2 ∧ u_cnt = 2) → (y ≤ b2s ∨ w ≤ 2 * b1))) ∨
    (¬ (b0 = 4 ∧ e0 = 6) ∧ 1 ≤ b2s ∧
      ∃ u1 u2 : ℕ, 2 ≤ u1 ∧ u1 + u2 ≤ b0 ∧
      e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2) ∧
      (is_mindeg2 → b0 = 4 → u2 = 0) ∧
      (1 ≤ b0 - u1 - u2 → ¬ (b2s = 6 ∧ b2p = 0)) ∧
      y ≤ u1 + u2 * b2s) ∨
    (b0 = 4 ∧ e0 = 6 ∧ 2 ≤ y ∧ y ≤ b2s ∧
      ∃ g m1 : ℕ, 2 ≤ g ∧ g ≤ 4 ∧ 2 * g ≤ a0 ∧
      y ≤ g * (d - 3) ∧ m1 + 1 ≤ y ∧ m1 ≤ d - 3 ∧
      x + y * a0 + 2 * g * m1 ≤ b2s * a0 + m1 * a0 + 2 * y) ∨
    (¬ (b0 = 4 ∧ e0 = 6) ∧ 4 ≤ a0 ∧
      ((b0 = 3 ∧ e0 = 3 ∧ y ≤ 3) ∨
       (b0 = 4 ∧ is_mindeg2 ∧ y ≤ 4) ∨
       (∃ p qv r k mx : ℕ,
         p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
         k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
         2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
         x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
         (b0 = 2 → y ≤ p + qv + r + r) ∧
         ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
         ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧
         y ≤ p + qv + r + r + (b0 - 2) * b2s))) := by
  classical
  have _ := hdisj_02p
  intro e0 x y z w a0 b2s b2p b1 b0
  have hdisj_edge : ∀ u1 ∈ B0, ∀ u2 ∈ B0, G.Adj u1 u2 →
      ∀ b1 ∈ B2s, ∀ b2 ∈ B2s, b1 ≠ b2 → G.Adj u1 b1 → G.Adj u2 b2 →
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0) := by
    intro u1 hu1 u2 hu2 hu12 b1 hb1 b2 hb2 hb12 he1 he2
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have haA := (Finset.mem_inter.mp ha1).2
    have hb1a := (SimpleGraph.mem_neighborFinset G b1 a).mp (Finset.mem_inter.mp ha1).1
    have hb2a := (SimpleGraph.mem_neighborFinset G b2 a).mp (Finset.mem_inter.mp ha2).1
    have hne02s : ∀ u ∈ B0, ∀ b ∈ B2s, u ≠ b := fun u hu b hb h => Finset.disjoint_left.mp hdisj_02s hu (h ▸ hb)
    have hne0A : ∀ u ∈ B0, u ≠ a := fun u hu h => Finset.disjoint_left.mp hdisj_0A hu (h ▸ haA)
    have hne2A : ∀ b ∈ B2s, b ≠ a := fun b hb h => Finset.disjoint_left.mp hdisj_2sA hb (h ▸ haA)
    exact hfree (five_cycle_of_vertices
      (G.ne_of_adj hu12) (hne02s u1 hu1 b2 hb2) (hne0A u1 hu1) (hne02s u1 hu1 b1 hb1)
      (hne02s u2 hu2 b2 hb2) (hne0A u2 hu2) (hne02s u2 hu2 b1 hb1)
      (hne2A b2 hb2) hb12.symm (hne2A b1 hb1).symm
      hu12 he2 hb2a hb1a.symm he1.symm)
  let U := B0.filter (fun u => 0 < (G.neighborFinset u ∩ B2s).card)
  let Q := B0 \ U
  have hUB0 : U ⊆ B0 := Finset.filter_subset _ B0
  have hQB0 : Q ⊆ B0 := Finset.sdiff_subset
  have hUQ : Disjoint U Q := Finset.disjoint_sdiff
  have hUQu : U ∪ Q = B0 := Finset.union_sdiff_of_subset hUB0
  have hQ_y0 : ∀ q ∈ Q, (G.neighborFinset q ∩ B2s).card = 0 := by
    intro q hq
    have hnot : q ∉ U := (Finset.mem_sdiff.mp hq).2
    by_contra hpos
    exact hnot (Finset.mem_filter.mpr ⟨hQB0 hq, by omega⟩)
  have hy_eq_U : crossSum G B0 B2s = crossSum G U B2s := by
    rw [← hUQu, crossSum_union_left G hUQ]
    have h0 : crossSum G Q B2s = 0 := Finset.sum_eq_zero hQ_y0
    omega
  by_cases hUind : IsIndepOn G U
  · exact Or.inl (b0_case_A1 hfree hdisj_02s hdisj_001 hdisj_2s1 hdeg_B0 hno_empty_B2_6 he0_pos
      hUB0 hQB0 hUQ hUQu rfl hQ_y0 hy_eq_U hUind)
  · by_cases hk4 : B0.card = 4 ∧ edgeCount G B0 = 6
    · exact Or.inr (Or.inr (Or.inl (b0_case_BK4 hfree hdisj_02s hdeg_B0 hdeg2_B2s hdisj_edge
        rfl hUB0 hy_eq_U hUind hk4.1 hk4.2)))
    · by_cases hbad : ∃ u1 ∈ U, ∃ u2 ∈ U, G.Adj u1 u2 ∧
          2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card
      · exact Or.inr (Or.inr (Or.inr (b0_case_Bedge hdeg2_B2s hdisj_edge is_mindeg2 hmindeg2_4
          rfl hUB0 hUind hk4 hbad)))
      · exact Or.inr (Or.inl (b0_case_A2 hno_empty_B2_6 is_mindeg2 hmindeg2_4
          rfl rfl hUB0 hQB0 hUQ hUQu hQ_y0 hy_eq_U hUind hk4 hbad))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma fa {a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := Nat.add_le_add h1 h2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma f3 {a1 b1 a2 b2 a3 b3 : ℕ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma f4 {a1 b1 a2 b2 a3 b3 a4 b4 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 + a2 + a3 + a4 ≤ b1 + b2 + b3 + b4 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma fm (k : ℕ) {a b : ℕ} (h : a ≤ b) : k * a ≤ k * b := Nat.mul_le_mul_left k h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma fc {a b : ℕ} (s : ℕ) (h : a ≤ b) (heq : a = b + (s + 1)) : False := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma le_rhs {a b c : ℕ} (h : a ≤ b) (heq : b = c) : a ≤ c := heq ▸ h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma eq_rhs {a b c : ℕ} (h : a = b) (heq : b = c) : a = c := h.trans heq

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b0_s0_le {s0 b0 k : ℕ}
    (h : s0 + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hk : (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) = k) : s0 + k ≤ 7 := hk ▸ h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma le_45_of_not_ge_46 {n : ℕ} (h : 46 ≤ n → False) : n ≤ 45 := by
  by_contra hlt; exact h (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma nat_gt_of_not_le {a m : ℕ} (h : ¬ a ≤ m) : m + 1 ≤ a := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma nat_eq_of_le_le {a m : ℕ} (h1 : m ≤ a) (h2 : a ≤ m) : a = m := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma nat_eq_of_lt_gt {a c : ℕ} (h1 : c + 1 ≤ a → False) (h2 : a + 1 ≤ c → False) : a = c := by
  by_cases hlt : a < c
  · exact False.elim (h2 (by omega))
  · by_cases hgt : c < a
    · exact False.elim (h1 (by omega))
    · omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma nat_le_five_of_le_six_ne {n : ℕ} (h1 : n ≤ 6) (h2 : n ≠ 6) : n ≤ 5 := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma not_six_zero {a b : ℕ} (hsum : a + b ≤ 6) (h : ¬ (a = 6 ∧ b = 0)) : a ≤ 5 ∨ 1 ≤ b := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma le_of_add_eq_r {a b c : ℕ} (h : a + b = c) : b ≤ c := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma le_of_add_le_r {a b c : ℕ} (h : a + b ≤ c) : b ≤ c := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma le_of_add_le_l {a b c : ℕ} (h : a + b ≤ c) : a ≤ c := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma le_of_two_mul_le_even {a k : ℕ} (h : 2 * a ≤ 2 * k) : a ≤ k := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma u2_le_of_sum {u1 u2 b0 m : ℕ} (h1 : 2 ≤ u1) (h2 : u1 + u2 ≤ b0) (hm : 2 + m = b0) : u2 ≤ m := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a0_le_4_of_d12 {d a0 s0 : ℕ} (hd : 12 ≤ d) (hs0 : s0 ≤ 7) (h2a0 : 2 * a0 + d ≤ 3 * s0) :
    a0 ≤ 4 := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a0_le_d_of_sum {a0 k2 t3 sl sc d : ℕ} (h : a0 + 2 * k2 + 3 * t3 + sl + sc = d) :
    a0 ≤ d := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a0_le_of_profile {a0 k2 t3 sl sc s0 d s_max m : ℕ}
    (hsum : a0 + 2 * k2 + 3 * t3 + sl + sc = d) (hlo : 2 * sc ≤ sl)
    (hs0 : s0 = a0 + k2 + t3 + sl) (hle : s0 ≤ s_max) (hm : 3 * s_max ≤ d + 2 * m + 1) :
    a0 ≤ m := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a_rem_eq {a0 k2 t3 sl sc d r : ℕ}
    (h : a0 + 2 * k2 + 3 * t3 + sl + sc = d) (heq : a0 + r = d) :
    2 * k2 + 3 * t3 + sl + sc = r := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b1_t3_le_two {b1_0 b1_k2 b1_t3 b1_sl b1_sc b1 b2s b2p b0 r : ℕ}
    (hB1 : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hrem : b2s + b2p + b1 + b0 = r) (hr : r ≤ b0 + 8) : b1_t3 ≤ 2 := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma heA_add_le {eA a0 d : ℕ} (h1 : eA ≤ d - a0) (h2 : a0 ≤ d) : eA + a0 ≤ d := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma le_of_add_zero_mul {a b : ℕ} (h : a + 2 * 0 ≤ b) : a ≤ b := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma le_of_add_zero_mid {a b c : ℕ} (h : a + 0 + b ≤ c) : a + b ≤ c := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma le_of_le_add_zero_mul {y u b m : ℕ} (h1 : y ≤ u + 0 * b) (h2 : u ≤ m) : y ≤ m := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma xmul {x a m b : ℕ} (h1 : x ≤ a * b) (h2 : a ≤ m) : x ≤ m * b :=
  h1.trans (Nat.mul_le_mul_right b h2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma min_nat_eq_ite (a b : ℕ) : min a b = if a ≤ b then a else b := by split_ifs <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma min2_cases (m : ℕ) :
    (m = 0 ∧ min 2 m = 0) ∨ (m = 1 ∧ min 2 m = 1) ∨ (2 ≤ m ∧ min 2 m = 2) := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma max3_cases (p qv : ℕ) :
    (max p (max qv 1) = p ∧ qv ≤ p ∧ 1 ≤ p) ∨
    (max p (max qv 1) = qv ∧ p ≤ qv ∧ 1 ≤ qv) ∨
    (max p (max qv 1) = 1 ∧ p ≤ 1 ∧ qv ≤ 1) := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma pos_or_zero (n : ℕ) :
    (1 ≤ n ∧ (if 0 < n then (1 : ℕ) else 0) = 1) ∨
    (n = 0 ∧ (if 0 < n then (1 : ℕ) else 0) = 0) := by
  by_cases h : 0 < n
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨by omega, if_neg h⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a_profile_0 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 0) :
    k2 = 0 ∧ t3 = 0 ∧ sl = 0 ∧ sc = 0 := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a_profile_1 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 1)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) : False := by
  have hsc : sc = 0 := by omega
  subst hsc; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a_profile_2 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 2)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) :
    k2 = 1 ∧ t3 = 0 ∧ sl = 0 ∧ sc = 0 := by
  have hsc : sc = 0 := by omega
  subst hsc; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a_profile_3 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 3)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) :
    (k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0) ∨ (k2 = 0 ∧ t3 = 0 ∧ sl = 2 ∧ sc = 1) := by
  have hsc : sc ≤ 1 := by omega
  interval_cases sc <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a_profile_4 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 4)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) :
    (k2 = 2 ∧ t3 = 0 ∧ sl = 0 ∧ sc = 0) ∨ (k2 = 0 ∧ t3 = 0 ∧ sl = 3 ∧ sc = 1) := by
  have hsc : sc ≤ 1 := by omega
  interval_cases sc <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma a_profile_6_k2 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 6)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) :
    k2 = 0 ∨ (k2 = 1 ∧ t3 = 0 ∧ sl = 3 ∧ sc = 1) ∨ (k2 = 3 ∧ t3 = 0 ∧ sl = 0 ∧ sc = 0) := by
  have hsc : sc ≤ 2 := by omega
  interval_cases sc <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d12_16 {d a0 s0_A eA b2s b2p b1 b0 eB1 e0 x y z w : ℕ}
    (hd_lo : 12 ≤ d) (hd_hi : d ≤ 16)
    (hs0_le : s0_A ≤ 7) (h2a0 : 2 * a0 + d ≤ 3 * s0_A) (heA : eA ≤ d - a0)
    (hrem : b2s + b2p + b1 + b0 = 16 - d)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s)
    (heB : e0 + eB1 + y + z + w ≤ exC5 (16 - d)) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have ha0_le : a0 ≤ 4 := a0_le_4_of_d12 hd_lo hs0_le h2a0
  have heA' : eA + a0 ≤ d := heA_add_le heA (ha0_le.trans (Nat.le_trans (by decide : 4 ≤ 12) hd_lo))
  interval_cases d
  · have heB' : e0 + eB1 + y + z + w ≤ 6 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 4 := eq_rhs hrem rfl
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (3+a0+3*b0+2*b1+b2p) (fa (f4 heA' (fm 3 hrem'.le) hx_a0m heB') h46) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 4 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      exact fc (3+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0 heB') h46) (by ring)
  · have heB' : e0 + eB1 + y + z + w ≤ 3 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 3 := eq_rhs hrem rfl
    have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_le
    exact fc (4+a0+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0m heB') h46) (by ring)
  · have heB' : e0 + eB1 + y + z + w ≤ 1 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 2 := eq_rhs hrem rfl
    have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_le
    exact fc (8+a0+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0m heB') h46) (by ring)
  · have heB' : e0 + eB1 + y + z + w ≤ 0 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 1 := eq_rhs hrem rfl
    have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_le
    exact fc (11+a0+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0m heB') h46) (by ring)
  · have heB' : e0 + eB1 + y + z + w ≤ 0 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 0 := eq_rhs hrem rfl
    have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_le
    exact fc (13+a0+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0m heB') h46) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d9 {a0 k2 t3 sl sc s0_A eA b2s b2p b1 b0
    b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 9)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl) (hs0_le : s0_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 7) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 8)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 72) (hxy : x + y ≤ b2s * 9)
    (heB : e0 + eB1 + y + z + w ≤ 12) (he0_le : e0 ≤ exC5 b0)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1) :
    9 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 7 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 6 := a0_le_of_profile hA_sum hsl_lo hs0A hs0_le (by decide)
  interval_cases b0
  · have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 5
    · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_m
      exact fc (5+24*b1_0+16*b1_k2+16*b1_sl+19*b2p+8*k2+3*s0_B1+8*sc) (f4 (f4 (fm 8 hA_sum.le) (fm 8 heA.le) (fm 8 hrem.le) (fm 8 heB1.le)) (f4 (fm 24 hs0B1.symm.le) (fm 27 hB1_ind) (fm 7 hx_a0m) hx_degA0) (f4 (fm 8 he0') (fm 8 hy_le) (fm 8 hz_le) (fm 8 hw_le)) (fm 8 h46)) (by ring)
    · have ha0_lo : 6 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 6 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have ht3 : b1_t3 ≤ 2 := b1_t3_le_two hB1_sum hrem (by decide)
        interval_cases b1_t3
        · exact fc (5*b1_0+2*b1_sl+4*b2p) (f4 (f4 heA.le (fm 3 hrem.symm.le) (fm 4 hB1_sum.symm.le) (fm 2 hb1sl_lo)) (f4 heB1.le (fm 9 hs0B1.symm.le) (fm 9 hB1_ind) hx_a0) (f4 he0' hy_le hz_le hw_le) h46) (by ring)
        · exact fc (3+5*b1_0+9*b1_k2+5*b1_sc+4*b1_sl+4*b2p) (f3 (f4 heA.le (fm 6 hrem.le) (fm 5 hB1_sum.le) heB1.le) (f4 hx_a0 he0' hy_le hz_le) (fa hw_le h46)) (by ring)
        · exact fc (15+5*b1_0+9*b1_k2+5*b1_sc+4*b1_sl+4*b2p) (f3 (f4 heA.le (fm 6 hrem.le) (fm 5 hB1_sum.le) heB1.le) (f4 hx_a0 he0' hy_le hz_le) (fa hw_le h46)) (by ring)
      · exact fc 0 (fa hs0A.symm.le hs0_le) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (7+12*b1+8*b1_0+8*b1_k2+8*b1_sc+12*b2p+8*k2+8*sc) (f3 (f4 (fm 8 hA_sum.le) (fm 8 heA.le) (fm 36 hrem.le) (fm 8 hB1_sum.le)) (f4 (fm 8 heB1.le) (fm 7 hx_a0m) hx_degA0 (fm 8 he0')) (f4 (fm 8 hy_le) (fm 8 hz_le) (fm 8 hw_le) (fm 8 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
      · exact fc (5+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (a0+2*b1+b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 3 hrem.le) hx_a0m) (fa heB h46)) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (2*b1+b1_0+b1_k2+b1_sc+2*b2p+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 6 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0 he0' hy_le) (f3 hz_le hw_le h46)) (by ring)
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
      · exact fc (5+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (15+20*b1+12*b2p+8*k2+8*sc) (fa (f4 (fm 8 hA_sum.le) (fm 8 heA.le) (fm 28 hrem.le) (fm 7 hx_a0m)) (f3 hx_degA0 (fm 8 heB) (fm 8 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
      · exact fc (5+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (1+34*b1+26*b2p+8*k2+8*sc) (fa (f4 (fm 8 hA_sum.le) (fm 8 heA.le) (fm 42 hrem.le) (fm 7 hx_a0m)) (f3 hx_degA0 (fm 8 heB) (fm 8 h46))) (by ring)
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (3+a0+5*b1+4*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (9+a0+5*b1+4*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (15+a0+5*b1+4*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hx_a0m) (fa heB h46)) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d10 {a0 k2 t3 sl sc s0_A eA b2s b2p b1 b0
    b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 10)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl) (hs0_le : s0_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 6) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 9)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 90) (hxy : x + y ≤ b2s * 10)
    (heB : e0 + eB1 + y + z + w ≤ 9) (he0_le : e0 ≤ exC5 b0)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1) :
    10 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 6 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 5 := a0_le_of_profile hA_sum hsl_lo hs0A hs0_le (by decide)
  interval_cases b0
  · have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (1+a0+2*b1+b1_0+b1_k2+b1_sc+2*b2p+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 4 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0m he0' hy_le) (f3 hz_le hw_le h46)) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 5 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      exact fc (3*b1+b1_0+b1_k2+b1_sc+3*b2p+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 5 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0 he0' hy_le) (f3 hz_le hw_le h46)) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (28+14*b1+9*b1_0+9*b1_k2+9*b1_sc+14*b2p+9*k2+9*sc) (f3 (f4 (fm 9 hA_sum.le) (fm 9 heA.le) (fm 41 hrem.le) (fm 9 hB1_sum.le)) (f4 (fm 9 heB1.le) (fm 8 hx_a0m) hx_degA0 (fm 9 he0')) (f4 (fm 9 hy_le) (fm 9 hz_le) (fm 9 hw_le) (fm 9 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 5 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (a0+3*b1+2*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 4 hrem.le) hx_a0m) (fa heB h46)) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 5 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (1+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (6+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (11+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (16+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d11 {a0 k2 t3 sl sc s0_A eA b2s b2p b1 b0
    b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 11)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl) (hs0_le : s0_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 5) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 10)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 110) (hxy : x + y ≤ b2s * 11)
    (heB : e0 + eB1 + y + z + w ≤ 7) (he0_le : e0 ≤ exC5 b0)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1) :
    11 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 5 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 5 := a0_le_of_profile hA_sum hsl_lo hs0A hs0_le (by decide)
  interval_cases b0
  · have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (14+25*b1+10*b1_0+10*b1_k2+10*b1_sc+25*b2p+10*k2+10*sc) (f3 (f4 (fm 10 hA_sum.le) (fm 10 heA.le) (fm 45 hrem.le) (fm 10 hB1_sum.le)) (f4 (fm 10 heB1.le) (fm 9 hx_a0m) hx_degA0 (fm 10 he0')) (f4 (fm 10 hy_le) (fm 10 hz_le) (fm 10 hw_le) (fm 10 h46))) (by ring)
  · have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (19+25*b1+10*b1_0+10*b1_k2+10*b1_sc+25*b2p+10*k2+10*sc) (f3 (f4 (fm 10 hA_sum.le) (fm 10 heA.le) (fm 55 hrem.le) (fm 10 hB1_sum.le)) (f4 (fm 10 heB1.le) (fm 9 hx_a0m) hx_degA0 (fm 10 he0')) (f4 (fm 10 hy_le) (fm 10 hz_le) (fm 10 hw_le) (fm 10 h46))) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (1+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (6+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (11+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (16+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d9_11 {d a0 k2 t3 sl sc s0_A eA b2s b2p b1 b0
    b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hd_lo : 9 ≤ d) (hd_hi : d ≤ 11)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs0_le : s0_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6)
    (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (heB : e0 + eB1 + y + z + w ≤ exC5 (16 - d))
    (he0_le : e0 ≤ exC5 b0)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  interval_cases d
  · exact arith_d9 hA_sum hsl_lo hsl_hi heA hs0A hs0_le (eq_rhs hrem rfl) hb2_le hb2p_k2
      hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0 hx_lo hx_a0 (le_rhs hx_degA0 rfl)
      (le_rhs hx_degA rfl) hxy (le_rhs heB (by simp [exC5])) he0_le hy_le hz_le hw_le
  · exact arith_d10 hA_sum hsl_lo hsl_hi heA hs0A hs0_le (eq_rhs hrem rfl) hb2_le hb2p_k2
      hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0 hx_lo hx_a0 (le_rhs hx_degA0 rfl)
      (le_rhs hx_degA rfl) hxy (le_rhs heB (by simp [exC5])) he0_le hy_le hz_le hw_le
  · exact arith_d11 hA_sum hsl_lo hsl_hi heA hs0A hs0_le (eq_rhs hrem rfl) hb2_le hb2p_k2
      hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0 hx_lo hx_a0 (le_rhs hx_degA0 rfl)
      (le_rhs hx_degA rfl) hxy (le_rhs heB (by simp [exC5])) he0_le hy_le hz_le hw_le

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d8_simple_e0_zero {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 x y z w : ℕ}
    (hnot : ¬ (a0 = 5 ∧ b0 = 1))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 8)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 8) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (h0a : s0_A + b0 ≤ 7) (h0b : s1_A + b0 ≤ 8) (h0c : s2_A + b0 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 7)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 56) (hxy : x + y ≤ b2s * 8)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 6)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 8)
    (hyzw_deg : y + z + w ≤ b0 * 8) (heB : y + z + w + eB1 ≤ 16)
    (hdeg_tot : 2 * (8 + eA + 2 * b2p + b1 + x + eB1 + y + z + w) ≤ 136) :
    8 + eA + 2 * b2p + b1 + x + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 7 := le_of_add_le_r h0a
  have ha0_le : a0 ≤ 6 := a0_le_of_profile hA_sum hsl_lo hs0A (le_of_add_le_l h0a) (by decide)
  interval_cases b0
  · by_cases ha0_m : a0 ≤ 5
    · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_m
      exact fc (35+46*b1_0+30*b1_k2+31*b1_sl+32*b2p+14*k2+14*sc) (f4 (f4 (fm 14 hA_sum.le) (fm 14 heA.le) (fm 12 hrem.le) (fm 2 hB1_sum.symm.le)) (f4 hb1sl_lo (fm 14 heB1.le) (fm 48 hs0B1.symm.le) (fm 48 hB1_ind)) (f4 (fm 12 hx_a0m) (fm 2 hx_degA0) (fm 14 hy_le) (fm 14 hz_le)) (fa (fm 14 hw_le) (fm 14 h46))) (by ring)
    · have ha0_lo : 6 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 6 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      exact fc (1+10*b1_0+6*b1_k2+7*b1_sl+8*b2p) (f3 (f4 (fm 2 heA.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 2 heB1.le)) (f4 (fm 12 hs0B1.symm.le) (fm 12 hB1_ind) (fm 2 hx_a0) (fm 2 hy_le)) (f3 (fm 2 hz_le) (fm 2 hw_le) (fm 2 h46))) (by ring)
  · by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (7+17*b1_0+12*b1_k2+2*b1_sc+10*b1_sl+10*b2p+7*k2+7*sc) (f4 (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 16 hrem.le) (fm 2 hB1_sum.le)) (f4 (fm 7 heB1.le) (fm 15 hs0B1.symm.le) (fm 15 hB1_ind) (fm 6 hx_a0m)) (f4 hx_degA0 (fm 7 hy_le) (fm 7 hz_le) (fm 7 hw_le)) (fm 7 h46)) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (17+4*b1+7*b1_0+7*b1_k2+7*b1_sc+4*b2p+7*k2+7*sc) (f3 (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 32 hrem.le) (fm 7 hB1_sum.le)) (f4 (fm 7 heB1.le) (fm 6 hx_a0m) hx_degA0 (fm 7 hy_le)) (f3 (fm 7 hz_le) (fm 7 hw_le) (fm 7 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (5+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (9+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (8+23*b1_0+23*b1_k2+23*b1_sc+121*sl) (f4 (f4 (fm 26 hA_sum.symm.le) (fm 13 hsl_lo) (fm 41 heA.le) (fm 201 hs0A.symm.le)) (f4 (fm 133 hrem.le) (fm 18 hb2p_k2) (fm 23 hB1_sum.le) (fm 23 heB1.le)) (f4 (fm 16 hx_a0m) (fm 25 hx_degA0) (fm 23 hy_le) (fm 23 hz_le)) (f4 (fm 23 hw_le) (fm 201 h0a) (fm 18 heB) (fm 41 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (11+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (15+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (2+b1_0+b1_k2+b1_sc+4*k2+5*sl) (f4 (f4 (fm 2 hA_sum.symm.le) hsl_lo heA.le (fm 9 hs0A.symm.le)) (f4 (fm 6 hrem.le) hB1_sum.le heB1.le hx_lo) (f4 hx_degA0 hxy hz_le hw_le) (fa (fm 9 h0a) h46)) (by ring)
  · exact fc (3+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (9+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (15+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d8_simple_e0_pos {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 8)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 8) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_lo : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (hb2 : 2 ≤ b0) (hs06 : s0_A ≤ 6) (hs16 : s1_A ≤ 6) (hs27 : s2_A ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 7)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 56) (hxy : x + y ≤ b2s * 8)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 6)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 8)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * 8) (heB : y + z + w + e0 + eB1 ≤ 16)
    (hdeg_tot : 2 * (8 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 136) :
    8 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 8 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 5 := a0_le_of_profile hA_sum hsl_lo hs0A hs06 (by decide)
  interval_cases b0
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (10+4*b1+7*b1_0+7*b1_k2+7*b1_sc+4*b2p+7*k2+7*sc) (f3 (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 32 hrem.le) (fm 7 hB1_sum.le)) (f4 (fm 7 heB1.le) (fm 6 hx_a0m) hx_degA0 (fm 7 hy_le)) (f4 (fm 7 hz_le) (fm 7 hw_le) (fm 7 he0') (fm 7 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
          exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
        · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
      · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
          exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
        · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (7+11*b1+4*b2p+7*k2+7*sc) (fa (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 18 hrem.le) (fm 6 hx_a0m)) (f3 hx_degA0 (fm 7 heB) (fm 7 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
          exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
        · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
      · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
          exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
        · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (1+17*b1+10*b2p+7*k2+7*sc) (fa (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 24 hrem.le) (fm 6 hx_a0m)) (f3 hx_degA0 (fm 7 heB) (fm 7 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 5 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
        exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
      · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
  · have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    exact fc (1+4*b1+7*b1_0+7*b1_k2+7*b1_sc+4*b2p+7*k2+7*sc) (f3 (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 53 hrem.le) (fm 7 hB1_sum.le)) (f4 (fm 7 heB1.le) hx_degA0 (fm 6 hxy) hy_le) (f4 (fm 7 hz_le) (fm 7 hw_le) (fm 7 he0') (fm 7 h46))) (by ring)
  · have he0' : e0 ≤ 9 := le_rhs he0_le (by simp [exC5])
    exact fc (4+a0+b1_0+b1_k2+b1_sc+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 8 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 12 := le_rhs he0_le (by simp [exC5])
    exact fc (8+a0+b1_0+b1_k2+b1_sc+b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 9 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 16 := le_rhs he0_le (by simp [exC5])
    exact fc (13+a0+b1_0+b1_k2+b1_sc+2*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 10 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d7_simple_e0_zero {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 x y z w : ℕ}
    (hnot : ¬ ((a0 = 5 ∧ b0 = 1) ∨ (a0 = 4 ∧ b0 = 2) ∨
      (a0 = 3 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 7)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 9) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (h0a : s0_A + b0 ≤ 7) (h0b : s1_A + b0 ≤ 8) (h0c : s2_A + b0 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 6)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 42) (hxy : x + y ≤ b2s * 7)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 5)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 7)
    (hyzw_deg : y + z + w ≤ b0 * 7) (heB : y + z + w + eB1 ≤ 20)
    (hdeg_tot : 2 * (7 + eA + 2 * b2p + b1 + x + eB1 + y + z + w) ≤ 119) :
    7 + eA + 2 * b2p + b1 + x + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 7 := le_of_add_le_r h0a
  have ha0_le : a0 ≤ 7 := a0_le_d_of_sum hA_sum
  interval_cases b0
  · by_cases ha0_m : a0 ≤ 6
    · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_m
      exact fc (5+48*b1_0+30*b1_k2+33*b1_sl+36*b2p+12*k2+12*sc) (f4 (f4 (fm 12 hA_sum.le) (fm 12 heA.le) (fm 6 hrem.le) (fm 6 hB1_sum.symm.le)) (f4 (fm 3 hb1sl_lo) (fm 12 heB1.le) (fm 54 hs0B1.symm.le) (fm 54 hB1_ind)) (f4 (fm 10 hx_a0m) (fm 2 hx_degA0) (fm 12 hy_le) (fm 12 hz_le)) (fa (fm 12 hw_le) (fm 12 h46))) (by ring)
    · have ha0_lo : 7 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 7 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hb2s_le : b2s ≤ 6 := le_of_add_le_l hb2_le
      interval_cases b2s
      · exact fc (20+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (15+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (10+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (5+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (1+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (fa (f4 (fm 2 hrem.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fm 6 hB1_ind)) (by ring)
      · exact fc (5+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (fa (f4 (fm 2 hrem.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fm 6 hB1_ind)) (by ring)
  · by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (7+14*b1_0+10*b1_k2+2*b1_sc+8*b1_sl+8*b2p+6*k2+6*sc) (f4 (f4 (fm 6 hA_sum.le) (fm 6 heA.le) (fm 14 hrem.le) (fm 2 hB1_sum.le)) (f4 (fm 6 heB1.le) (fm 12 hs0B1.symm.le) (fm 12 hB1_ind) (fm 5 hx_a0m)) (f4 hx_degA0 (fm 6 hy_le) (fm 6 hz_le) (fm 6 hw_le)) (fm 6 h46)) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (14+18*b1_0+15*b1_k2+9*b1_sc+6*b1_sl+6*b2p+12*k2+12*sc) (f4 (f4 (fm 12 hA_sum.le) (fm 12 heA.le) (fm 45 hrem.le) (fm 9 hB1_sum.le)) (f4 (fm 12 heB1.le) (fm 9 hs0B1.symm.le) (fm 9 hB1_ind) (fm 10 hx_a0m)) (f4 (fm 2 hx_degA0) (fm 12 hy_le) (fm 12 hz_le) (fm 12 hw_le)) (fm 12 h46)) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (7+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (1+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · by_cases ha0_m : a0 ≤ 2
    · have hx_a0m : x ≤ 2 * b2s := xmul hx_a0 ha0_m
      exact fc (1+a0+b1_0+b1_k2+b1_sc+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 5 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0m hy_le hz_le) (fa hw_le h46)) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact False.elim (hnot (by decide))
      · exact fc (9+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (1+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
      · exact fc (2+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (5+6*b1_0+6*b1_k2+6*b1_sc+9*k2+3*sc+6*sl) (f4 (f4 (fm 3 hA_sum.le) (fm 6 heA.le) (fm 9 hs0A.symm.le) (fm 36 hrem.le)) (f4 (fm 6 hB1_sum.le) (fm 6 heB1.le) (fm 4 hx_a0m) (fm 2 hx_degA0)) (f4 (fm 6 hy_le) (fm 6 hz_le) (fm 6 hw_le) (fm 9 h0a)) (fm 6 h46)) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (15+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (2+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
      · exact fc (3+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · exact fc (1+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (7+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (13+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d7_simple_e0_pos {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hnot : ¬ ((a0 = 4 ∧ b0 = 2) ∨ (a0 = 3 ∧ b0 = 3) ∨
      (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 7)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 9) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_lo : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (hb2 : 2 ≤ b0) (hs06 : s0_A ≤ 6) (hs16 : s1_A ≤ 6) (hs27 : s2_A ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 6)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 42) (hxy : x + y ≤ b2s * 7)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 5)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 7)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * 7) (heB : y + z + w + e0 + eB1 ≤ 20)
    (hdeg_tot : 2 * (7 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 119) :
    7 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 9 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 5 := a0_le_of_profile hA_sum hsl_lo hs0A hs06 (by decide)
  interval_cases b0
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (2+18*b1_0+15*b1_k2+9*b1_sc+6*b1_sl+6*b2p+12*k2+12*sc) (f4 (f4 (fm 12 hA_sum.le) (fm 12 heA.le) (fm 45 hrem.le) (fm 9 hB1_sum.le)) (f4 (fm 12 heB1.le) (fm 9 hs0B1.symm.le) (fm 9 hB1_ind) (fm 10 hx_a0m)) (f4 (fm 2 hx_degA0) (fm 12 hy_le) (fm 12 hz_le) (fm 12 hw_le)) (fa (fm 12 he0') (fm 12 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
        have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
        exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
  · by_cases ha0_m : a0 ≤ 2
    · have hx_a0m : x ≤ 2 * b2s := xmul hx_a0 ha0_m
      exact fc (2*a0+2*b1_0+2*b1_k2+2*b1_sc+2*k2+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 7 hrem.le) (fm 2 hB1_sum.le)) (f4 (fm 2 heB1.le) (fm 2 hx_a0m) hy_le hz_le) (f3 hw_le hyzw_deg (fm 2 h46))) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact False.elim (hnot (by decide))
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
        have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
        exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
  · by_cases ha0_m : a0 ≤ 2
    · have hx_a0m : x ≤ 2 * b2s := xmul hx_a0 ha0_m
      exact fc (1+a0+b1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 2 hrem.le) hx_a0m) (fa heB h46)) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact fc (1+2*b1+b2p) (fa (f4 heA.le (fm 3 hrem.le) hx_a0 heB) h46) (by ring)
        · exact fc (2*b1+b2p) (fa (f4 heA.le (fm 3 hrem.le) hx_a0 heB) h46) (by ring)
      · exact False.elim (hnot (by decide))
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
        have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
        exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
  · have hB0' : s0_A + 2 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (11+9*b1+3*b2p+6*k2+6*sc) (fa (f4 (fm 6 hA_sum.le) (fm 6 heA.le) (fm 15 hrem.le) (fm 5 hx_a0m)) (f3 hx_degA0 (fm 6 heB) (fm 6 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (b1_0+b1_k2+b1_sc+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 7 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
      · exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have he0' : e0 ≤ 9 := le_rhs he0_le (by simp [exC5])
    exact fc (3+2*a0+2*k2+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 14 hrem.le) (fm 2 hxy)) (f4 (fm 2 hz_deg) hw_le hw_deg (fm 2 he0')) (fm 2 h46)) (by ring)
  · have he0' : e0 ≤ 12 := le_rhs he0_le (by simp [exC5])
    exact fc (1+a0+b1_0+b1_k2+b1_sc+2*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 9 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 16 := le_rhs he0_le (by simp [exC5])
    exact fc (5+a0+b1_0+b1_k2+b1_sc+3*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 10 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 20 := le_rhs he0_le (by simp [exC5])
    exact fc (11+a0+b1_0+b1_k2+b1_sc+4*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 11 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)

end Erdos556C5
