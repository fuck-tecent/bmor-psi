import Conjectures.ArxivProblems.BinaryMatching.Certificate

/-
来源：GuillaumeBAUD-coder/open-math-agents，完整 BGS 证明；Apache-2.0。
变更：拆分模块、展开二元空间缩写、删除不符合平台静态规则的注释；数学内容保留。
-/
open scoped BigOperators

namespace OMA.BGS

lemma IsTree.card {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} {A : Finset α} {N : Finset (Finset α)}, IsTree k A N → A.card = 2 ^ k
  | 0, _, _, h => h.1
  | k + 1, _, _, h => by
    obtain ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h₁, h₂, _⟩ := h
    rw [← hunion, Finset.card_union_of_disjoint hdisj, h₁.card, h₂.card]
    ring

lemma IsTree.mem_self {α : Type*} [DecidableEq α] {k : ℕ} {A : Finset α}
    {N : Finset (Finset α)} (h : IsTree k A N) : A ∈ N := by
  cases k with
  | zero => rw [h.2]; exact Finset.mem_singleton_self A
  | succ k =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
    exact Finset.mem_insert_self A _

lemma IsTree.subset_root {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} {A : Finset α} {N : Finset (Finset α)}, IsTree k A N → ∀ C ∈ N, C ⊆ A
  | 0, _, _, h, C, hC => by
    rw [h.2] at hC
    rw [Finset.mem_singleton.1 hC]
  | k + 1, _, _, h, C, hC => by
    obtain ⟨A₁, A₂, N₁, N₂, _, hunion, h₁, h₂, rfl⟩ := h
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact Finset.Subset.refl _
    · rcases Finset.mem_union.1 hC with hC | hC
      · exact (h₁.subset_root C hC).trans (hunion ▸ Finset.subset_union_left)
      · exact (h₂.subset_root C hC).trans (hunion ▸ Finset.subset_union_right)

lemma IsTree.zz0a {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} {A : Finset α} {N : Finset (Finset α)}, IsTree k A N → ∀ C ∈ N, C.Nonempty
  | 0, A, _, h, C, hC => by
    have hcard : A.card = 1 := h.1
    rw [h.2] at hC
    rw [Finset.mem_singleton.1 hC]
    exact Finset.card_pos.1 (by omega)
  | k + 1, A, _, h, C, hC => by
    have hcard : A.card = 2 ^ (k + 1) := h.card
    obtain ⟨_, _, _, _, _, _, h₁, h₂, rfl⟩ := h
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact Finset.card_pos.1 (by rw [hcard]; positivity)
    · rcases Finset.mem_union.1 hC with hC | hC
      · exact h₁.zz0a C hC
      · exact h₂.zz0a C hC

lemma IsTree.card_eq_root {α : Type*} [DecidableEq α] {k : ℕ} {A : Finset α}
    {N : Finset (Finset α)} (h : IsTree k A N) {C : Finset α} (hC : C ∈ N)
    (hcard : C.card = 2 ^ k) : C = A :=
  Finset.eq_of_subset_of_card_le (h.subset_root C hC) (by rw [h.card, hcard])

lemma mem_treesOn {α : Type*} [DecidableEq α] {k : ℕ} {A : Finset α}
    {N : Finset (Finset α)} : N ∈ treesOn k A ↔ IsTree k A N := by
  classical
  simp only [treesOn, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro C hC
  exact Finset.mem_powerset.2 (h.subset_root C hC)

lemma IsTree.zz1g {α : Type*} [DecidableEq α] {k : ℕ} {A : Finset α}
    {A₁ A₂ B₁ B₂ : Finset α} {N₁ N₂ M₁ M₂ : Finset (Finset α)}
    (hdisjA : Disjoint A₁ A₂) (hunionA : A₁ ∪ A₂ = A)
    (hA₁ : IsTree k A₁ N₁) (hA₂ : IsTree k A₂ N₂)
    (hdisjB : Disjoint B₁ B₂) (hunionB : B₁ ∪ B₂ = A)
    (hB₁ : IsTree k B₁ M₁) (hB₂ : IsTree k B₂ M₂)
    (heq : insert A (N₁ ∪ N₂) = insert A (M₁ ∪ M₂)) :
    (A₁ = B₁ ∧ A₂ = B₂ ∧ N₁ = M₁ ∧ N₂ = M₂) ∨
    (A₁ = B₂ ∧ A₂ = B₁ ∧ N₁ = M₂ ∧ N₂ = M₁) := by
  classical
  have hAcard : A.card = 2 ^ (k + 1) := by
    rw [← hunionA, Finset.card_union_of_disjoint hdisjA, hA₁.card, hA₂.card]; ring
  have hB1_mem : B₁ ∈ insert A (N₁ ∪ N₂) := by
    rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hB₁.mem_self)
  have hB1_ne_A : B₁ ≠ A := by
    intro h
    have := congrArg Finset.card h
    rw [hB₁.card, hAcard] at this
    have : 0 < 2 ^ k := by positivity
    omega
  have hB1_in : B₁ ∈ N₁ ∪ N₂ := (Finset.mem_insert.1 hB1_mem).resolve_left hB1_ne_A
  have hsub_recover : ∀ {X₁ X₂ : Finset α} {K₁ K₂ : Finset (Finset α)},
      Disjoint X₁ X₂ → X₁ ∪ X₂ = A → IsTree k X₁ K₁ → IsTree k X₂ K₂ →
      (insert A (K₁ ∪ K₂)).filter (fun C => C ⊆ X₁) = K₁ := by
    intro X₁ X₂ K₁ K₂ hd hu hK₁ hK₂
    ext C
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hC | hC, hsub⟩
      · have := Finset.card_le_card hsub
        rw [hAcard, hK₁.card] at this
        have : 0 < 2 ^ k := by positivity
        omega
      · exact hC
      · obtain ⟨x, hx⟩ := hK₂.zz0a C hC
        exact (Finset.disjoint_left.1 hd (hsub hx) (hK₂.subset_root C hC hx)).elim
    · intro hC
      exact ⟨Or.inr (Or.inl hC), hK₁.subset_root C hC⟩
  have hsub_recover₂ : ∀ {X₁ X₂ : Finset α} {K₁ K₂ : Finset (Finset α)},
      Disjoint X₁ X₂ → X₁ ∪ X₂ = A → IsTree k X₁ K₁ → IsTree k X₂ K₂ →
      (insert A (K₁ ∪ K₂)).filter (fun C => C ⊆ X₂) = K₂ := by
    intro X₁ X₂ K₁ K₂ hd hu hK₁ hK₂
    rw [Finset.union_comm K₁ K₂]
    exact hsub_recover hd.symm (by rw [Finset.union_comm, hu]) hK₂ hK₁
  rcases Finset.mem_union.1 hB1_in with hB1_N1 | hB1_N2
  · have h1 : A₁ = B₁ := (hA₁.card_eq_root hB1_N1 hB₁.card).symm
    have h2 : A₂ = B₂ := by
      have hA2 : A \ A₁ = A₂ := by rw [← hunionA, Finset.union_sdiff_cancel_left hdisjA]
      have hB2 : A \ B₁ = B₂ := by rw [← hunionB, Finset.union_sdiff_cancel_left hdisjB]
      rw [← hA2, ← hB2, h1]
    have hN1 : N₁ = M₁ := by
      rw [← hsub_recover hdisjA hunionA hA₁ hA₂, heq, h1, hsub_recover hdisjB hunionB hB₁ hB₂]
    have hN2 : N₂ = M₂ := by
      rw [← hsub_recover₂ hdisjA hunionA hA₁ hA₂, heq, h2, hsub_recover₂ hdisjB hunionB hB₁ hB₂]
    exact Or.inl ⟨h1, h2, hN1, hN2⟩
  · have h1 : A₂ = B₁ := (hA₂.card_eq_root hB1_N2 hB₁.card).symm
    have h2 : A₁ = B₂ := by
      have hA1 : A \ A₂ = A₁ := by rw [← hunionA, Finset.union_sdiff_cancel_right hdisjA]
      have hB2 : A \ B₁ = B₂ := by rw [← hunionB, Finset.union_sdiff_cancel_left hdisjB]
      rw [← hA1, ← hB2, h1]
    have hN1 : N₁ = M₂ := by
      rw [← hsub_recover hdisjA hunionA hA₁ hA₂, heq, h2, hsub_recover₂ hdisjB hunionB hB₁ hB₂]
    have hN2 : N₂ = M₁ := by
      rw [← hsub_recover₂ hdisjA hunionA hA₁ hA₂, heq, h1, hsub_recover hdisjB hunionB hB₁ hB₂]
    exact Or.inr ⟨h2, h1, hN1, hN2⟩

lemma isGoodTree_zero {α : Type*} [DecidableEq α] {s : ℕ} (b : α → BinarySpace s × BinarySpace s)
    {A : Finset α} (hA : A.card = 1) : IsGoodTree b ({A} : Finset (Finset α)) := by
  intro C₁ hC₁ C₂ hC₂ hdisj _ _
  rw [Finset.mem_singleton.1 hC₁, Finset.mem_singleton.1 hC₂] at hdisj
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
  exact (Finset.disjoint_left.1 hdisj hx hx).elim

lemma isGoodTree_succ_iff {α : Type*} [DecidableEq α] {s : ℕ} (b : α → BinarySpace s × BinarySpace s)
    {k : ℕ} {A A₁ A₂ : Finset α} {N₁ N₂ : Finset (Finset α)}
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A)
    (h₁ : IsTree k A₁ N₁) (h₂ : IsTree k A₂ N₂) :
    IsGoodTree b (insert A (N₁ ∪ N₂)) ↔
      IsGoodTree b N₁ ∧ IsGoodTree b N₂ ∧ symp (bSum b A₁) (bSum b A₂) = 0 := by
  constructor
  · intro hg
    refine ⟨?_, ?_, ?_⟩
    · intro C₁ hC₁ C₂ hC₂ hd hc hu
      exact hg C₁ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC₁))
        C₂ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC₂)) hd hc
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
    · intro C₁ hC₁ C₂ hC₂ hd hc hu
      exact hg C₁ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC₁))
        C₂ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC₂)) hd hc
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu))
    · refine hg A₁ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h₁.mem_self))
        A₂ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h₂.mem_self))
        hdisj (by rw [h₁.card, h₂.card]) ?_
      rw [hunion]
      exact Finset.mem_insert_self A _
  · rintro ⟨hg₁, hg₂, hsymp⟩ C₁ hC₁ C₂ hC₂ hd hc hu
    have htree : IsTree (k + 1) A (insert A (N₁ ∪ N₂)) :=
      ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h₁, h₂, rfl⟩
    have hC1ne : C₁ ≠ A := by
      rintro rfl
      obtain ⟨x, hx⟩ := htree.zz0a C₂ hC₂
      exact Finset.disjoint_left.1 hd (htree.subset_root C₂ hC₂ hx) hx
    have hC2ne : C₂ ≠ A := by
      rintro rfl
      obtain ⟨x, hx⟩ := htree.zz0a C₁ hC₁
      exact Finset.disjoint_right.1 hd (htree.subset_root C₁ hC₁ hx) hx
    have hC1' := (Finset.mem_insert.1 hC₁).resolve_left hC1ne
    have hC2' := (Finset.mem_insert.1 hC₂).resolve_left hC2ne
    rcases Finset.mem_union.1 hC1' with hC1_1 | hC1_2 <;>
    rcases Finset.mem_union.1 hC2' with hC2_1 | hC2_2
    · have hu1 : C₁ ∪ C₂ ∈ N₁ := by
        rcases Finset.mem_insert.1 hu with huA | hu12
        · exfalso
          obtain ⟨x, hx⟩ := h₂.zz0a A₂ h₂.mem_self
          have hxA : x ∈ A := hunion ▸ Finset.mem_union_right A₁ hx
          rw [← huA] at hxA
          rcases Finset.mem_union.1 hxA with hx1 | hx2
          · exact Finset.disjoint_left.1 hdisj (h₁.subset_root C₁ hC1_1 hx1) hx
          · exact Finset.disjoint_left.1 hdisj (h₁.subset_root C₂ hC2_1 hx2) hx
        · rcases Finset.mem_union.1 hu12 with h1 | h2
          · exact h1
          · exfalso
            obtain ⟨x, hx⟩ := h₁.zz0a C₁ hC1_1
            exact Finset.disjoint_left.1 hdisj (h₁.subset_root C₁ hC1_1 hx)
              (h₂.subset_root _ h2 (Finset.mem_union_left _ hx))
      exact hg₁ C₁ hC1_1 C₂ hC2_1 hd hc hu1
    · have huA : C₁ ∪ C₂ = A := by
        rcases Finset.mem_insert.1 hu with huA | hu12
        · exact huA
        · rcases Finset.mem_union.1 hu12 with h1 | h2
          · exfalso
            obtain ⟨x, hx⟩ := h₂.zz0a C₂ hC2_2
            exact Finset.disjoint_left.1 hdisj
              (h₁.subset_root _ h1 (Finset.mem_union_right _ hx)) (h₂.subset_root C₂ hC2_2 hx)
          · exfalso
            obtain ⟨x, hx⟩ := h₁.zz0a C₁ hC1_1
            exact Finset.disjoint_left.1 hdisj (h₁.subset_root C₁ hC1_1 hx)
              (h₂.subset_root _ h2 (Finset.mem_union_left _ hx))
      have hC1_eq : C₁ = A₁ := by
        apply Finset.Subset.antisymm (h₁.subset_root C₁ hC1_1)
        intro x hx
        have hxU : x ∈ C₁ ∪ C₂ := huA.symm ▸ hunion ▸ Finset.mem_union_left A₂ hx
        rcases Finset.mem_union.1 hxU with hx1 | hx2
        · exact hx1
        · exact (Finset.disjoint_left.1 hdisj hx (h₂.subset_root C₂ hC2_2 hx2)).elim
      have hC2_eq : C₂ = A₂ := by
        apply Finset.Subset.antisymm (h₂.subset_root C₂ hC2_2)
        intro x hx
        have hxU : x ∈ C₁ ∪ C₂ := huA.symm ▸ hunion ▸ Finset.mem_union_right A₁ hx
        rcases Finset.mem_union.1 hxU with hx1 | hx2
        · exact (Finset.disjoint_left.1 hdisj (h₁.subset_root C₁ hC1_1 hx1) hx).elim
        · exact hx2
      rw [hC1_eq, hC2_eq]; exact hsymp
    · have huA : C₁ ∪ C₂ = A := by
        rcases Finset.mem_insert.1 hu with huA | hu12
        · exact huA
        · rcases Finset.mem_union.1 hu12 with h1 | h2
          · exfalso
            obtain ⟨x, hx⟩ := h₂.zz0a C₁ hC1_2
            exact Finset.disjoint_left.1 hdisj
              (h₁.subset_root _ h1 (Finset.mem_union_left _ hx)) (h₂.subset_root C₁ hC1_2 hx)
          · exfalso
            obtain ⟨x, hx⟩ := h₁.zz0a C₂ hC2_1
            exact Finset.disjoint_left.1 hdisj (h₁.subset_root C₂ hC2_1 hx)
              (h₂.subset_root _ h2 (Finset.mem_union_right _ hx))
      have hC1_eq : C₁ = A₂ := by
        apply Finset.Subset.antisymm (h₂.subset_root C₁ hC1_2)
        intro x hx
        have hxU : x ∈ C₁ ∪ C₂ := huA.symm ▸ hunion ▸ Finset.mem_union_right A₁ hx
        rcases Finset.mem_union.1 hxU with hx1 | hx2
        · exact hx1
        · exact (Finset.disjoint_left.1 hdisj (h₁.subset_root C₂ hC2_1 hx2) hx).elim
      have hC2_eq : C₂ = A₁ := by
        apply Finset.Subset.antisymm (h₁.subset_root C₂ hC2_1)
        intro x hx
        have hxU : x ∈ C₁ ∪ C₂ := huA.symm ▸ hunion ▸ Finset.mem_union_left A₂ hx
        rcases Finset.mem_union.1 hxU with hx1 | hx2
        · exact (Finset.disjoint_left.1 hdisj hx (h₂.subset_root C₁ hC1_2 hx1)).elim
        · exact hx2
      rw [hC1_eq, hC2_eq, symp_symm]; exact hsymp
    · have hu2 : C₁ ∪ C₂ ∈ N₂ := by
        rcases Finset.mem_insert.1 hu with huA | hu12
        · exfalso
          obtain ⟨x, hx⟩ := h₁.zz0a A₁ h₁.mem_self
          have hxA : x ∈ A := hunion ▸ Finset.mem_union_left A₂ hx
          rw [← huA] at hxA
          rcases Finset.mem_union.1 hxA with hx1 | hx2
          · exact Finset.disjoint_left.1 hdisj hx (h₂.subset_root C₁ hC1_2 hx1)
          · exact Finset.disjoint_left.1 hdisj hx (h₂.subset_root C₂ hC2_2 hx2)
        · rcases Finset.mem_union.1 hu12 with h1 | h2
          · exfalso
            obtain ⟨x, hx⟩ := h₂.zz0a C₁ hC1_2
            exact Finset.disjoint_left.1 hdisj
              (h₁.subset_root _ h1 (Finset.mem_union_left _ hx)) (h₂.subset_root C₁ hC1_2 hx)
          · exact h2
      exact hg₂ C₁ hC1_2 C₂ hC2_2 hd hc hu2

lemma zz1t {α : Type*} [DecidableEq α] (x : α) :
    orderings ({x} : Finset α) = {[x]} := by
  ext w
  rw [zz02, Finset.mem_singleton]
  constructor
  · rintro ⟨hnd, hfin⟩
    have hlen : w.length = 1 := by
      rw [← List.toFinset_card_of_nodup hnd, hfin, Finset.card_singleton]
    rcases List.length_eq_one_iff.1 hlen with ⟨a, rfl⟩
    have ha : a = x := by
      have : a ∈ ({x} : Finset α) := hfin ▸ List.mem_toFinset.2 (List.mem_singleton_self a)
      exact Finset.mem_singleton.1 this
    rw [ha]
  · rintro rfl
    exact ⟨List.nodup_singleton x, by simp⟩

lemma zz1s {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {A : Finset α} {a b : ℕ} (hcard : A.card = a + b) (f : List α → β) :
    ∑ w ∈ orderings A, f w =
      ∑ A₁ ∈ A.powersetCard a, ∑ w₁ ∈ orderings A₁, ∑ w₂ ∈ orderings (A \ A₁),
        f (w₁ ++ w₂) := by
  let S_rhs : Finset (Σ _A₁ : Finset α, List α × List α) :=
    (A.powersetCard a).sigma (fun A₁ => (orderings A₁) ×ˢ (orderings (A \ A₁)))
  have hrhs : ∑ p ∈ S_rhs, f (p.2.1 ++ p.2.2) =
      ∑ A₁ ∈ A.powersetCard a, ∑ w₁ ∈ orderings A₁, ∑ w₂ ∈ orderings (A \ A₁),
        f (w₁ ++ w₂) := by
    simp only [S_rhs, Finset.sum_sigma, Finset.sum_product]
  rw [← hrhs]
  refine Finset.sum_bij (fun w _ => ⟨(w.take a).toFinset, (w.take a, w.drop a)⟩) ?_ ?_ ?_ ?_
  · intro w hw
    rcases zz02.1 hw with ⟨hnd, hfin⟩
    have hlen : w.length = a + b := (zz04 hw).trans hcard
    have hnd_app : (w.take a ++ w.drop a).Nodup := by rwa [List.take_append_drop]
    obtain ⟨hnd1, hnd2, hdisj_list⟩ := List.nodup_append.1 hnd_app
    have hdisj : Disjoint (w.take a).toFinset (w.drop a).toFinset :=
      Finset.disjoint_left.2 fun x hx1 hx2 =>
        hdisj_list x (List.mem_toFinset.1 hx1) x (List.mem_toFinset.1 hx2) rfl
    have hunion : (w.take a).toFinset ∪ (w.drop a).toFinset = A := by
      rw [← List.toFinset_append, List.take_append_drop, hfin]
    have hsub1 : (w.take a).toFinset ⊆ A := hunion ▸ Finset.subset_union_left
    have hcard1 : (w.take a).toFinset.card = a := by
      rw [List.toFinset_card_of_nodup hnd1, List.length_take, hlen]
      omega
    have hdrop_eq : (w.drop a).toFinset = A \ (w.take a).toFinset := by
      rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
    simp only [S_rhs, Finset.mem_sigma, Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨⟨hsub1, hcard1⟩, zz02.2 ⟨hnd1, rfl⟩, zz02.2 ⟨hnd2, hdrop_eq⟩⟩
  · intro w₁ _ w₂ _ h
    have hp : (w₁.take a, w₁.drop a) = (w₂.take a, w₂.drop a) :=
      congrArg (fun p : Σ _A₁ : Finset α, List α × List α => p.2) h
    obtain ⟨ht, hd⟩ := Prod.mk.inj hp
    rw [← List.take_append_drop a w₁, ← List.take_append_drop a w₂, ht, hd]
  · intro p hp
    rcases p with ⟨A₁, ⟨u, v⟩⟩
    simp only [S_rhs, Finset.mem_sigma, Finset.mem_product, Finset.mem_powersetCard] at hp
    obtain ⟨⟨hA₁sub, hA₁card⟩, hu, hv⟩ := hp
    rcases zz02.1 hu with ⟨hund, hufin⟩
    rcases zz02.1 hv with ⟨hvnd, hvfin⟩
    have hulen : u.length = a := (zz04 hu).trans hA₁card
    have hnd_uv : (u ++ v).Nodup := by
      refine List.nodup_append.2 ⟨hund, hvnd, fun x hx y hy hxy => ?_⟩
      subst hxy
      have hx1 : x ∈ A₁ := hufin ▸ List.mem_toFinset.2 hx
      have hx2 : x ∈ A \ A₁ := hvfin ▸ List.mem_toFinset.2 hy
      exact (Finset.mem_sdiff.1 hx2).2 hx1
    have hfin_uv : (u ++ v).toFinset = A := by
      rw [List.toFinset_append, hufin, hvfin, Finset.union_sdiff_of_subset hA₁sub]
    refine ⟨u ++ v, zz02.2 ⟨hnd_uv, hfin_uv⟩, ?_⟩
    simp [List.take_left' hulen, List.drop_left' hulen, hufin]
  · intro w _
    rw [List.take_append_drop]

def treeOfList {α : Type*} [DecidableEq α] : ℕ → List α → Finset (Finset α)
  | 0, w => {w.toFinset}
  | k + 1, w => insert w.toFinset
      (treeOfList k (w.take (2 ^ k)) ∪ treeOfList k (w.drop (2 ^ k)))

lemma zz1i {α : Type*} [DecidableEq α] {k : ℕ} {w₁ w₂ : List α}
    (hlen : w₁.length = 2 ^ k) :
    treeOfList (k + 1) (w₁ ++ w₂) =
      insert (w₁.toFinset ∪ w₂.toFinset) (treeOfList k w₁ ∪ treeOfList k w₂) := by
  simp [treeOfList, List.take_left' hlen, List.drop_left' hlen, List.toFinset_append]

lemma zz08 {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) {A : Finset α} {w : List α},
      w ∈ orderings A → A.card = 2 ^ k → IsTree k A (treeOfList k w)
  | 0, A, w, hw, hA => by
    rcases zz02.1 hw with ⟨_, hfin⟩
    exact ⟨hA, by simp [treeOfList, hfin]⟩
  | k + 1, A, w, hw, hA => by
    rcases zz02.1 hw with ⟨hnd, hfin⟩
    have hlen : w.length = 2 ^ k + 2 ^ k := by
      rw [zz04 hw, hA]; ring
    have hnd_app : (w.take (2 ^ k) ++ w.drop (2 ^ k)).Nodup := by rwa [List.take_append_drop]
    obtain ⟨hnd1, hnd2, hdisj_list⟩ := List.nodup_append.1 hnd_app
    have hdisj : Disjoint (w.take (2 ^ k)).toFinset (w.drop (2 ^ k)).toFinset :=
      Finset.disjoint_left.2 fun x hx1 hx2 =>
        hdisj_list x (List.mem_toFinset.1 hx1) x (List.mem_toFinset.1 hx2) rfl
    have hunion : (w.take (2 ^ k)).toFinset ∪ (w.drop (2 ^ k)).toFinset = A := by
      rw [← List.toFinset_append, List.take_append_drop, hfin]
    have hcard1 : (w.take (2 ^ k)).toFinset.card = 2 ^ k := by
      rw [List.toFinset_card_of_nodup hnd1, List.length_take, hlen]; omega
    have hcard2 : (w.drop (2 ^ k)).toFinset.card = 2 ^ k := by
      rw [List.toFinset_card_of_nodup hnd2, List.length_drop, hlen]; omega
    refine ⟨(w.take (2 ^ k)).toFinset, (w.drop (2 ^ k)).toFinset,
      treeOfList k (w.take (2 ^ k)), treeOfList k (w.drop (2 ^ k)),
      hdisj, hunion,
      zz08 k (zz02.2 ⟨hnd1, rfl⟩) hcard1,
      zz08 k (zz02.2 ⟨hnd2, rfl⟩) hcard2, ?_⟩
    simp [treeOfList, hfin]

lemma zz2j {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {k : ℕ} {A A₁ A₂ : Finset α} {N₁ N₂ : Finset (Finset α)}
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A)
    (h₁ : IsTree k A₁ N₁) (h₂ : IsTree k A₂ N₂) (f : List α → β) :
    ∑ w ∈ orderings A, (if treeOfList (k + 1) w = insert A (N₁ ∪ N₂) then f w else 0) =
      (∑ w₁ ∈ orderings A₁, ∑ w₂ ∈ orderings A₂,
        if treeOfList k w₁ = N₁ ∧ treeOfList k w₂ = N₂ then f (w₁ ++ w₂) else 0) +
      (∑ w₁ ∈ orderings A₂, ∑ w₂ ∈ orderings A₁,
        if treeOfList k w₁ = N₂ ∧ treeOfList k w₂ = N₁ then f (w₁ ++ w₂) else 0) := by
  have hAcard : A.card = 2 ^ k + 2 ^ k := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, h₁.card, h₂.card]
  rw [zz1s hAcard]
  have hA₁mem : A₁ ∈ A.powersetCard (2 ^ k) :=
    Finset.mem_powersetCard.2 ⟨hunion ▸ Finset.subset_union_left, h₁.card⟩
  have hA₂mem : A₂ ∈ A.powersetCard (2 ^ k) :=
    Finset.mem_powersetCard.2 ⟨hunion ▸ Finset.subset_union_right, h₂.card⟩
  have hA₁neA₂ : A₁ ≠ A₂ := by
    intro heq
    obtain ⟨x, hx⟩ := h₁.zz0a A₁ h₁.mem_self
    exact Finset.disjoint_left.1 hdisj hx (heq ▸ hx)
  have hzero_other : ∀ X ∈ A.powersetCard (2 ^ k), X ≠ A₁ → X ≠ A₂ →
      (∑ w₁ ∈ orderings X, ∑ w₂ ∈ orderings (A \ X),
        if treeOfList (k + 1) (w₁ ++ w₂) = insert A (N₁ ∪ N₂) then f (w₁ ++ w₂) else 0) = 0 := by
    intro X hX hX1 hX2
    obtain ⟨hXsub, hXcard⟩ := Finset.mem_powersetCard.1 hX
    have hXc2 : (A \ X).card = 2 ^ k := by
      rw [Finset.card_sdiff_of_subset hXsub, hAcard, hXcard]; omega
    apply Finset.sum_eq_zero; intro w₁ hw₁
    apply Finset.sum_eq_zero; intro w₂ hw₂
    have hlen1 : w₁.length = 2 ^ k := (zz04 hw₁).trans hXcard
    have hfin1 : w₁.toFinset = X := (zz02.1 hw₁).2
    have hfin2 : w₂.toFinset = A \ X := (zz02.1 hw₂).2
    rw [zz1i hlen1, hfin1, hfin2, Finset.union_sdiff_of_subset hXsub, if_neg]
    intro heq
    have huniq := IsTree.zz1g
      Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hXsub)
      (zz08 k hw₁ hXcard) (zz08 k hw₂ hXc2)
      hdisj hunion h₁ h₂ heq
    rcases huniq with ⟨h1, -, -, -⟩ | ⟨h1, -, -, -⟩
    · exact hX1 h1
    · exact hX2 h1
  rw [Finset.sum_eq_add A₁ A₂ hA₁neA₂ (fun X hX ⟨hX1, hX2⟩ => hzero_other X hX hX1 hX2)
    (fun h => (h hA₁mem).elim) (fun h => (h hA₂mem).elim)]
  have hsdiff1 : A \ A₁ = A₂ := by rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
  have hsdiff2 : A \ A₂ = A₁ := by rw [← hunion, Finset.union_sdiff_cancel_right hdisj]
  rw [hsdiff1, hsdiff2]
  congr 1
  · apply Finset.sum_congr rfl; intro w₁ hw₁
    apply Finset.sum_congr rfl; intro w₂ hw₂
    have hlen1 : w₁.length = 2 ^ k := (zz04 hw₁).trans h₁.card
    have hfin1 : w₁.toFinset = A₁ := (zz02.1 hw₁).2
    have hfin2 : w₂.toFinset = A₂ := (zz02.1 hw₂).2
    rw [zz1i hlen1, hfin1, hfin2, hunion]
    have hiff : insert A (treeOfList k w₁ ∪ treeOfList k w₂) = insert A (N₁ ∪ N₂) ↔
        treeOfList k w₁ = N₁ ∧ treeOfList k w₂ = N₂ := by
      constructor
      · intro heq
        have huniq := IsTree.zz1g hdisj hunion
          (zz08 k hw₁ h₁.card) (zz08 k hw₂ h₂.card)
          hdisj hunion h₁ h₂ heq
        rcases huniq with ⟨-, -, hN1, hN2⟩ | ⟨h12, -, -, -⟩
        · exact ⟨hN1, hN2⟩
        · exact (hA₁neA₂ h12).elim
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    simp only [hiff]
  · apply Finset.sum_congr rfl; intro w₁ hw₁
    apply Finset.sum_congr rfl; intro w₂ hw₂
    have hlen1 : w₁.length = 2 ^ k := (zz04 hw₁).trans h₂.card
    have hfin1 : w₁.toFinset = A₂ := (zz02.1 hw₁).2
    have hfin2 : w₂.toFinset = A₁ := (zz02.1 hw₂).2
    rw [zz1i hlen1, hfin1, hfin2, Finset.union_comm, hunion]
    have hiff : insert A (treeOfList k w₁ ∪ treeOfList k w₂) = insert A (N₁ ∪ N₂) ↔
        treeOfList k w₁ = N₂ ∧ treeOfList k w₂ = N₁ := by
      constructor
      · intro heq
        have huniq := IsTree.zz1g hdisj.symm (by rw [Finset.union_comm, hunion])
          (zz08 k hw₁ h₂.card) (zz08 k hw₂ h₁.card)
          hdisj hunion h₁ h₂ heq
        rcases huniq with ⟨h21, -, -, -⟩ | ⟨-, -, hN1, hN2⟩
        · exact (hA₁neA₂ h21.symm).elim
        · exact ⟨hN1, hN2⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2, Finset.union_comm]
    simp only [hiff]

noncomputable def treeSum {s : ℕ} {ι : Type*} [DecidableEq ι] (hs : 1 ≤ s)
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) (k : ℕ) (A : Finset ι)
    (N : Finset (Finset ι)) : Matrix (BinarySpace s) (BinarySpace s) ℚ :=
  ∑ w ∈ orderings A, if treeOfList k w = N then BWord hs d hd w else 0

theorem lemma_4_3 {s : ℕ} {ι : Type*} [DecidableEq ι] (hs : 1 ≤ s)
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) :
    ∀ (k : ℕ) {A : Finset ι} {N : Finset (Finset ι)}, IsTree k A N →
      (IsGoodTree (bClass hs d hd) N → ∃ B_N : Matrix (BinarySpace s) (BinarySpace s) ℚ,
        IsSignedTrans B_N (bSum (bClass hs d hd) A) ∧
        (∀ w ∈ orderings A, treeOfList k w = N → BWord hs d hd w = B_N) ∧
        treeSum hs d hd k A N = ((2 : ℚ) ^ (2 ^ k - 1)) • B_N) ∧
      (¬ IsGoodTree (bClass hs d hd) N → treeSum hs d hd k A N = 0)
  | 0, A, N, h => by
    obtain ⟨hAcard, rfl⟩ := h
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hAcard
    refine ⟨fun _ => ?_, fun hng => (hng (isGoodTree_zero _ (Finset.card_singleton x))).elim⟩
    refine ⟨BMat hs d hd x, ?_, ?_, ?_⟩
    · rw [zz24]; exact BMat_isSignedTrans hs d hd x
    · intro w hw _
      rw [zz1t, Finset.mem_singleton] at hw
      rw [hw, BWord_singleton]
    · unfold treeSum
      rw [zz1t, Finset.sum_singleton]
      have htr : treeOfList 0 [x] = {{x}} := by simp [treeOfList]
      simp [htr, BWord_singleton]
  | k + 1, A, N, h => by
    obtain ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h₁, h₂, rfl⟩ := h
    have ih₁ := lemma_4_3 hs d hd k h₁
    have ih₂ := lemma_4_3 hs d hd k h₂
    have hsplit : treeSum hs d hd (k + 1) A (insert A (N₁ ∪ N₂)) =
        treeSum hs d hd k A₁ N₁ * treeSum hs d hd k A₂ N₂ +
        treeSum hs d hd k A₂ N₂ * treeSum hs d hd k A₁ N₁ := by
      unfold treeSum
      rw [zz2j hdisj hunion h₁ h₂ (BWord hs d hd)]
      have hterm : ∀ {X₁ X₂ : Finset ι} {M₁ M₂ : Finset (Finset ι)},
          (∑ w₁ ∈ orderings X₁, ∑ w₂ ∈ orderings X₂,
            if treeOfList k w₁ = M₁ ∧ treeOfList k w₂ = M₂ then
              BWord hs d hd (w₁ ++ w₂)
            else 0) =
            (∑ w₁ ∈ orderings X₁, if treeOfList k w₁ = M₁ then BWord hs d hd w₁ else 0) *
            (∑ w₂ ∈ orderings X₂, if treeOfList k w₂ = M₂ then BWord hs d hd w₂ else 0) := by
        intro X₁ X₂ M₁ M₂
        have hstep : ∀ (w₁ w₂ : List ι),
            (if treeOfList k w₁ = M₁ ∧ treeOfList k w₂ = M₂ then
              BWord hs d hd (w₁ ++ w₂)
            else 0) =
            (if treeOfList k w₁ = M₁ then BWord hs d hd w₁ else 0) *
            (if treeOfList k w₂ = M₂ then BWord hs d hd w₂ else 0) := by
          intro w₁ w₂
          rw [BWord_append]
          split_ifs <;> simp_all
        simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hterm, hterm]
    have hgood_iff := isGoodTree_succ_iff (bClass hs d hd) hdisj hunion h₁ h₂
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    constructor
    · intro hg
      obtain ⟨hg₁, hg₂, hsymp⟩ := hgood_iff.1 hg
      obtain ⟨B₁, hB₁st, hB₁ord, hB₁sum⟩ := ih₁.1 hg₁
      obtain ⟨B₂, hB₂st, hB₂ord, hB₂sum⟩ := ih₂.1 hg₂
      have hcomm : B₂ * B₁ = B₁ * B₂ := by
        rw [hB₂st.comm hB₁st, symp_symm, hsymp, sign2_zero, one_smul]
      refine ⟨B₁ * B₂, ?_, ?_, ?_⟩
      · rw [← hunion, bSum_union _ hdisj]
        exact hB₁st.mul hB₂st
      · intro w hw htr
        rcases zz02.1 hw with ⟨hnd, hfin⟩
        have hAcard : A.card = 2 ^ k + 2 ^ k := by
          rw [← hunion, Finset.card_union_of_disjoint hdisj, h₁.card, h₂.card]
        have hlen : w.length = 2 ^ k + 2 ^ k := (zz04 hw).trans hAcard
        have hnd_app : (w.take (2 ^ k) ++ w.drop (2 ^ k)).Nodup := by rwa [List.take_append_drop]
        obtain ⟨hnd1, hnd2, hdisj_l⟩ := List.nodup_append.1 hnd_app
        have hdisj_w : Disjoint (w.take (2 ^ k)).toFinset (w.drop (2 ^ k)).toFinset :=
          Finset.disjoint_left.2 fun x hx1 hx2 =>
            hdisj_l x (List.mem_toFinset.1 hx1) x (List.mem_toFinset.1 hx2) rfl
        have hunion_w : (w.take (2 ^ k)).toFinset ∪ (w.drop (2 ^ k)).toFinset = A := by
          rw [← List.toFinset_append, List.take_append_drop, hfin]
        have hcard1 : (w.take (2 ^ k)).toFinset.card = 2 ^ k := by
          rw [List.toFinset_card_of_nodup hnd1, List.length_take, hlen]; omega
        have hcard2 : (w.drop (2 ^ k)).toFinset.card = 2 ^ k := by
          rw [List.toFinset_card_of_nodup hnd2, List.length_drop, hlen]; omega
        have hw1 : w.take (2 ^ k) ∈ orderings (w.take (2 ^ k)).toFinset :=
          zz02.2 ⟨hnd1, rfl⟩
        have hw2 : w.drop (2 ^ k) ∈ orderings (w.drop (2 ^ k)).toFinset :=
          zz02.2 ⟨hnd2, rfl⟩
        have htr' : insert A (treeOfList k (w.take (2 ^ k)) ∪ treeOfList k (w.drop (2 ^ k))) =
            insert A (N₁ ∪ N₂) := by simpa [treeOfList, hfin] using htr
        have huniq := IsTree.zz1g hdisj_w hunion_w
          (zz08 k hw1 hcard1) (zz08 k hw2 hcard2)
          hdisj hunion h₁ h₂ htr'
        have hbw : BWord hs d hd w =
            BWord hs d hd (w.take (2 ^ k)) * BWord hs d hd (w.drop (2 ^ k)) := by
          rw [← BWord_append, List.take_append_drop]
        rw [hbw]
        rcases huniq with ⟨hX1, hX2, hM1, hM2⟩ | ⟨hX1, hX2, hM1, hM2⟩
        · rw [hB₁ord _ (hX1 ▸ hw1) hM1, hB₂ord _ (hX2 ▸ hw2) hM2]
        · rw [hB₂ord _ (hX1 ▸ hw1) hM1, hB₁ord _ (hX2 ▸ hw2) hM2, hcomm]
      · rw [hsplit, hB₁sum, hB₂sum, smul_mul_smul_comm, smul_mul_smul_comm, hcomm,
          ← add_smul, hexp, pow_succ, pow_add]
        congr 1; ring
    · intro hng
      rw [hsplit]
      by_cases hg₁ : IsGoodTree (bClass hs d hd) N₁
      · by_cases hg₂ : IsGoodTree (bClass hs d hd) N₂
        · have hsymp1 : symp (bSum (bClass hs d hd) A₁) (bSum (bClass hs d hd) A₂) = 1 := by
            have hne : symp (bSum (bClass hs d hd) A₁) (bSum (bClass hs d hd) A₂) ≠ 0 :=
              fun h0 => hng (hgood_iff.2 ⟨hg₁, hg₂, h0⟩)
            exact (zz0g _).resolve_left hne
          obtain ⟨B₁, hB₁st, -, hB₁sum⟩ := ih₁.1 hg₁
          obtain ⟨B₂, hB₂st, -, hB₂sum⟩ := ih₂.1 hg₂
          have hanti : B₂ * B₁ = -(B₁ * B₂) := by
            rw [hB₂st.comm hB₁st, symp_symm, hsymp1, sign2_one, neg_one_smul]
          rw [hB₁sum, hB₂sum, smul_mul_smul_comm, smul_mul_smul_comm, hanti, smul_neg, add_neg_cancel]
        · rw [ih₂.2 hg₂, mul_zero, zero_mul, add_zero]
      · rw [ih₁.2 hg₁, zero_mul, mul_zero, add_zero]

lemma zz1j {s : ℕ} {ι : Type*} [DecidableEq ι] (hs : 1 ≤ s)
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    (k : ℕ) {A : Finset ι} (hA : A.card = 2 ^ k) :
    ∃ B_of : Finset (Finset ι) → Matrix (BinarySpace s) (BinarySpace s) ℚ,
      (∀ N ∈ goodTreesOn (bClass hs d hd) k A,
        IsSignedTrans (B_of N) (bSum (bClass hs d hd) A)) ∧
      (∑ w ∈ orderings A, BWord hs d hd w) =
        ((2 : ℚ) ^ (2 ^ k - 1)) • ∑ N ∈ goodTreesOn (bClass hs d hd) k A, B_of N := by
  classical
  have hex : ∀ N ∈ goodTreesOn (bClass hs d hd) k A,
      ∃ M : Matrix (BinarySpace s) (BinarySpace s) ℚ,
        IsSignedTrans M (bSum (bClass hs d hd) A) ∧
        treeSum hs d hd k A N = ((2 : ℚ) ^ (2 ^ k - 1)) • M := by
    intro N hN
    have htr : IsTree k A N := mem_treesOn.1 (Finset.mem_filter.1 hN).1
    have hgd : IsGoodTree (bClass hs d hd) N := (Finset.mem_filter.1 hN).2
    obtain ⟨M, hMst, -, hMsum⟩ := (lemma_4_3 hs d hd k htr).1 hgd
    exact ⟨M, hMst, hMsum⟩
  let B_of : Finset (Finset ι) → Matrix (BinarySpace s) (BinarySpace s) ℚ :=
    fun N => if hN : N ∈ goodTreesOn (bClass hs d hd) k A then (hex N hN).choose else 0
  have hB_of : ∀ N ∈ goodTreesOn (bClass hs d hd) k A,
      IsSignedTrans (B_of N) (bSum (bClass hs d hd) A) ∧
      treeSum hs d hd k A N = ((2 : ℚ) ^ (2 ^ k - 1)) • B_of N := by
    intro N hN
    simp only [B_of, dif_pos hN]
    exact (hex N hN).choose_spec
  refine ⟨B_of, fun N hN => (hB_of N hN).1, ?_⟩
  have hpart : ∑ w ∈ orderings A, BWord hs d hd w =
      ∑ N ∈ treesOn k A, treeSum hs d hd k A N := by
    unfold treeSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.sum_ite_eq, if_pos (mem_treesOn.2 (zz08 k hw hA))]
  rw [hpart]
  have hfilt : ∑ N ∈ treesOn k A, treeSum hs d hd k A N =
      ∑ N ∈ goodTreesOn (bClass hs d hd) k A, treeSum hs d hd k A N := by
    unfold goodTreesOn
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro N hN
    split_ifs with hgd
    · rfl
    · exact (lemma_4_3 hs d hd k (mem_treesOn.1 hN)).2 hgd
  rw [hfilt, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun N hN => (hB_of N hN).2)

def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

lemma zz16 : popcount 0 = 0 := by rw [popcount]

lemma zz12 (n : ℕ) (hn : 0 < n) : popcount n = n % 2 + popcount (n / 2) := by
  cases n with
  | zero => omega
  | succ m => rw [popcount]

lemma popcount_one : popcount 1 = 1 := by
  rw [zz12 1 (by omega)]
  norm_num [zz16]

lemma zz18 (n : ℕ) : popcount (2 * n) = popcount n := by
  cases n with
  | zero => simp [zz16]
  | succ m =>
    rw [zz12 (2 * (m + 1)) (by omega)]
    have h1 : 2 * (m + 1) % 2 = 0 := by omega
    have h2 : 2 * (m + 1) / 2 = m + 1 := by omega
    rw [h1, h2, zero_add]

lemma zz1b (n : ℕ) : popcount (2 * n + 1) = 1 + popcount n := by
  rw [zz12 (2 * n + 1) (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2]

lemma popcount_pow_two (a : ℕ) : popcount (2 ^ a) = 1 := by
  induction a with
  | zero => simpa using popcount_one
  | succ a ih =>
    rw [show 2 ^ (a + 1) = 2 * 2 ^ a by ring, zz18, ih]

lemma popcount_pow_two_mul (v u : ℕ) : popcount (2 ^ v * u) = popcount u := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [show 2 ^ (v + 1) * u = 2 * (2 ^ v * u) by ring, zz18, ih]

lemma zz15 : ∀ {a m : ℕ}, m < 2 ^ a → popcount (2 ^ a + m) = 1 + popcount m
  | 0, m, hm => by
    have : m = 0 := by omega
    subst this
    simp [zz16, popcount_one]
  | a + 1, m, hm => by
    rcases Nat.even_or_odd m with ⟨q, hqeq⟩ | ⟨q, hqeq⟩
    · have hq' : m = 2 * q := by omega
      have hqlt : q < 2 ^ a := by
        have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
        omega
      rw [hq', show 2 ^ (a + 1) + 2 * q = 2 * (2 ^ a + q) by ring,
        zz18, zz18, zz15 hqlt]
    · have hqlt : q < 2 ^ a := by
        have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
        omega
      rw [hqeq, show 2 ^ (a + 1) + (2 * q + 1) = 2 * (2 ^ a + q) + 1 by ring,
        zz1b, zz1b, zz15 hqlt]

lemma zz2f (n : ℕ) : popcount n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [zz16]
    | succ m =>
      rw [zz12 (m + 1) (by omega)]
      have hlt : (m + 1) / 2 < m + 1 := by omega
      have := ih _ hlt
      omega

lemma zz17 : ∀ {m n : ℕ}, n < 2 ^ m → popcount n ≤ m
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this; simp [zz16]
  | m + 1, n, hn => by
    cases n with
    | zero => simp [zz16]
    | succ k =>
      rw [zz12 (k + 1) (by omega)]
      have hdiv : (k + 1) / 2 < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have h1 : (k + 1) % 2 ≤ 1 := by omega
      have h2 := zz17 hdiv
      omega

lemma zz2k (k : ℕ) (hk : 1 ≤ k) :
    ∃ v u : ℕ, Odd u ∧ k = 2 ^ v * u := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.even_or_odd k with ⟨q, hq⟩ | hodd
    · have hq1 : 1 ≤ q := by omega
      have hqlt : q < k := by omega
      obtain ⟨v, u, hu, hqu⟩ := ih q hqlt hq1
      refine ⟨v + 1, u, hu, ?_⟩
      rw [show 2 ^ (v + 1) * u = 2 * (2 ^ v * u) by ring, ← hqu]
      omega
    · exact ⟨0, k, hodd, by simp⟩

lemma popcount_add_val2_le {s k v u : ℕ} (hks : k < 2 ^ (s - 1))
    (hu : Odd u) (hk : k = 2 ^ v * u) : popcount k + v ≤ s - 1 := by
  have hu1 : 1 ≤ u := by obtain ⟨r, rfl⟩ := hu; omega
  have hvlt : v < s - 1 := by
    have hpow : 2 ^ v < 2 ^ (s - 1) := by
      calc
        2 ^ v = 2 ^ v * 1 := (mul_one _).symm
        _ ≤ 2 ^ v * u := Nat.mul_le_mul_left _ hu1
        _ = k := hk.symm
        _ < 2 ^ (s - 1) := hks
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hpow
  have hult : u < 2 ^ (s - 1 - v) := by
    have hmul : 2 ^ v * u < 2 ^ v * 2 ^ (s - 1 - v) := by
      rw [← pow_add, show v + (s - 1 - v) = s - 1 by omega, ← hk]
      exact hks
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpop : popcount k = popcount u := by rw [hk, popcount_pow_two_mul]
  have hle := zz17 hult
  omega

lemma zz1o {ι : Type*} {s : ℕ} (I : Finset ι)
    (f : ι → Matrix (BinarySpace s) (BinarySpace s) ℚ) :
    Matrix.trace (∑ i ∈ I, f i) = ∑ i ∈ I, Matrix.trace (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Matrix.trace_zero]
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.trace_add, ih]

def IsSignedTransSum {s : ℕ} (M : Matrix (BinarySpace s) (BinarySpace s) ℚ) (κ : BinarySpace s × BinarySpace s) : Prop :=
  ∃ z : ℤ, M = (z : ℚ) • WMat κ.1 κ.2

lemma IsSignedTransSum.zero {s : ℕ} (κ : BinarySpace s × BinarySpace s) : IsSignedTransSum 0 κ :=
  ⟨0, by simp⟩

lemma IsSignedTransSum.zz2g {s : ℕ} {X : Matrix (BinarySpace s) (BinarySpace s) ℚ}
    {κ : BinarySpace s × BinarySpace s} (hX : IsSignedTrans X κ) : IsSignedTransSum X κ := by
  rcases hX with ⟨ε, rfl | rfl, rfl⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

lemma IsSignedTransSum.add {s : ℕ} {M₁ M₂ : Matrix (BinarySpace s) (BinarySpace s) ℚ} {κ : BinarySpace s × BinarySpace s}
    (h₁ : IsSignedTransSum M₁ κ) (h₂ : IsSignedTransSum M₂ κ) :
    IsSignedTransSum (M₁ + M₂) κ := by
  obtain ⟨z₁, rfl⟩ := h₁
  obtain ⟨z₂, rfl⟩ := h₂
  exact ⟨z₁ + z₂, by push_cast; rw [add_smul]⟩

lemma IsSignedTransSum.sum {ι : Type*} {s : ℕ} {κ : BinarySpace s × BinarySpace s} (I : Finset ι)
    (f : ι → Matrix (BinarySpace s) (BinarySpace s) ℚ) (hf : ∀ i ∈ I, IsSignedTransSum (f i) κ) :
    IsSignedTransSum (∑ i ∈ I, f i) κ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using IsSignedTransSum.zero κ
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma IsSignedTransSum.mul {s : ℕ} {M₁ M₂ : Matrix (BinarySpace s) (BinarySpace s) ℚ} {κ₁ κ₂ : BinarySpace s × BinarySpace s}
    (h₁ : IsSignedTransSum M₁ κ₁) (h₂ : IsSignedTransSum M₂ κ₂) :
    IsSignedTransSum (M₁ * M₂) (κ₁ + κ₂) := by
  obtain ⟨z₁, rfl⟩ := h₁
  obtain ⟨z₂, rfl⟩ := h₂
  rw [smul_mul_smul_comm, WMat_mul, smul_smul]
  rcases zz0l (dot2 κ₂.2 κ₁.1) with h | h
  · exact ⟨z₁ * z₂, by simp [h]⟩
  · exact ⟨-(z₁ * z₂), by simp [h]⟩

lemma IsSignedTransSum.trace_int {s : ℕ} {M : Matrix (BinarySpace s) (BinarySpace s) ℚ} {κ : BinarySpace s × BinarySpace s}
    (hM : IsSignedTransSum M κ) :
    ∃ z : ℤ, Matrix.trace M = (z : ℚ) * (2 : ℚ) ^ s := by
  obtain ⟨z₁, rfl⟩ := hM
  rw [Matrix.trace_smul, smul_eq_mul, trace_WMat]
  split_ifs
  · exact ⟨z₁, rfl⟩
  · exact ⟨0, by simp⟩

theorem cor_4_4_matrix {s : ℕ} {ι : Type*} [DecidableEq ι] (hs : 1 ≤ s)
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) :
    ∀ (k : ℕ) (S : Finset ι), 1 ≤ k → S.card = k →
      ∃ M : Matrix (BinarySpace s) (BinarySpace s) ℚ,
        IsSignedTransSum M (bSum (bClass hs d hd) S) ∧
        (∑ w ∈ orderings S, BWord hs d hd w) = ((2 : ℚ) ^ (k - popcount k)) • M := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hk1 hScard
    let a : ℕ := Nat.log 2 k
    have hpow_le : 2 ^ a ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : k < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    by_cases hpow_eq : k = 2 ^ a
    · obtain ⟨B_of, hB_of, hord⟩ := zz1j hs d hd a (hScard.trans hpow_eq)
      refine ⟨∑ N ∈ goodTreesOn (bClass hs d hd) a S, B_of N,
        IsSignedTransSum.sum _ _ (fun N hN => IsSignedTransSum.zz2g (hB_of N hN)), ?_⟩
      rw [hord, hpow_eq, popcount_pow_two]
    · set r : ℕ := k - 2 ^ a
      have hr1 : 1 ≤ r := by omega
      have hrlt : r < 2 ^ a := by
        have : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
        omega
      have hrltk : r < k := by omega
      have hk_eq : k = 2 ^ a + r := by omega
      have hpop : popcount k = 1 + popcount r := by
        rw [hk_eq, zz15 hrlt]
      have hterm : ∀ S₁ ∈ S.powersetCard (2 ^ a),
          ∃ M : Matrix (BinarySpace s) (BinarySpace s) ℚ,
            IsSignedTransSum M (bSum (bClass hs d hd) S) ∧
            (∑ w₁ ∈ orderings S₁, BWord hs d hd w₁) *
              (∑ w₂ ∈ orderings (S \ S₁), BWord hs d hd w₂) =
              ((2 : ℚ) ^ (k - popcount k)) • M := by
        intro S₁ hS₁
        obtain ⟨hS₁sub, hS₁card⟩ := Finset.mem_powersetCard.1 hS₁
        have hS₂card : (S \ S₁).card = r := by
          rw [Finset.card_sdiff_of_subset hS₁sub, hScard, hS₁card]
        obtain ⟨B_of, hB_of, hord₁⟩ := zz1j hs d hd a hS₁card
        obtain ⟨M₂, hM₂, hord₂⟩ := ih r hrltk (S \ S₁) hr1 hS₂card
        let M₁ := ∑ N ∈ goodTreesOn (bClass hs d hd) a S₁, B_of N
        have hM₁ : IsSignedTransSum M₁ (bSum (bClass hs d hd) S₁) :=
          IsSignedTransSum.sum _ _ (fun N hN => IsSignedTransSum.zz2g (hB_of N hN))
        refine ⟨M₁ * M₂, ?_, ?_⟩
        · have hbs : bSum (bClass hs d hd) S =
              bSum (bClass hs d hd) S₁ + bSum (bClass hs d hd) (S \ S₁) := by
            rw [← bSum_union _ Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS₁sub]
          rw [hbs]
          exact hM₁.mul hM₂
        · rw [hord₁, hord₂, smul_mul_smul_comm, ← pow_add]
          have hpopr : popcount r ≤ r := zz2f r
          have hpow1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
          have hexp : (2 ^ a - 1) + (r - popcount r) = k - popcount k := by omega
          rw [hexp]
      let M_of : Finset ι → Matrix (BinarySpace s) (BinarySpace s) ℚ :=
        fun S₁ => if hS₁ : S₁ ∈ S.powersetCard (2 ^ a) then (hterm S₁ hS₁).choose else 0
      have hM_of : ∀ S₁ ∈ S.powersetCard (2 ^ a),
          IsSignedTransSum (M_of S₁) (bSum (bClass hs d hd) S) ∧
          (∑ w₁ ∈ orderings S₁, BWord hs d hd w₁) *
            (∑ w₂ ∈ orderings (S \ S₁), BWord hs d hd w₂) =
            ((2 : ℚ) ^ (k - popcount k)) • M_of S₁ := by
        intro S₁ hS₁
        simp only [M_of, dif_pos hS₁]
        exact (hterm S₁ hS₁).choose_spec
      refine ⟨∑ S₁ ∈ S.powersetCard (2 ^ a), M_of S₁,
        IsSignedTransSum.sum _ _ (fun S₁ hS₁ => (hM_of S₁ hS₁).1), ?_⟩
      rw [zz1s (hScard.trans hk_eq), Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro S₁ hS₁
      simp_rw [BWord_append, ← Finset.mul_sum, ← Finset.sum_mul]
      exact (hM_of S₁ hS₁).2

theorem cor_4_4_trace {s : ℕ} {ι : Type*} [DecidableEq ι] (hs : 1 ≤ s)
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    {S : Finset ι} (hS : S.Nonempty) :
    ∃ c : ℤ, (∑ w ∈ orderings S, Matrix.trace (BWord hs d hd w)) =
      (2 : ℚ) ^ (S.card - popcount S.card + s) * (c : ℚ) := by
  obtain ⟨M, hM, hord⟩ := cor_4_4_matrix hs d hd S.card S (Finset.card_pos.2 hS) rfl
  obtain ⟨c, htr⟩ := hM.trace_int
  refine ⟨c, ?_⟩
  rw [← zz1o, hord, Matrix.trace_smul, smul_eq_mul, htr, pow_add]
  ring

theorem prop_2_7 {s : ℕ} {ι : Type*} [DecidableEq ι] (hs : 1 ≤ s)
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    {S : Finset ι} (hk1 : 1 ≤ S.card) (hks : S.card < 2 ^ (s - 1)) :
    Val2Ge S.card (Lcoeff hs d hd S) := by
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  set k := S.card
  obtain ⟨c, htr⟩ := cor_4_4_trace hs d hd hSne
  obtain ⟨v, u, hu, hku⟩ := zz2k k hk1
  have hle := popcount_add_val2_le hks hu hku
  have hpopk : popcount k ≤ k := zz2f k
  set e : ℕ := (k - popcount k + s) - (k + (v + 1))
  have hexp : k - popcount k + s = k + (v + 1) + e := by omega
  have hu_ne : (u : ℚ) ≠ 0 := by exact_mod_cast hu.pos.ne'
  have h2_ne : (2 : ℚ) ^ (v + 1) ≠ 0 := by positivity
  refine ⟨(-1 : ℤ) ^ (k - 1) * c * (2 : ℤ) ^ e, u, hu, ?_⟩
  unfold Lcoeff
  rw [htr]
  change ((-1 : ℚ) ^ (k - 1) / (2 * (k : ℚ))) * ((2 : ℚ) ^ (k - popcount k + s) * (c : ℚ)) = _
  rw [hexp]
  have hpow : (2 : ℚ) ^ (k + (v + 1) + e) = (2 : ℚ) ^ k * (2 : ℚ) ^ (v + 1) * (2 : ℚ) ^ e := by
    rw [pow_add, pow_add]
  rw [hpow, hku]
  push_cast
  have hden : 2 * ((2 : ℚ) ^ v * (u : ℚ)) = (2 : ℚ) ^ (v + 1) * (u : ℚ) := by
    rw [pow_succ]; ring
  rw [hden]
  field_simp [h2_ne, hu_ne]

theorem prop_4_5 {s : ℕ} {ι : Type*} [DecidableEq ι] (hs : 2 ≤ s)
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    {S : Finset ι} (hScard : S.card = 2 ^ (s - 1))
    (hbzero : bSum (bClass (by omega) d hd) S = (0, 0))
    (hodd : Odd (goodTreesOn (bClass (by omega) d hd) (s - 1) S).card) :
    Val2Eq (2 ^ (s - 1) - 1) (Lcoeff (by omega) d hd S) := by
  classical
  have hs1 : 1 ≤ s := by omega
  obtain ⟨B_of, hB_of, hord⟩ := zz1j hs1 d hd (s - 1) hScard
  have htr_each : ∀ N ∈ goodTreesOn (bClass hs1 d hd) (s - 1) S,
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Matrix.trace (B_of N) = (ε : ℚ) * (2 : ℚ) ^ s := by
    intro N hN
    obtain ⟨εq, hεq, htr⟩ := zz2h (hbzero ▸ hB_of N hN)
    simp only [↓reduceIte] at htr
    rcases hεq with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simpa using htr⟩
    · exact ⟨-1, Or.inr rfl, by simpa using htr⟩
  let eps : Finset (Finset ι) → ℤ :=
    fun N => if hN : N ∈ goodTreesOn (bClass hs1 d hd) (s - 1) S then (htr_each N hN).choose else 1
  have heps : ∀ N ∈ goodTreesOn (bClass hs1 d hd) (s - 1) S,
      (eps N = 1 ∨ eps N = -1) ∧ Matrix.trace (B_of N) = (eps N : ℚ) * (2 : ℚ) ^ s := by
    intro N hN
    simp only [eps, dif_pos hN]
    exact (htr_each N hN).choose_spec
  let tot : ℤ := ∑ N ∈ goodTreesOn (bClass hs1 d hd) (s - 1) S, eps N
  have htr_tot : (∑ w ∈ orderings S, Matrix.trace (BWord hs1 d hd w)) =
      (2 : ℚ) ^ (2 ^ (s - 1) - 1) * (2 : ℚ) ^ s * (tot : ℚ) := by
    rw [← zz1o, hord, Matrix.trace_smul, smul_eq_mul, zz1o]
    have hsum : ∑ N ∈ goodTreesOn (bClass hs1 d hd) (s - 1) S, Matrix.trace (B_of N) =
        (2 : ℚ) ^ s * (tot : ℚ) := by
      calc
        ∑ N ∈ goodTreesOn (bClass hs1 d hd) (s - 1) S, Matrix.trace (B_of N)
          = ∑ N ∈ goodTreesOn (bClass hs1 d hd) (s - 1) S, (eps N : ℚ) * (2 : ℚ) ^ s :=
              Finset.sum_congr rfl (fun N hN => (heps N hN).2)
        _ = (∑ N ∈ goodTreesOn (bClass hs1 d hd) (s - 1) S, (eps N : ℚ)) * (2 : ℚ) ^ s :=
              (Finset.sum_mul _ _ _).symm
        _ = (2 : ℚ) ^ s * (tot : ℚ) := by
              rw [mul_comm]; congr 1; simp [tot]
    rw [hsum]; ring
  have htot_odd : Odd tot := by
    have hmod : ∀ N ∈ goodTreesOn (bClass hs1 d hd) (s - 1) S, eps N % 2 = 1 := by
      intro N hN
      rcases (heps N hN).1 with h1 | h1 <;> rw [h1] <;> norm_num
    have hsum_mod : tot % 2 = ((goodTreesOn (bClass hs1 d hd) (s - 1) S).card : ℤ) % 2 := by
      have hcon : ∀ G : Finset (Finset (Finset ι)),
          (∀ N ∈ G, eps N % 2 = 1) → (∑ N ∈ G, eps N) % 2 = (G.card : ℤ) % 2 := by
        intro G
        induction G using Finset.induction_on with
        | empty => intro _; simp
        | insert a G ha ih =>
          intro hG
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          push_cast
          have h1 := hG a (Finset.mem_insert_self a G)
          have h2 := ih (fun N hN => hG N (Finset.mem_insert_of_mem hN))
          omega
      exact hcon (goodTreesOn (bClass hs1 d hd) (s - 1) S) hmod
    obtain ⟨k, hk⟩ := hodd
    have hcard_mod : ((goodTreesOn (bClass hs1 d hd) (s - 1) S).card : ℤ) % 2 = 1 := by
      rw [hk]; push_cast; omega
    have htot_mod : tot % 2 = 1 := hsum_mod.trans hcard_mod
    exact ⟨tot / 2, by omega⟩
  have hsign_odd : Odd ((-1 : ℤ) ^ (2 ^ (s - 1) - 1) * tot) := by
    have h1 : (-1 : ℤ) ^ (2 ^ (s - 1) - 1) = 1 ∨ (-1 : ℤ) ^ (2 ^ (s - 1) - 1) = -1 :=
      neg_one_pow_eq_or ℤ (2 ^ (s - 1) - 1)
    rcases h1 with h1 | h1
    · rw [h1, one_mul]; exact htot_odd
    · rw [h1, neg_one_mul]; exact htot_odd.neg
  have h2M : (2 : ℚ) * ((2 ^ (s - 1) : ℕ) : ℚ) = (2 : ℚ) ^ s := by
    push_cast
    rw [← pow_succ', show s - 1 + 1 = s by omega]
  have h2s_ne : (2 : ℚ) ^ s ≠ 0 := by positivity
  refine ⟨(-1 : ℤ) ^ (2 ^ (s - 1) - 1) * tot, 1, hsign_odd, odd_one, ?_⟩
  unfold Lcoeff
  rw [htr_tot, hScard, h2M]
  push_cast
  field_simp [h2s_ne]

theorem Lcoeff_proper_val2Ge {s : ℕ} (hs : 2 ≤ s)
    (d : Fin (2 ^ (s - 1)) → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    (S : Finset (Fin (2 ^ (s - 1)))) (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    Val2Ge S.card (Lcoeff (by omega : 1 ≤ s) d hd S) := by
  have hk1 : 1 ≤ S.card := Finset.card_pos.2 hne
  have hks : S.card < 2 ^ (s - 1) := by
    have hlt : S.card < (Finset.univ : Finset (Fin (2 ^ (s - 1)))).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.2 hnu)
    simpa using hlt
  exact prop_2_7 (by omega : 1 ≤ s) d hd hk1 hks

theorem Lcoeff_univ_val2Eq {s : ℕ} (hs : 2 ≤ s)
    (d : Fin (2 ^ (s - 1)) → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    (hsum : ∑ i, d i = 0) (heven : IsEvenBasis d hd)
    (hodd : Odd (goodTreesOn (bClass (by omega : 1 ≤ s) d hd) (s - 1) Finset.univ).card) :
    Val2Eq (2 ^ (s - 1) - 1) (Lcoeff (by omega : 1 ≤ s) d hd Finset.univ) := by
  have hScard : (Finset.univ : Finset (Fin (2 ^ (s - 1)))).card = 2 ^ (s - 1) := by simp
  have hcard_even : Even (Fintype.card (Fin (2 ^ (s - 1)))) := by
    rw [Fintype.card_fin]
    exact ⟨2 ^ (s - 2), by
      have h1 : s - 1 = (s - 2) + 1 := by omega
      rw [h1, pow_succ]; ring⟩
  have hbzero : bSum (bClass (by omega : 1 ≤ s) d hd) Finset.univ = (0, 0) :=
    bSum_univ_eq_zero (by omega : 1 ≤ s) hcard_even d hd hsum heven
  exact prop_4_5 hs d hd hScard hbzero hodd

end OMA.BGS
