
import Mathlib

open Finset

private theorem linkKonig {V : Type} [Fintype V] [LinearOrder V]
    (L : Finset (Finset V)) (side : V → Bool) (hc : ∀ e ∈ L, e.card = 2)
    (hb : ∀ x y : V, ({x,y} : Finset V) ∈ L → side x ≠ side y) :
    ∃ (M : Finset (Finset V)) (C : Finset V), M ⊆ L ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ C.card ≤ M.card ∧
      (∀ e ∈ L, ∃ x ∈ C, x ∈ e) := by
  classical
  let N (x : V) := univ.filter fun y : V =>
    side x = true ∧ side y = false ∧ ({x,y} : Finset V) ∈ L
  let cost (s : Finset V) := (univ \ s).card + (s.biUnion N).card
  obtain ⟨S, _, hmin⟩ := exists_min_image (univ : Finset (Finset V)) cost univ_nonempty
  let d := S.card - (S.biUnion N).card
  have hzero : cost S ≤ (univ : Finset V).card := by
    simpa [cost] using hmin ∅ (mem_univ _)
  have hS := card_sdiff_add_card_eq_card (subset_univ S)
  have hcost : cost S + d = (univ : Finset V).card := by
    unfold d cost at *
    omega
  have hdef (s : Finset V) : s.card ≤ (s.biUnion N).card + d := by
    have h1 := hmin s (mem_univ _)
    have h2 := card_sdiff_add_card_eq_card (subset_univ s)
    unfold cost at h1 hcost
    omega
  let D : Finset (V ⊕ Fin d) := univ.image Sum.inr
  have hD : D.card = d := by
    unfold D
    rw [card_image_of_injective _ (fun _ _ h => Sum.inr.inj h)]
    simp
  let A (x : V) : Finset (V ⊕ Fin d) := (N x).image Sum.inl ∪ D
  have hall (s : Finset V) : s.card ≤ (s.biUnion A).card := by
    by_cases h : s.Nonempty
    · obtain ⟨x, hx⟩ := h
      have hdis : Disjoint ((s.biUnion N).image (Sum.inl : V → V ⊕ Fin d)) D := by
        apply disjoint_left.mpr
        intro z hz hz'
        obtain ⟨v, _, rfl⟩ := mem_image.mp hz
        obtain ⟨w, _, he⟩ := mem_image.mp hz'
        cases he
      calc
        s.card ≤ (s.biUnion N).card + d := hdef s
        _ = ((s.biUnion N).image Sum.inl ∪ D).card := by
          rw [card_union_of_disjoint hdis, hD,
            card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)]
        _ ≤ _ := by
          apply card_le_card
          intro z hz
          rcases mem_union.mp hz with hz | hz
          · obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
            obtain ⟨w, hw, hvw⟩ := mem_biUnion.mp hv
            exact mem_biUnion.mpr ⟨w, hw, mem_union.mpr (Or.inl (mem_image_of_mem _ hvw))⟩
          · exact mem_biUnion.mpr ⟨x, hx, mem_union.mpr (Or.inr hz)⟩
    · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  let g (x : V) := (f x).elim id (fun _ => x)
  let T := univ.filter (fun x : V => f x = Sum.inl (g x))
  have hT : (univ : Finset V).card ≤ T.card + d := by
    have hsub : univ.image f ⊆ T.image f ∪ D := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      cases he : f x with
      | inl y =>
        refine mem_union.mpr (Or.inl (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩))
        simp [g, he]
      | inr z => exact mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ z)))
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rwa [card_image_of_injective _ hf, card_image_of_injective _ hf, hD] at h
  have hadj (x : V) (hx : x ∈ T) :
      side x = true ∧ side (g x) = false ∧ ({x, g x} : Finset V) ∈ L := by
    have h := hmem x
    rw [(mem_filter.mp hx).2] at h
    rcases mem_union.mp h with h | h
    · obtain ⟨v, hv, he⟩ := mem_image.mp h
      rw [← Sum.inl.inj he]
      exact (mem_filter.mp hv).2
    · obtain ⟨z, _, he⟩ := mem_image.mp h
      cases he
  let edge (x : V) : Finset V := {x, g x}
  have common {x y z : V} (hx : x ∈ T) (hy : y ∈ T)
      (hzx : z ∈ edge x) (hzy : z ∈ edge y) : x = y := by
    obtain ⟨hx1, hx2, _⟩ := hadj x hx
    obtain ⟨hy1, hy2, _⟩ := hadj y hy
    simp only [edge, mem_insert, mem_singleton] at hzx hzy
    rcases hzx with rfl | h <;> rcases hzy with h' | h'
    · exact h'
    · rw [h', hy2] at hx1
      contradiction
    · rw [← h', h, hx2] at hy1
      contradiction
    · apply hf
      rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2, ← h, h']
  let C := (univ \ S) ∪ S.biUnion N
  refine ⟨T.image edge, C, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    exact (hadj x hx).2.2
  · intro e he a ha hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    exact disjoint_left.mpr (fun _ hz hz' => hne (congrArg edge (common hx hy hz hz')))
  · have hinj : Set.InjOn edge (↑T : Set V) := by
      intro x hx y hy he
      have hz : x ∈ edge x := mem_insert_self _ _
      exact common hx hy hz (he ▸ hz)
    rw [card_image_of_injOn hinj]
    have hle : C.card ≤ cost S := card_union_le _ _
    omega
  · intro e he
    obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp (hc e he)
    have hne := hb x y he
    by_cases hxs : x ∈ S
    · by_cases hys : y ∈ S
      · cases hx : side x with
        | true =>
          have hy : side y = false := by cases h : side y <;> first | rfl | exact (hne (hx.trans h.symm)).elim
          have hn : y ∈ N x := mem_filter.mpr ⟨mem_univ _, hx, hy, he⟩
          exact ⟨y, mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x, hxs, hn⟩)), by simp⟩
        | false =>
          have hy : side y = true := by cases h : side y <;> first | rfl | exact (hne (hx.trans h.symm)).elim
          have hn : x ∈ N y := mem_filter.mpr ⟨mem_univ _, hy, hx, by rw [pair_comm]; exact he⟩
          exact ⟨x, mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨y, hys, hn⟩)), by simp⟩
      · exact ⟨y, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨mem_univ _, hys⟩)), by simp⟩
    · exact ⟨x, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨mem_univ _, hxs⟩)), by simp⟩
set_option maxHeartbeats 4500000 in
theorem Conjectures.Erdos.TuzaOrderedBipartiteLinksStrict : (by
  classical
  exact ∀ {V : Type} [Fintype V] [LinearOrder V] (E : Finset (Finset V)),
    let T := ((Finset.univ : Finset V).powersetCard 3).filter
      (fun t => t.powersetCard 2 ⊆ E)
    (∀ e ∈ E, e.card = 2) →
    T.Nonempty →
    (∀ v : V, ∃ side : V → Bool, ∀ x y : V,
      v < x → v < y →
      ({v, x} : Finset V) ∈ E → ({v, y} : Finset V) ∈ E →
      ({x, y} : Finset V) ∈ E → side x ≠ side y) →
    ∃ P B : Finset (Finset V),
      P ⊆ T ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B ⊆ E ∧ (∀ t ∈ T, ∃ e ∈ B, e ⊆ t) ∧
      B.card + 1 ≤ 2 * P.card) := by
  classical
  intro V _ _ E T _ ht ho
  have edge (t) (ht : t ∈ T) (x y : V) (hx : x ∈ t) (hy : y ∈ t) (hne : x ≠ y) :
      ({x,y} : Finset V) ∈ E := by
    exact (mem_filter.mp ht).2 (mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy), by simp [hne]⟩)
  have size (t) (ht : t ∈ T) : t.card = 3 :=
    (mem_powersetCard.mp (mem_filter.mp ht).1).2
  suffices H : ∀ S : Finset (Finset V), S ⊆ T → S.Nonempty →
      ∃ P B : Finset (Finset V), P ⊆ S ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B ⊆ E ∧ (∀ t ∈ S, ∃ e ∈ B, e ⊆ t) ∧ B.card + 1 ≤ 2 * P.card from
    H T (Subset.refl _) ht
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hST hS
    let W := S.biUnion id
    obtain ⟨t₀,ht₀⟩ := hS
    obtain ⟨x₀,hx₀⟩ := card_pos.mp (show 0 < t₀.card by rw [size _ (hST ht₀)]; decide)
    have hW : W.Nonempty := ⟨x₀,mem_biUnion.mpr ⟨t₀,ht₀,hx₀⟩⟩
    let v := W.min' hW
    have hv (t) (ht : t ∈ S) (x) (hx : x ∈ t) (hne : x ≠ v) : v < x :=
      lt_of_le_of_ne (min'_le _ _ (mem_biUnion.mpr ⟨t,ht,hx⟩)) hne.symm
    obtain ⟨t₁,ht₁,hvt₁⟩ := mem_biUnion.mp (min'_mem W hW)
    change v ∈ t₁ at hvt₁
    let L := (S.filter (fun t => v ∈ t)).image (fun t => t.erase v)
    have link (e) (he : e ∈ L) : v ∉ e ∧ insert v e ∈ S ∧ e.card = 2 := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      obtain ⟨ht,hvt⟩ := mem_filter.mp ht
      exact ⟨notMem_erase _ _, by rwa [insert_erase hvt],
        by rw [card_erase_of_mem hvt, size t (hST ht)]⟩
    have eraseL (t) (ht : t ∈ S) (hv : v ∈ t) : t.erase v ∈ L :=
      mem_image.mpr ⟨t, mem_filter.mpr ⟨ht,hv⟩, rfl⟩
    have leE (e) (he : e ∈ L) : e ∈ E :=
      (mem_filter.mp (hST (link e he).2.1)).2
        (mem_powersetCard.mpr ⟨subset_insert _ _, (link _ he).2.2⟩)
    let N := fun x : V => v < x ∧ ({v,x} : Finset V) ∈ E
    have near (e) (he : e ∈ L) (x) (hx : x ∈ e) : N x := by
      obtain ⟨hn,hi,_⟩ := link e he
      have hne : x ≠ v := by rintro rfl; contradiction
      have hx' : x ∈ insert v e := mem_insert_of_mem hx
      exact ⟨hv _ hi x hx' hne,edge _ (hST hi) v x (mem_insert_self ..) hx' hne.symm⟩
    obtain ⟨c,hc⟩ := ho v
    have diff (x y : V) (hx : N x) (hy : N y) (he : ({x,y} : Finset V) ∈ E) :
        c x ≠ c y := hc x y hx.1 hy.1 hx.2 hy.2 he
    obtain ⟨M,C,hML,hm,hC,hcov⟩ := linkKonig L c (fun e he => (link _ he).2.2)
      (fun x y he => diff x y (near _ he x (by simp)) (near _ he y (by simp)) (leE _ he))
    have hpos : 0 < M.card := by
      obtain ⟨x,hx,_⟩ := hcov _ (eraseL _ ht₁ hvt₁)
      exact (card_pos.mpr ⟨x,hx⟩).trans_le hC
    let P := M.image (insert v)
    have sub : P ⊆ S := by
      intro t ht
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      exact (link _ (hML he)).2.1
    have pc : P.card = M.card := by
      apply card_image_of_injOn
      intro e he f hf h
      change insert v e = insert v f at h
      simpa [(link _ (hML he)).1,(link _ (hML hf)).1] using congrArg (fun t : Finset V => t.erase v) h
    have pack : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1 := by
      intro t ht u hu
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
      intro hne
      apply card_le_one.mpr
      have hdis := disjoint_left.mp (hm e he f hf (fun h => hne (by rw [h])))
      simp only [mem_inter,mem_insert]
      grind
    let A := (C.image (fun x => ({v,x} : Finset V))) ∩ E
    have ac : A.card ≤ M.card := (card_le_card inter_subset_left).trans (card_image_le.trans hC)
    have star (t) (ht : t ∈ S) (hvt : v ∈ t) : ∃ e ∈ A, e ⊆ t := by
      obtain ⟨x,hx,hxt⟩ := hcov _ (eraseL _ ht hvt)
      exact ⟨{v,x},mem_inter.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,
        (near _ (eraseL _ ht hvt) x hxt).2⟩, insert_subset hvt (singleton_subset_iff.mpr (mem_erase.mp hxt).2)⟩
    have me : M ⊆ E := fun _ he => leE _ (hML he)
    let Y := S.filter (fun t => v ∉ t ∧ ∀ e ∈ M, ¬ e ⊆ t)
    have rest (t) (ht : t ∈ S) (hn : t ∉ Y) (hv : v ∉ t) : ∃ e ∈ M, e ⊆ t := by
      simpa [Y,ht,hv] using hn
    by_cases hy : Y.Nonempty
    · have ys : Y ⊂ S := ⟨filter_subset _ _, fun h => (mem_filter.mp (h ht₁)).2.1 hvt₁⟩
      obtain ⟨Q,B,hQ,qp,be,bc,hb⟩ := ih Y ys (ys.1.trans hST) hy
      have pq (t) (ht : t ∈ P) (u) (hu : u ∈ Q) : (t ∩ u).card ≤ 1 := by
        obtain ⟨e,he,rfl⟩ := mem_image.mp ht
        obtain ⟨hn,hn'⟩ := (mem_filter.mp (hQ hu)).2
        have ss : (insert v e ∩ u) ⊂ e := by
          constructor
          · intro x hx
            have := mem_inter.mp hx
            exact (mem_insert.mp this.1).resolve_left (by rintro rfl; exact hn this.2)
          · exact fun h => hn' _ he (h.trans inter_subset_right)
        have := card_lt_card ss
        rw [(link _ (hML he)).2.2] at this
        omega
      have pd : Disjoint P Q := disjoint_left.mpr (by
        intro t ht hu
        obtain ⟨e,he,rfl⟩ := mem_image.mp ht
        exact (mem_filter.mp (hQ hu)).2.1 (mem_insert_self ..))
      refine ⟨P ∪ Q,A ∪ M ∪ B, union_subset sub (hQ.trans ys.1), ?_,
        union_subset (union_subset inter_subset_right me) be, ?_, ?_⟩
      · intro t ht u hu hne
        rcases mem_union.mp ht with ht|ht <;> rcases mem_union.mp hu with hu|hu
        · exact pack _ ht _ hu hne
        · exact pq _ ht _ hu
        · rw [inter_comm]; exact pq _ hu _ ht
        · exact qp _ ht _ hu hne
      · intro t ht
        by_cases hv : v ∈ t
        · obtain ⟨e,he,hs⟩ := star _ ht hv
          exact ⟨e,by simp [he],hs⟩
        by_cases h : t ∈ Y
        · obtain ⟨e,he,hs⟩ := bc _ h
          exact ⟨e,by simp [he],hs⟩
        obtain ⟨e,he,hs⟩ := rest _ ht h hv
        exact ⟨e,by simp [he],hs⟩
      · rw [card_union_of_disjoint pd,pc]
        have := card_union_le A M
        have := card_union_le (A ∪ M) B
        omega
    have hit (t) (ht : t ∈ S) (hn : v ∉ t) : ∃ e ∈ M, e ⊆ t :=
      rest _ ht (fun h => hy ⟨t,h⟩) hn
    by_cases hall : L ⊆ M
    · refine ⟨P,M,sub,pack,me,?_,by omega⟩
      intro t ht
      by_cases h : v ∈ t
      · exact ⟨_,hall (eraseL _ ht h),erase_subset _ _⟩
      exact hit _ ht h
    by_cases full : ∀ e ∈ M, ∃ t ∈ S, v ∉ t ∧ e ⊆ t
    · obtain ⟨a,ha,han⟩ := not_subset.mp hall
      choose! F hF using full
      have inside (e) (he : e ∈ M) (x) (hx : x ∈ F e) (nx : N x) : x ∈ e := by
        by_contra h
        obtain ⟨y,z,hyz,heq⟩ := card_eq_two.mp (link _ (hML he)).2.2
        have hye : y ∈ e := by rw [heq]; simp
        have hze : z ∈ e := by rw [heq]; simp
        have ny := near _ (hML he) y hye
        have nz := near _ (hML he) z hze
        have hxy := diff x y nx ny (edge _ (hST (hF _ he).1) x y hx ((hF _ he).2.2 hye)
          (by rintro rfl; contradiction))
        have hxz := diff x z nx nz (edge _ (hST (hF _ he).1) x z hx ((hF _ he).2.2 hze)
          (by rintro rfl; contradiction))
        have hyz' := diff y z ny nz (heq ▸ leE _ (hML he))
        cases h₁ : c x <;> cases h₂ : c y <;> cases h₃ : c z <;> simp [h₁,h₂,h₃] at hxy hxz hyz'
      have inj : Set.InjOn F (M : Set (Finset V)) := by
        intro e he f hf hef
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [(link _ (hML he)).2.2]; decide)
        by_contra h
        exact disjoint_left.mp (hm _ he _ hf h) hx (inside f hf x (hef ▸ (hF e he).2.2 hx)
          (near _ (hML he) x hx))
      have nope : insert v a ∉ M.image F := by
        intro h
        obtain ⟨e,he,heq⟩ := mem_image.mp h
        exact (hF _ he).2.1 (heq.symm ▸ mem_insert_self ..)
      have cross (e) (he : e ∈ M) : (insert v a ∩ F e).card ≤ 1 := by
        have ss : insert v a ∩ F e ⊂ a := by
          constructor
          · intro x hx
            obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
            exact (mem_insert.mp h₁).resolve_left (by rintro rfl; exact (hF _ he).2.1 h₂)
          · intro h
            have subae : a ⊆ e := fun x hx => inside _ he _ (mem_inter.mp (h hx)).2 (near _ ha _ hx)
            have eq := eq_of_subset_of_card_le subae (by rw [(link _ ha).2.2,(link _ (hML he)).2.2])
            exact han (eq.symm ▸ he)
        have h := card_lt_card ss
        rw [(link _ ha).2.2] at h
        omega
      refine ⟨insert (insert v a) (M.image F), A ∪ M, insert_subset (link _ ha).2.1 ?_,?_,
        union_subset inter_subset_right me,?_,?_⟩
      · intro t ht
        obtain ⟨e,he,rfl⟩ := mem_image.mp ht
        exact (hF _ he).1
      · intro t ht u hu hne
        rcases mem_insert.mp ht with rfl | ht
        · obtain ⟨e,he,rfl⟩ := mem_image.mp ((mem_insert.mp hu).resolve_left (Ne.symm hne))
          exact cross _ he
        obtain ⟨e,he,rfl⟩ := mem_image.mp ht
        rcases mem_insert.mp hu with rfl | hu
        · rw [inter_comm]; exact cross _ he
        obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
        have ss : F e ∩ F f ⊆ F e \ e := by
          intro x hx
          obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
          refine mem_sdiff.mpr ⟨h₁,fun h => ?_⟩
          exact disjoint_left.mp (hm _ he _ hf (fun heq => hne (congrArg F heq))) h
            (inside _ hf _ h₂ (near _ (hML he) _ h))
        exact (card_le_card ss).trans (by rw [card_sdiff_of_subset (hF _ he).2.2,
          size _ (hST (hF _ he).1),(link _ (hML he)).2.2])
      · intro t ht
        by_cases hv : v ∈ t
        · obtain ⟨e,he,hs⟩ := star _ ht hv
          exact ⟨e,mem_union_left _ he,hs⟩
        obtain ⟨e,he,hs⟩ := hit _ ht hv
        exact ⟨e,mem_union_right _ he,hs⟩
      · rw [card_insert_of_notMem nope,card_image_of_injOn inj]
        have := card_union_le A M
        omega
    push Not at full
    obtain ⟨e,he,hn⟩ := full
    refine ⟨P,A ∪ M.erase e,sub,pack,union_subset inter_subset_right ((erase_subset _ _).trans me),?_,?_⟩
    · intro t ht
      by_cases hv : v ∈ t
      · obtain ⟨f,hf,hs⟩ := star _ ht hv
        exact ⟨f,mem_union_left _ hf,hs⟩
      obtain ⟨f,hf,hs⟩ := hit _ ht hv
      exact ⟨f,mem_union_right _ (mem_erase.mpr ⟨fun h => hn _ ht hv (h ▸ hs),hf⟩),hs⟩
    · have h := card_union_le A (M.erase e)
      rw [card_erase_of_mem he] at h
      omega
