import Conjectures.Vizing.UniformLabelTablesOnCartesianProducts

open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem Conjectures.Vizing.OneCenterPackingDeficitTable : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Nonempty V → ∀ (P : Finset V) (g : ℕ),
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
    let recv (X T : Finset V) := hit X T ∨ covers X T
    let minD (F : SimpleGraph V) (T : Finset V) (n : ℕ) :=
      IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ F.Adj u v} n
    let pack (P : Finset V) := ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ x : V,
      (u = x ∨ G.Adj u x) → ¬ (v = x ∨ G.Adj v x)
    minD G Finset.univ g → pack P → P.card + 1 = g →
    let Λ := Option ↥P
    let U := Finset.univ.filter fun x => ¬ covered P x
    let T : Λ → Finset V := fun l => match l with
      | none => U
      | some u => {u.val}
    let agrees (R O R' O' : Finset Λ) :=
      (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
      (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
      (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)
    let fee (S : Finset Λ) (B : Finset (Finset Λ × Finset Λ)) :=
      S.card + ∑ b ∈ B, (b.1.card - 1)
    let valid (T : Λ → Finset V) (M : ℕ) (S : Finset V → Finset Λ)
        (B : Finset V → Finset (Finset Λ × Finset Λ)) (E : Finset V → Finset (Λ × Λ)) :=
      ∀ X : Finset V,
        (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
          (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
        (∀ e ∈ E X, e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
        fee (S X) (B X) ≤ M * X.card ∧
        (∀ i, recv X (T i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
        (∀ i, hit X (T i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
        (∀ b ∈ B X, ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2) ∧
        (∀ e ∈ E X, e.1 ∈ S X ∧ ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ∧
        (∀ b ∈ B X, ∃ rank : Λ → Fin (Fintype.card Λ),
          ∀ Y : Finset V, ∀ e ∈ E Y, e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2)
    U.Nonempty ∧
    (∃ (S : Finset V → Finset Λ) (B : Finset V → Finset (Finset Λ × Finset Λ)),
      valid T 1 S B (fun _ => ∅)) ∧
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (D : Finset (V × W)),
    let domH (Q : Finset W) := ∀ y : W, ∃ z ∈ Q, z = y ∨ H.Adj z y
    (∀ z : V × W, ∃ u ∈ D, u = z ∨ (G.boxProd H).Adj u z) →
    ∀ h : ℕ, IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ domH Q} h →
    g * h ≤ D.card) := by
  classical
  intro V _ G hV P g covered covers hit recv minD pack hmin hpack hg Λ U T agrees fee valid
  let R (X : Finset V) : Finset ↥P := univ.filter (fun i => covered X i.val)
  have mem_R (X : Finset V) (i : ↥P) : i ∈ R X ↔ covered X i.val := by simp [R]
  have recv_some (X : Finset V) (i : ↥P) : recv X (T (some i)) ↔ i ∈ R X := by
    rw [mem_R]
    change ((∃ v ∈ ({i.val} : Finset V), v ∈ X) ∨
      (∀ v ∈ ({i.val} : Finset V), covered X v)) ↔ covered X i.val
    simp only [mem_singleton, exists_eq_left, forall_eq]
    exact or_iff_right_of_imp fun hi => ⟨i.val,hi,Or.inl rfl⟩
  have recv_none (X : Finset V) : recv X (T none) ↔ recv X U := Iff.rfl
  have hU : U.Nonempty := by
    by_contra h
    have hcov : ∀ v : V, covered P v := fun v => by
      by_contra hv
      exact h ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    have hle := hmin.2 (show P.card ∈
      {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ (univ : Finset V), covered X v}
      from ⟨P,rfl,fun v _ => hcov v⟩)
    omega
  have touch_cap (X Y : Finset V)
      (hin : ∀ i ∈ R X, ∀ u ∈ X, (u = (i : ↥P).val ∨ G.Adj u i.val) → u ∈ Y) :
      (R X).card ≤ Y.card := by
    let witness (i : ↥(R X)) := Classical.choose ((mem_R X i.val).mp i.property)
    have hw (i : ↥(R X)) : witness i ∈ X ∧
        (witness i = i.val.val ∨ G.Adj (witness i) i.val.val) :=
      Classical.choose_spec ((mem_R X i.val).mp i.property)
    let f (i : ↥(R X)) : ↥Y := ⟨witness i, hin i.val i.property _ (hw i).1 (hw i).2⟩
    have hf : Function.Injective f := by
      intro i j he
      have hu : witness i = witness j := congrArg Subtype.val he
      by_contra hne
      have hne' : i.val.val ≠ j.val.val := fun h => hne (Subtype.ext (Subtype.ext h))
      have hi : i.val.val = witness i ∨ G.Adj i.val.val (witness i) :=
        (hw i).2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      have hj : j.val.val = witness i ∨ G.Adj j.val.val (witness i) := by
        rw [hu]
        exact (hw j).2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      exact (hpack _ i.val.property _ j.val.property hne' _ hi) hj
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have cap (X : Finset V) : (R X).card ≤ X.card :=
    touch_cap X X fun _ _ _ hx _ => hx
  have cap_hit (X : Finset V) (hh : hit X U) : (R X).card < X.card := by
    obtain ⟨v,hv,hvX⟩ := hh
    have hvP : ¬ covered P v := (mem_filter.mp hv).2
    have hle := touch_cap X (X.erase v) (fun i _ u hu h => by
      refine mem_erase.mpr ⟨?_,hu⟩
      intro he
      subst u
      exact hvP ⟨i.val,i.property,h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩)
    exact hle.trans_lt (card_erase_lt_of_mem hvX)
  let full (X : Finset V) : Finset Λ :=
    (R X).image Option.some ∪ (if recv X U then {none} else ∅)
  have mem_full_some (X : Finset V) (i : ↥P) :
      some i ∈ full X ↔ i ∈ R X := by
    unfold full
    by_cases h : recv X U <;> simp [h]
  have mem_full_none (X : Finset V) : none ∈ full X ↔ recv X U := by
    unfold full
    by_cases h : recv X U <;> simp [h]
  have mem_full (X : Finset V) (i : Λ) : i ∈ full X ↔ recv X (T i) := by
    cases i with
    | none => exact mem_full_none X
    | some i => exact (mem_full_some X i).trans (recv_some X i).symm
  have card_full (X : Finset V) :
      (full X).card = (R X).card + if recv X U then 1 else 0 := by
    unfold full
    have hr : ((R X).image Option.some).card = (R X).card :=
      card_image_of_injective _ (Option.some_injective _)
    by_cases h : recv X U
    · simp only [ite_eq_left h]
      rw [card_union_of_disjoint,hr,card_singleton]
      exact disjoint_left.mpr (by rintro j hj hjs; simp at hjs; subst j; simp at hj)
    · simp [h,hr]
  let exceeds (X : Finset V) := X.card < (full X).card
  have excess (X : Finset V) (ho : exceeds X) :
      (R X).card = X.card ∧ covers X U ∧ ¬ hit X U := by
    have hcap := cap X
    have hf := card_full X
    change X.card < (full X).card at ho
    have hr : recv X U := by
      by_contra hh
      rw [ite_eq_right hh,add_zero] at hf
      omega
    have hh : ¬ hit X U := by
      intro hi
      have hc := cap_hit X hi
      rw [ite_eq_left hr] at hf
      omega
    rw [ite_eq_left hr] at hf
    exact ⟨by omega, hr.resolve_left hh,hh⟩
  have miss (X : Finset V) (ho : exceeds X) :
      ∃ i ∈ R X, ∃ t, (i.val = t ∨ G.Adj i.val t) ∧ ¬ covered X t := by
    obtain ⟨he,hUcov,_⟩ := excess X ho
    by_contra hn
    have hall (i : ↥P) (hi : i ∈ R X) (t : V)
        (ht : i.val = t ∨ G.Adj i.val t) : covered X t := by
      by_contra hnc
      exact hn ⟨i,hi,t,ht,hnc⟩
    let C := (R X).image Subtype.val
    have hCP : C ⊆ P := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact i.property
    have hC : C.card = X.card := (card_image_of_injective _ Subtype.val_injective).trans he
    let Y := X ∪ (P \ C)
    have hY : ∀ t ∈ (univ : Finset V), covered Y t := by
      intro t _
      have liftX : covered X t → covered Y t := by
        rintro ⟨u,hu,h⟩
        exact ⟨u,mem_union_left _ hu,h⟩
      by_cases ht : covered P t
      · obtain ⟨p,hp,hpt⟩ := ht
        by_cases hpc : p ∈ C
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp hpc
          exact liftX (hall i hi t hpt)
        · exact ⟨p,mem_union_right _ (mem_sdiff.mpr ⟨hp,hpc⟩),hpt⟩
      · exact liftX (hUcov t (mem_filter.mpr ⟨mem_univ _,ht⟩))
    have hl := hmin.2 (show Y.card ∈
      {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ (univ : Finset V), covered X v}
      from ⟨Y,rfl,hY⟩)
    have hYP : Y.card ≤ P.card := by
      calc
        _ ≤ X.card + (P \ C).card := card_union_le _ _
        _ = P.card := by
          have hle := card_le_card hCP
          rw [card_sdiff_of_subset hCP, hC]
          omega
    omega
  let center (X : Finset V) (ho : exceeds X) : ↥P := Classical.choose (miss X ho)
  have center_mem (X : Finset V) (ho : exceeds X) : center X ho ∈ R X :=
    (Classical.choose_spec (miss X ho)).1
  have center_miss (X : Finset V) (ho : exceeds X) :
      ∃ t, ((center X ho).val = t ∨ G.Adj (center X ho).val t) ∧ ¬ covered X t :=
    (Classical.choose_spec (miss X ho)).2
  let packet (i : ↥P) : Finset Λ := {none,some i}
  let block (X : Finset V) : Finset Λ :=
    if ho : exceeds X then packet (center X ho) else ∅
  let S (X : Finset V) : Finset Λ := full X \ block X
  let B (X : Finset V) : Finset (Finset Λ × Finset Λ) :=
    if exceeds X then {(block X,block X)} else ∅
  have block_eq (X : Finset V) (ho : exceeds X) : block X = packet (center X ho) := by
    simp [block,ho]
  have group_eq (X : Finset V) (ho : exceeds X) : B X = {(block X,block X)} := by
    simp [B,ho]
  have packet_card (i : ↥P) : (packet i).card = 2 := by simp [packet]
  have packet_full (X : Finset V) (ho : exceeds X) : block X ⊆ full X := by
    rw [block_eq X ho]
    intro j hj
    have he : j = none ∨ j = some (center X ho) := by simpa [packet] using hj
    rcases he with rfl | rfl
    · exact (mem_full_none X).mpr (Or.inr (excess X ho).2.1)
    · exact (mem_full_some X _).mpr (center_mem X ho)
  have block_mem_data (X : Finset V) (b : Finset Λ × Finset Λ) (hb : b ∈ B X) :
      exceeds X ∧ b = (block X,block X) := by
    by_cases ho : exceeds X
    · exact ⟨ho,by simpa [B,ho] using hb⟩
    · simp [B,ho] at hb
  have agrees_packet (i : ↥P) : agrees (packet i) (packet i) (packet i) (packet i) := by
    refine ⟨⟨none,by simp [packet],by simp [packet],some i,by simp [packet],
      by simp [packet],by simp⟩, ?_,?_⟩
    · intro j hj
      cases j with
      | none => exact ⟨some i,by simp [packet],by simp [packet],by simp⟩
      | some j => exact ⟨none,by simp [packet],by simp [packet],by simp⟩
    · intro j hj
      cases j with
      | none => exact ⟨some i,by simp [packet],by simp [packet],by simp⟩
      | some j => exact ⟨none,by simp [packet],by simp [packet],by simp⟩
  have hvalid : valid T 1 S B (fun _ => ∅) := by
    intro X
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro b hb
      obtain ⟨ho,rfl⟩ := block_mem_data X b hb
      refine ⟨?_,Subset.rfl,?_,?_,?_⟩
      · rw [block_eq X ho]
        exact ⟨none,by simp [packet]⟩
      · rw [block_eq X ho,packet_card]
      · exact disjoint_left.mpr fun j hj hS => (mem_sdiff.mp hS).2 hj
      · intro a ha hne
        obtain ⟨_,h⟩ := block_mem_data X a ha
        exact (hne h).elim
    · intro e he
      exact (notMem_empty e he).elim
    · change (S X).card + ∑ b ∈ B X, (b.1.card-1) ≤ 1*X.card
      by_cases ho : exceeds X
      · have hR := (excess X ho).1
        have hrecv : recv X U := Or.inr (excess X ho).2.1
        have hf : (full X).card = X.card+1 := by rw [card_full,ite_eq_left hrecv,hR]
        have hbl : (block X).card = 2 := by rw [block_eq X ho,packet_card]
        rw [group_eq X ho,sum_singleton,one_mul]
        change (full X \ block X).card + ((block X).card-1) ≤ X.card
        have hle := card_le_card (packet_full X ho)
        rw [hf,hbl] at hle
        rw [card_sdiff_of_subset (packet_full X ho),hf,hbl]
        omega
      · have h : (full X).card ≤ X.card := le_of_not_gt ho
        simpa [S,block,B,ho] using h
    · intro i hi
      have hfull := (mem_full X i).mpr hi
      by_cases hb : i ∈ block X
      · have ho : exceeds X := by
          by_contra h
          simp [block,h] at hb
        exact Or.inr (Or.inl ⟨(block X,block X),by rw [group_eq X ho]; simp,hb⟩)
      · exact Or.inl (mem_sdiff.mpr ⟨hfull,hb⟩)
    · intro i hi
      have hf := (mem_full X i).mpr (Or.inl hi)
      refine Or.inl (mem_sdiff.mpr ⟨hf,?_⟩)
      intro hb
      have ho : exceeds X := by
        by_contra h
        simp [block,h] at hb
      rw [block_eq X ho] at hb
      have hb' : i = none ∨ i = some (center X ho) := by simpa [packet] using hb
      rcases hb' with rfl | rfl
      · exact (excess X ho).2.2 hi
      · obtain ⟨v,hv,hvX⟩ := center_miss X ho
        have hp : (center X ho).val ∈ X := by simpa [hit,T] using hi
        exact hvX ⟨_,hp,hv⟩
    · intro b hb
      obtain ⟨ho,rfl⟩ := block_mem_data X b hb
      obtain ⟨t,ht,hn⟩ := center_miss X ho
      refine ⟨t,hn,?_⟩
      intro Y htY
      let i := center X ho
      have hcover : covered Y i.val :=
        ⟨t,htY,ht.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
      have hf : some i ∈ full Y := (mem_full_some Y i).mpr ((mem_R Y i).mpr hcover)
      by_cases hS : some i ∈ S Y
      · exact Or.inl ⟨some i,by rw [block_eq X ho]; simp [packet,i],hS⟩
      · have hbY : some i ∈ block Y := by
          by_contra hn'
          exact hS (mem_sdiff.mpr ⟨hf,hn'⟩)
        have hoY : exceeds Y := by
          by_contra h
          simp [block,h] at hbY
        have he : i = center Y hoY := by
          rw [block_eq Y hoY] at hbY
          simpa [packet] using hbY
        refine Or.inr ⟨(block Y,block Y),by rw [group_eq Y hoY]; simp,?_⟩
        change agrees (block X) (block X) (block Y) (block Y)
        rw [block_eq X ho,block_eq Y hoY,← he]
        exact agrees_packet i
    · intro e he
      exact (notMem_empty e he).elim
    · intro b hb
      refine ⟨fun _ => ⟨0,by change 0 < Fintype.card (Option ↥P); simp⟩,?_⟩
      intro Y e he
      exact (notMem_empty e he).elim
  have hT : ∀ i : Λ, (T i).Nonempty := by
    intro i
    cases i with
    | none => exact hU
    | some i => exact ⟨i.val,by simp [T]⟩
  refine ⟨hU,⟨S,B,hvalid⟩,?_⟩
  intro W _ H D domH hdom h hh
  have hmain := Conjectures.Vizing.UniformLabelTablesOnCartesianProducts
    V G Λ T 1 S B (fun _ => ∅) (by decide) hT hvalid W H D hdom
  have hΛ : Fintype.card Λ = g := by
    change Fintype.card (Option ↥P) = g
    rw [Fintype.card_option,Fintype.card_coe]
    omega
  simpa only [hΛ,one_mul] using hmain.2 h hh
