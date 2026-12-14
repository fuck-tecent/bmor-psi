import Conjectures.Vizing.SimultaneousOmissionsWithProtectedHeads

open Finset

private theorem uniform_label_count
    {V W Λ : Type} [Fintype V] [Fintype W] [Fintype Λ]
    (D : Finset (V × W)) (L : W → Finset Λ) (M h : ℕ) :
    (by
      classical
      exact (∀ i, h ≤ (univ.filter fun y => i ∈ L y).card) →
        (∀ y, (L y).card ≤ M * (univ.filter fun x => (x,y) ∈ D).card) →
        Fintype.card Λ * h ≤ M * D.card) := by
  classical
  intro hlo hhi
  have hf (y : W) : (univ.filter fun x => (x,y) ∈ D).card ≤
      (D.filter fun p => p.2 = y).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x,y))
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
    · intro x _ x' _ he
      exact congrArg Prod.fst he
  have hs : ∑ i : Λ, (univ.filter fun y => i ∈ L y).card = ∑ y, (L y).card := by
    simp only [Finset.card_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun y _ => ?_)
    rw [← Finset.card_filter]
    simp
  calc
    _ = ∑ _ : Λ, h := by simp
    _ ≤ ∑ i : Λ, (univ.filter fun y => i ∈ L y).card := sum_le_sum fun i _ => hlo i
    _ = ∑ y, (L y).card := hs
    _ ≤ ∑ y, M * (D.filter fun p => p.2 = y).card :=
      sum_le_sum fun y _ => (hhi y).trans (Nat.mul_le_mul_left M (hf y))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter D univ Prod.snd]
      simp


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem Conjectures.Vizing.UniformLabelTablesOnCartesianProducts : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∀ (Λ : Type) [Fintype Λ] [Nonempty Λ] (T : Λ → Finset V) (M : ℕ)
        (S : Finset V → Finset Λ) (B : Finset V → Finset (Finset Λ × Finset Λ))
        (E : Finset V → Finset (Λ × Λ)),
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
    let recv (X T : Finset V) := hit X T ∨ covers X T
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
    0 < M → (∀ i, (T i).Nonempty) → valid T M S B E →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (D : Finset (V × W)),
    let layer (y : W) := Finset.univ.filter fun x : V => (x,y) ∈ D
    let domH (Q : Finset W) := ∀ y : W, ∃ z ∈ Q, z = y ∨ H.Adj z y
    (∀ z : V × W, ∃ u ∈ D, u = z ∨ (G.boxProd H).Adj u z) →
    (∃ L : W → Finset Λ, ∀ y,
      (L y).card ≤ M * (layer y).card ∧
      (∀ i, hit (layer y) (T i) → i ∈ L y) ∧
      (∀ i, ∃ z, (z = y ∨ H.Adj z y) ∧ i ∈ L z)) ∧
    (∀ h : ℕ, IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ domH Q} h →
      Fintype.card Λ * h ≤ M * D.card)) := by
  classical
  intro V _ G Λ _ _ T M S B E covered covers hit recv agrees fee valid
    _ _ hvalid W _ H D layer domH hdom
  have escape (y : W) (t : V) (ht : ¬covered (layer y) t) :
      ∃ z, H.Adj z y ∧ t ∈ layer z := by
    obtain ⟨⟨x,z⟩,hx,h⟩ := hdom (t,y)
    have hL : x ∈ layer z := mem_filter.mpr ⟨mem_univ _,hx⟩
    rcases h with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact (ht ⟨_,hL,Or.inl rfl⟩).elim
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hadj,he⟩|⟨hadj,he⟩
    · change z = y at he
      subst z
      exact (ht ⟨_,hL,Or.inr hadj⟩).elim
    · change x = t at he
      subst x
      exact ⟨z,hadj,hL⟩
  have hrow := fun y => hvalid (layer y)
  let Occ := {u : W × (Finset Λ × Finset Λ) // u.2 ∈ B (layer u.1)}
  let atB (y : W) (b : Finset Λ × Finset Λ) (hb : b ∈ B (layer y)) : Occ := ⟨(y,b),hb⟩
  let R (v : Occ) := v.val.2.1
  let O (v : Occ) := v.val.2.2
  let A (v : Occ) := univ.filter (fun i => ∃ z, H.Adj z v.val.1 ∧ i ∈ S (layer z))
  let F (v : Occ) := univ.filter (fun e : Λ × Λ =>
    e.1 ∈ O v ∧ e.2 ∈ R v ∧ ∃ z, H.Adj z v.val.1 ∧ e ∈ E (layer z))
  have hsym (r o r' o' : Finset Λ) (ha : agrees r o r' o') : agrees r' o' r o := by
    obtain ⟨⟨i,hi,hi',j,hj,hj',hne⟩,h₁,h₂⟩ := ha
    refine ⟨⟨j,hj,hj',i,hi,hi',Ne.symm hne⟩,?_,?_⟩
    · intro k hk
      obtain ⟨l,hl,hr,hkl⟩ := h₂ k hk
      exact ⟨l,hl,hr,Ne.symm hkl⟩
    · intro k hk
      obtain ⟨l,hl,hr,hkl⟩ := h₁ k hk
      exact ⟨l,hl,hr,Ne.symm hkl⟩
  let J : SimpleGraph Occ :=
    { Adj := fun v w => H.Adj w.val.1 v.val.1 ∧ agrees (R v) (O v) (R w) (O w)
      symm := ⟨fun _ _ h => ⟨h.1.symm,hsym _ _ _ _ h.2⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hO (v : Occ) : (O v).Nonempty ∧ O v ⊆ R v := by
    have h := (hrow v.val.1).1 v.val.2 v.property
    exact ⟨h.1,h.2.1⟩
  have hcov (v : Occ) : (∃ w, J.Adj v w) ∨ ∃ i ∈ O v, i ∈ A v := by
    obtain ⟨t,ht,hhelp⟩ := (hrow v.val.1).2.2.2.2.2.1 v.val.2 v.property
    obtain ⟨z,hz,htz⟩ := escape v.val.1 t ht
    rcases hhelp (layer z) htz with ⟨i,hi,hiz⟩|⟨a,ha,hag⟩
    · exact Or.inr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,z,hz,hiz⟩⟩
    · exact Or.inl ⟨atB z a ha,hz,hag⟩
  have hrank (v : Occ) : ∃ rank : Λ → ℕ, ∀ e ∈ F v,
        e.1 ∈ O v ∧ e.1 ∈ A v ∧ e.2 ∈ R v ∧ rank e.1 < rank e.2 := by
    obtain ⟨r,hr⟩ := (hrow v.val.1).2.2.2.2.2.2.2 v.val.2 v.property
    refine ⟨fun i => (r i).val, ?_⟩
    intro e he
    obtain ⟨h₁,h₂,z,hz,he'⟩ := (mem_filter.mp he).2
    have hs := ((hrow z).2.2.2.2.2.2.1 e he').1
    exact ⟨h₁,mem_filter.mpr ⟨mem_univ _,z,hz,hs⟩,h₂,hr _ _ he' h₁ h₂⟩
  obtain ⟨o,ho⟩ := Conjectures.Vizing.SimultaneousOmissionsWithProtectedHeads
    Occ Λ J R O A F hO (fun _ _ h => h.2) hcov hrank
  let keep (y : W) (b : {b // b ∈ B (layer y)}) :=
    b.val.1.erase (o (atB y b.val b.property))
  let L (y : W) := S (layer y) ∪ (B (layer y)).attach.biUnion (keep y)
  have fixed {y : W} {i : Λ} (hi : i ∈ S (layer y)) : i ∈ L y := mem_union_left _ hi
  have retained (v : Occ) {i : Λ} (hi : i ∈ R v) (hne : i ≠ o v) : i ∈ L v.val.1 :=
    mem_union_right _ (mem_biUnion.mpr
      ⟨⟨v.val.2,v.property⟩,mem_attach _ _,mem_erase.mpr ⟨hne,hi⟩⟩)
  have hcost (y : W) : (L y).card ≤ M * (layer y).card := by
    refine le_trans (card_union_le _ _) (le_trans
      (Nat.add_le_add_left (Finset.card_biUnion_le (t := keep y)) _) ?_)
    refine le_trans ?_ (hrow y).2.2.1
    unfold fee
    apply Nat.add_le_add_left
    apply le_of_eq
    calc
      _ = ∑ b ∈ (B (layer y)).attach, (b.val.1.card - 1) := by
        apply sum_congr rfl
        intro b _
        let v := atB y b.val b.property
        exact card_erase_of_mem ((hO v).2 (ho v).1)
      _ = _ := Finset.sum_attach (B (layer y)) (fun b : Finset Λ × Finset Λ => b.1.card - 1)
  have hhit (y : W) (i : Λ) (hi : hit (layer y) (T i)) : i ∈ L y := by
    rcases (hrow y).2.2.2.2.1 i hi with hs|⟨b,hb,hi',hnot⟩
    · exact fixed hs
    · let v := atB y b hb
      exact retained v hi' (fun e => hnot (e ▸ (ho v).1))
  have hall (y : W) (i : Λ) : ∃ z, (z = y ∨ H.Adj z y) ∧ i ∈ L z := by
    by_cases h : recv (layer y) (T i)
    · rcases (hrow y).2.2.2.1 i h with hs|⟨b,hb,hb'⟩|⟨j,hj⟩
      · exact ⟨y,Or.inl rfl,fixed hs⟩
      · let v := atB y b hb
        by_cases hi : i = o v
        · subst i
          rcases (ho v).2.2 with ha|⟨w,hw,hr,hne⟩
          · obtain ⟨z,hz,hz'⟩ := (mem_filter.mp ha).2
            exact ⟨z,Or.inr hz,fixed hz'⟩
          · exact ⟨w.val.1,Or.inr hw.1,retained w hr hne⟩
        · exact ⟨y,Or.inl rfl,retained v hb' hi⟩
      · obtain ⟨_,t,ht,hhelp⟩ := (hrow y).2.2.2.2.2.2.1 (j,i) hj
        obtain ⟨z,hz,htz⟩ := escape y t ht
        rcases hhelp (layer z) htz with hs|⟨b,hb,hj',hi⟩
        · exact ⟨z,Or.inr hz,fixed hs⟩
        · let v := atB z b hb
          have he : (j,i) ∈ F v := mem_filter.mpr ⟨mem_univ _,hj',hi,y,hz.symm,hj⟩
          exact ⟨z,Or.inr hz,retained v hi (Ne.symm ((ho v).2.1 _ he))⟩
    · have hn : ¬ covers (layer y) (T i) := fun hc => h (Or.inr hc)
      unfold covers at hn
      push Not at hn
      obtain ⟨t,ht,htu⟩ := hn
      obtain ⟨z,hz,htz⟩ := escape y t htu
      exact ⟨z,Or.inr hz,hhit z i ⟨t,ht,htz⟩⟩
  refine ⟨⟨L,fun y => ⟨hcost y,hhit y,hall y⟩⟩,?_⟩
  intro h hMin
  refine uniform_label_count D L M h ?_ hcost
  intro i
  refine hMin.2 ⟨_,rfl,?_⟩
  intro y
  obtain ⟨z,hz,hi⟩ := hall y i
  exact ⟨z,mem_filter.mpr ⟨mem_univ _,hi⟩,hz⟩
