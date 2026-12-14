import Mathlib

open Finset

namespace LimitedRows

private theorem sum_filter_cards {α β : Type} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    (∑ a ∈ A, (B.filter fun b => R a b).card) =
      ∑ b ∈ B, (A.filter fun a => R a b).card := by
  simp only [card_filter]
  rw [sum_comm]

theorem partition_data : (by
  classical
  exact ∀ {V W : Type} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    ∀ k : ℕ, IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧
      ∀ x ∈ (univ : Finset V), ∃ g ∈ S, g = x ∨ G.Adj g x} k →
    ∀ P : Finset V,
    let NG := fun g : V => univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let T := fun g : V => univ.filter (fun h : W => (g,h) ∈ D)
    let Z := univ \ P.biUnion NG
    ∃ (I : Finset V) (π : V → Finset V),
      let X := fun i => (π i).biUnion T
      let F := fun i => univ \ (X i).biUnion NH
      k ≤ P.card + I.card ∧ I.biUnion π = Z ∧
      (∀ i ∈ I, π i ⊆ NG i) ∧ (∀ i ∈ I, (π i).Nonempty) ∧
      (∑ i ∈ I, (X i).card) ≤ ∑ g ∈ Z, (T g).card ∧
      (∑ i ∈ I, (F i).card) ≤ ∑ g ∈ univ \ P, (T g).card) := by
  classical
  intro V W _ _ G H D hdom k hk P NG NH T Z
  let C := fun J : Finset V => ∀ g ∈ Z, ∃ i ∈ J, g ∈ NG i
  let cand := univ.filter C
  have hcand : (univ : Finset V) ∈ cand := by
    refine mem_filter.mpr ⟨mem_univ _, fun g _ => ⟨g, mem_univ _, ?_⟩⟩
    exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
  obtain ⟨I, hI, hmin⟩ := exists_min_image cand card ⟨univ, hcand⟩
  have hmin' (J : Finset V) (hJ : C J) : I.card ≤ J.card :=
    hmin J (mem_filter.mpr ⟨mem_univ _, hJ⟩)
  have hchoose (g : V) : ∃ i, g ∈ Z → i ∈ I ∧ g ∈ NG i := by
    by_cases hg : g ∈ Z
    · obtain ⟨i, hi, hgi⟩ := (mem_filter.mp hI).2 g hg
      exact ⟨i, fun _ => ⟨hi, hgi⟩⟩
    · exact ⟨g, fun h => (hg h).elim⟩
  choose f hf using hchoose
  let π : V → Finset V := fun i => Z.filter (fun g => f g = i)
  let X : V → Finset W := fun i => (π i).biUnion T
  let F : V → Finset W := fun i => univ \ (X i).biUnion NH
  have hπ : I.biUnion π = Z := by
    ext g
    constructor
    · intro hg
      obtain ⟨i, _, hgi⟩ := mem_biUnion.mp hg
      exact (mem_filter.mp hgi).1
    · intro hg
      exact mem_biUnion.mpr ⟨f g, (hf g hg).1, mem_filter.mpr ⟨hg, rfl⟩⟩
  have hsub (i : V) (_ : i ∈ I) : π i ⊆ NG i := by
    intro g hg
    obtain ⟨hg, he⟩ := mem_filter.mp hg
    exact he ▸ (hf g hg).2
  have hne (i : V) (hi : i ∈ I) : (π i).Nonempty := by
    by_contra h
    have herase : C (I.erase i) := by
      intro g hg
      refine ⟨f g, mem_erase.mpr ⟨?_, (hf g hg).1⟩, (hf g hg).2⟩
      intro he
      exact h ⟨g, mem_filter.mpr ⟨hg, he⟩⟩
    exact (card_erase_lt_of_mem hi).not_ge (hmin' _ herase)
  have hk' : k ≤ P.card + I.card := by
    refine (hk.2 ⟨P ∪ I, rfl, ?_⟩).trans (card_union_le _ _)
    intro g hg
    by_cases hp : g ∈ P.biUnion NG
    · obtain ⟨i, hi, hgi⟩ := mem_biUnion.mp hp
      exact ⟨i, mem_union_left _ hi, (mem_filter.mp hgi).2.imp Eq.symm SimpleGraph.Adj.symm⟩
    · obtain ⟨i, hi, hgi⟩ := (mem_filter.mp hI).2 g (mem_sdiff.mpr ⟨hg, hp⟩)
      exact ⟨i, mem_union_right _ hi, (mem_filter.mp hgi).2.imp Eq.symm SimpleGraph.Adj.symm⟩
  have hdis : Set.PairwiseDisjoint (↑I : Set V) π := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun g hgi hgj => hij ?_
    exact (mem_filter.mp hgi).2.symm.trans (mem_filter.mp hgj).2
  have hX : (∑ i ∈ I, (X i).card) ≤ ∑ g ∈ Z, (T g).card := by
    rw [← hπ, sum_biUnion hdis]
    exact sum_le_sum fun i _ => card_biUnion_le
  have hF (h : W) : (I.filter fun i => h ∈ F i).card ≤
      ((univ \ P).filter fun g => h ∈ T g).card := by
    let R := I.filter (fun i => h ∈ F i)
    let B := (univ \ P).filter (fun g => h ∈ T g)
    have hcover : C ((I \ R) ∪ B) := by
      intro g hg
      obtain ⟨i, hi, hgi⟩ := mem_biUnion.mp (hπ.symm ▸ hg)
      by_cases hr : i ∈ R
      · obtain ⟨⟨a,b⟩, hab, he⟩ := hdom (g,h)
        have hb (ha : a = g) (hb : b = h ∨ H.Adj b h) : False := by
          subst a
          have hXg : b ∈ X i := mem_biUnion.mpr
            ⟨g, hgi, mem_filter.mpr ⟨mem_univ _, hab⟩⟩
          have hXh : h ∈ (X i).biUnion NH := mem_biUnion.mpr
            ⟨b, hXg, mem_filter.mpr ⟨mem_univ _, hb.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
          exact (mem_sdiff.mp (mem_filter.mp hr).2).2 hXh
        rcases he with he | he
        · exact (hb (congrArg Prod.fst he) (Or.inl (congrArg Prod.snd he))).elim
        rcases SimpleGraph.boxProd_adj.mp he with ⟨ha, heq⟩ | ⟨hb', heq⟩
        · change b = h at heq
          subst b
          have hnga : g ∈ NG a :=
            mem_filter.mpr ⟨mem_univ _, Or.inr ha.symm⟩
          have haP : a ∉ P := fun hap =>
            (mem_sdiff.mp hg).2 (mem_biUnion.mpr ⟨a, hap, hnga⟩)
          exact ⟨a, mem_union_right _ (mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨mem_univ _, haP⟩, mem_filter.mpr ⟨mem_univ _, hab⟩⟩), hnga⟩
        · exact (hb heq (Or.inr hb')).elim
      · exact ⟨i, mem_union_left _ (mem_sdiff.mpr ⟨hi, hr⟩), hsub i hi hgi⟩
    have hcard := (hmin' _ hcover).trans (card_union_le (I \ R) B)
    have hsplit := card_sdiff_add_card_eq_card (show R ⊆ I from filter_subset _ _)
    change R.card ≤ B.card
    omega
  have hsumF : (∑ i ∈ I, (F i).card) ≤ ∑ g ∈ univ \ P, (T g).card := by
    have hF' (i : V) : F i = univ.filter (fun h => h ∈ F i) := by ext; simp
    have hT' (g : V) : T g = univ.filter (fun h => h ∈ T g) := by ext; simp
    calc
      (∑ i ∈ I, (F i).card) = ∑ h : W, (I.filter fun i => h ∈ F i).card := by
        simpa only [← hF'] using sum_filter_cards I (univ : Finset W) (fun i h => h ∈ F i)
      _ ≤ ∑ h : W, ((univ \ P).filter fun g => h ∈ T g).card := sum_le_sum fun h _ => hF h
      _ = ∑ g ∈ univ \ P, (T g).card := by
        simpa only [← hT'] using (sum_filter_cards (univ \ P) (univ : Finset W)
          (fun g h => h ∈ T g)).symm
  exact ⟨I, π, hk', hπ, hsub, hne, hX, hsumF⟩

end LimitedRows
