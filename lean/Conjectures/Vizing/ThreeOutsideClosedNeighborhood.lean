import Mathlib

open Finset

/- An independent proof of the packing-deficit-one argument
   (Hartnell and Rall, Vizing's conjecture and the one-half argument, 1995).
   We only assign one horizontal token at each chosen missed row.
   Selection by an independent set ensures a neighboring assigned token
   forces the projected vertex at the current row to be the center. -/
namespace PackingDeficitOne

variable {V W : Type}

private def covers (G : SimpleGraph V) (x y : V) := x = y ∨ G.Adj x y

private def dom (G : SimpleGraph V) (S : Finset V) :=
  ∀ y : V, ∃ x ∈ S, covers G x y

private lemma along {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    (hd : dom (G.boxProd H) D) (x : V) (y : W) :
    (∃ v, (v,y) ∈ D ∧ covers G v x) ∨ (∃ t, (x,t) ∈ D ∧ H.Adj t y) := by
  obtain ⟨⟨v,t⟩,hv,h⟩ := hd (x,y)
  simp only [covers,Prod.mk.injEq,SimpleGraph.boxProd_adj] at h
  rcases h with ⟨rfl,rfl⟩|⟨ha,rfl⟩|⟨ha,rfl⟩
  · exact Or.inl ⟨_,hv,Or.inl rfl⟩
  · exact Or.inl ⟨_,hv,Or.inr ha⟩
  · exact Or.inr ⟨_,hv,ha⟩

private lemma independent [Fintype W] (H : SimpleGraph W) (M : W → Prop) :
    ∃ S : Finset W,
      (∀ t ∈ S, M t) ∧ (∀ t ∈ S, ∀ y ∈ S, ¬H.Adj t y) ∧
      ∀ y, M y → ∃ t ∈ S, covers H t y := by
  classical
  let good (S : Finset W) := (∀ t ∈ S, M t) ∧ (∀ t ∈ S, ∀ y ∈ S, ¬H.Adj t y)
  have hne : (univ.filter good).Nonempty := ⟨∅,by simp [good]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ card hne
  have h := (mem_filter.mp hS).2
  refine ⟨S,h.1,h.2,?_⟩
  intro y hy
  by_contra hh
  have no (t) (ht : t ∈ S) : ¬H.Adj t y := fun ha => hh ⟨t,ht,Or.inr ha⟩
  have hn : y ∉ S := fun ht => hh ⟨y,ht,Or.inl rfl⟩
  have hi : good (insert y S) := by
    constructor
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact hy
      · exact h.1 _ ht
    · intro t ht z hz
      rcases mem_insert.mp ht with he|htS
      · subst t
        rcases mem_insert.mp hz with he|hzS
        · subst z
          exact H.loopless.irrefl _
        · exact fun ha => no _ hzS ha.symm
      · rcases mem_insert.mp hz with he|hzS
        · subst z
          exact no _ htS
        · exact h.2 _ htS _ hzS
  have hle := hmax (insert y S) (mem_filter.mpr ⟨mem_univ _,hi⟩)
  rw [card_insert_of_notMem hn] at hle
  omega

private lemma select [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} (hd : dom (G.boxProd H) D) (i : V) :
    ∃ f : W → V, (∀ y, covers G (f y) i) ∧
      (∀ y, ∃ t, (f t,t) ∈ D ∧ covers H t y) ∧
      ∀ t y, (f t,t) ∈ D → H.Adj t y → f y = i := by
  classical
  let M := fun y => ¬ ∃ t, (i,t) ∈ D ∧ covers H t y
  obtain ⟨S,sub,ind,cov⟩ := independent H M
  have choice (t : W) : ∃ v, covers G v i ∧
      (t ∈ S → (v,t) ∈ D) ∧ (t ∉ S → v = i) := by
    by_cases ht : t ∈ S
    · have hm := sub t ht
      rcases along hd i t with ⟨v,hv,ha⟩|⟨u,hu,ha⟩
      · exact ⟨v,ha,fun _ => hv,fun h => (h ht).elim⟩
      · exact (hm ⟨u,hu,Or.inr ha⟩).elim
    · exact ⟨i,Or.inl rfl,fun h => (ht h).elim,fun _ => rfl⟩
  choose f hf using choice
  refine ⟨f,fun y => (hf y).1,?_,?_⟩
  · intro y
    by_cases hm : M y
    · obtain ⟨t,ht,ha⟩ := cov y hm
      exact ⟨t,(hf t).2.1 ht,ha⟩
    · obtain ⟨t,ht,ha⟩ := not_not.mp hm
      have hs : t ∉ S := fun h => sub t h ⟨t,ht,Or.inl rfl⟩
      exact ⟨t,by rw [(hf t).2.2 hs]; exact ht,ha⟩
  · intro t y hty ha
    apply (hf y).2.2
    intro hy
    have ht : t ∉ S := fun h => ind t h y hy ha
    rw [(hf t).2.2 ht] at hty
    exact sub y hy ⟨t,hty,Or.inr ha⟩

set_option maxHeartbeats 1000000 in
private lemma deficit [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (P : Finset V)
    (pack : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ v, covers G v i → ¬ covers G v j)
    (low : ∀ S : Finset V, S.card ≤ P.card → ¬ dom G S)
    (h : ℕ) (hh : ∀ S : Finset W, dom H S → h ≤ S.card)
    (D : Finset (V × W)) (hd : dom (G.boxProd H) D) :
    (P.card+1)*h ≤ D.card := by
  classical
  choose f hf using select hd
  let A (i : V) := D.filter fun z => f i z.2 = z.1
  let B := P.biUnion A
  have hB : B ⊆ D := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hi).1
  have disj : (P : Set V).PairwiseDisjoint A := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro z hzi hzj
    have ei := (mem_filter.mp hzi).2
    have ej := (mem_filter.mp hzj).2
    have ti := (hf i).1 z.2
    have tj := (hf j).1 z.2
    rw [ei] at ti
    rw [ej] at tj
    exact pack i hi j hj hne z.1 ti tj
  have large : P.card*h ≤ B.card := by
    unfold B
    rw [card_biUnion disj]
    calc
      _ = ∑ _i ∈ P, h := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        refine (hh ((A i).image Prod.snd) ?_).trans card_image_le
        intro y
        obtain ⟨t,ht,ha⟩ := (hf i).2.1 y
        exact ⟨t,mem_image.mpr ⟨(f i t,t),mem_filter.mpr ⟨ht,rfl⟩,rfl⟩,ha⟩
  have last : h ≤ (D \ B).card := by
    refine (hh ((D \ B).image Prod.snd) ?_).trans card_image_le
    intro y
    by_contra hy
    have near (v : V) (t : W) (ht : (v,t) ∈ D) (ha : covers H t y) :
        ∃ i ∈ P, f i t = v := by
      have hmem : (v,t) ∈ B := by
        by_contra hn
        exact hy ⟨t,mem_image.mpr ⟨(v,t),mem_sdiff.mpr ⟨ht,hn⟩,rfl⟩,ha⟩
      obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hmem
      exact ⟨i,hi,(mem_filter.mp hz).2⟩
    apply low (P.image fun i => f i y) card_image_le
    intro x
    rcases along hd x y with ⟨v,hv,ha⟩|⟨t,ht,ha⟩
    · obtain ⟨i,hi,he⟩ := near v y hv (Or.inl rfl)
      exact ⟨v,mem_image.mpr ⟨i,hi,he⟩,ha⟩
    · obtain ⟨i,hi,he⟩ := near x t ht (Or.inr ha)
      have hyi := (hf i).2.2 t y (by rw [he]; exact ht) ha
      have hi' := (hf i).1 t
      rw [he] at hi'
      refine ⟨i,mem_image.mpr ⟨i,hi,hyi⟩,?_⟩
      exact hi'.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
  have ht := card_sdiff_add_card_eq_card hB
  rw [Nat.add_mul,one_mul]
  omega

end PackingDeficitOne

open PackingDeficitOne

set_option maxHeartbeats 900000 in
theorem Conjectures.Vizing.ThreeOutsideClosedNeighborhood : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let dom := fun {A : Type} [Fintype A] (F : SimpleGraph A) (S : Finset A) =>
      ∀ x : A, ∃ y ∈ S, y = x ∨ F.Adj y x
    let mn := fun {A : Type} [Fintype A] (F : SimpleGraph A) (k : ℕ) =>
      IsLeast {n : ℕ | ∃ S : Finset A, S.card = n ∧ dom F S} k
    mn G 4 →
    (∃ a : V, (Finset.univ.filter fun x => x ≠ a ∧ ¬ G.Adj a x).card = 3) →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ), mn H h →
    ∀ D : Finset (V × W), dom (G.boxProd H) D → 4 * h ≤ D.card) := by
  classical
  intro V _ G dom mn hG he W _ H h hH D hD
  obtain ⟨a,ha⟩ := he
  let P := univ.filter fun x => x ≠ a ∧ ¬ G.Adj a x
  have hc : P.card = 3 := ha
  have low : ∀ S : Finset V, S.card ≤ P.card → ¬ dom G S := by
    intro S hs hdom
    have hw : 4 ≤ S.card := hG.2 (show S.card ∈ {n | ∃ T : Finset V,
      T.card = n ∧ dom G T} from ⟨S,rfl,hdom⟩)
    omega
  have hp : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ v, covers G v i → ¬ covers G v j := by
    intro i hi j hj hij v hvi hvj
    let S := (P.erase i).erase j
    have hs : S.card = 1 := by
      unfold S
      rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),card_erase_of_mem hi,hc]
    apply low (insert a (insert v S))
    · have h1 := card_insert_le a (insert v S)
      have h2 := card_insert_le v S
      omega
    intro x
    by_cases hx : x ∈ P
    · by_cases he : x = i
      · subst x
        exact ⟨v,by simp,hvi⟩
      by_cases he' : x = j
      · subst x
        exact ⟨v,by simp,hvj⟩
      have hx' : x ∈ S := mem_erase.mpr ⟨he',mem_erase.mpr ⟨he,hx⟩⟩
      exact ⟨x,by simp [hx'],Or.inl rfl⟩
    · refine ⟨a,by simp,?_⟩
      by_cases hxa : x = a
      · exact Or.inl hxa.symm
      exact Or.inr (Classical.byContradiction fun hh => hx (mem_filter.mpr ⟨mem_univ _,hxa,hh⟩))
  have hh : ∀ S : Finset W, dom H S → h ≤ S.card := by
    intro S hd
    exact hH.2 (show S.card ∈ {n | ∃ T : Finset W, T.card = n ∧ dom H T} from ⟨S,rfl,hd⟩)
  have ht := deficit G H P hp low h hh D hD
  rw [hc] at ht
  exact ht

