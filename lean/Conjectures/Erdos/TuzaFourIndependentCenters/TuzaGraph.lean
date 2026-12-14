import Mathlib

namespace Four

open Finset

variable {V : Type} [DecidableEq V]

private theorem pairIn {t : Finset V} {u j : V} (hu : u ∈ t) (hj : j ∈ t) :
    ({u,j} : Finset V) ⊆ t := by
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact hu
  · exact (mem_singleton.mp h).symm ▸ hj

private theorem spoke {E : Finset (Finset V)} {t : Finset V} {u j : V}
    (ht : t.powersetCard 2 ⊆ E) (hu : u ∈ t) (hj : j ∈ t) (hne : u ≠ j) :
    ({u,j} : Finset V) ∈ E := by
  apply ht
  exact mem_powersetCard.mpr ⟨pairIn hu hj, card_pair hne⟩

private theorem fill {E : Finset (Finset V)} {e : Finset V} {j : V}
    (he : e ∈ E) (h2 : e.card = 2) (hl : ∀ u ∈ e, ({u,j} : Finset V) ∈ E) :
    (insert j e).powersetCard 2 ⊆ E := by
  intro z hz
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hz
  by_cases hj : j ∈ z
  · obtain ⟨u, hu⟩ := card_eq_one.mp (show (z.erase j).card = 1 by
      rw [card_erase_of_mem hj, card])
    have hm : u ∈ z.erase j := by simp [hu]
    obtain ⟨hne, mem⟩ := mem_erase.mp hm
    have hzu : z = {u,j} := by rw [← insert_erase hj, hu, pair_comm]
    exact hzu.symm ▸ hl u ((mem_insert.mp (sub mem)).resolve_left hne)
  · have hze : z ⊆ e := fun x hx =>
      (mem_insert.mp (sub hx)).resolve_left (fun h => hj (h ▸ hx))
    rwa [eq_of_subset_of_card_le hze (by omega)]

private theorem outside {X e : Finset V} (j : ↥X) (h : Disjoint e X) :
    insert j.val e \ X = e := by
  ext u
  constructor
  · intro hu
    obtain ⟨hm, hx⟩ := mem_sdiff.mp hu
    exact (mem_insert.mp hm).resolve_left fun he => hx (he.symm ▸ j.property)
  · intro hu
    exact mem_sdiff.mpr ⟨mem_insert_of_mem hu, disjoint_left.mp h hu⟩

theorem graph (core : ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Nonempty C] (E : Finset (Finset V)) (L : V → Finset C),
    Fintype.card C ≤ 4 → (∀ e ∈ E, e.card = 2) →
    ∃ (P Y : Finset (Finset V)) (B : Finset (V × C)) (p : Finset V → C),
      P ⊆ E ∧ (∀ e ∈ P, ∀ u ∈ e, p e ∈ L u) ∧
      (∀ e ∈ P, ∀ f ∈ P, ∀ u ∈ e, u ∈ f → p e = p f → e = f) ∧
      (∀ e ∈ E, ∀ j : C, (∀ u ∈ e, j ∈ L u) → e ∈ Y ∨ ∃ u ∈ e, (u,j) ∈ B) ∧
      B.card + Y.card ≤ 2 * P.card) : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (X : Finset V),
    let T := ((Finset.univ : Finset V).powersetCard 3).filter
      (fun t => t.powersetCard 2 ⊆ E)
    (∀ e ∈ E, e.card = 2) →
    X.card ≤ 4 →
    (∀ e ∈ E, ¬ e ⊆ X) →
    (∀ t ∈ T, (t ∩ X).Nonempty) →
    ∃ (P : Finset (Finset V)) (B : Finset (Finset V)),
      P ⊆ T ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B ⊆ E ∧ (∀ t ∈ T, ∃ e ∈ B, e ⊆ t) ∧
      B.card ≤ 2 * P.card) := by
  classical
  intro V _ _ E X T hE hX hind hit
  by_cases hn : X.Nonempty
  swap
  · refine ⟨∅, ∅, empty_subset _, ?_, empty_subset _, ?_, by simp⟩
    · simp
    · intro t ht
      obtain ⟨u, hu⟩ := hit t ht
      exact (hn ⟨u,(mem_inter.mp hu).2⟩).elim
  have : Nonempty ↥X := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  let F := E.filter (fun e => Disjoint e X)
  let L (u : V) := (univ : Finset ↥X).filter fun j => ({u,j.val} : Finset V) ∈ E
  have hF (e : Finset V) (he : e ∈ F) : e.card = 2 := hE e (mem_filter.mp he).1
  obtain ⟨P,Y,B,p,hp,hL,hgood,hcover,hcost⟩ := core F L (by simpa using hX) hF
  let g (e : Finset V) := insert (p e).val e
  let b (z : V × ↥X) : Finset V := {z.1,z.2.val}
  have hx (e : Finset V) (he : e ∈ P) : Disjoint e X := (mem_filter.mp (hp he)).2
  have recov (e : Finset V) (he : e ∈ P) : g e \ X = e := outside (p e) (hx e he)
  have hcard : (P.image g).card = P.card := by
    apply card_image_iff.mpr
    intro e he f hf h
    exact (recov e he).symm.trans ((congrArg (fun t => t \ X) h).trans (recov f hf))
  refine ⟨P.image g, (B.image b ∪ Y) ∩ E, ?_, ?_, inter_subset_right, ?_, ?_⟩
  · intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    have hne : (p e).val ∉ e := fun h => disjoint_left.mp (hx e he) h (p e).property
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · unfold g
      rw [card_insert_of_notMem hne, hF e (hp he)]
    · exact fill (mem_filter.mp (hp he)).1 (hF e (hp he))
        (fun u hu => (mem_filter.mp (hL e he u hu)).2)
  · intro t ht s hs hne
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hs
    by_cases h : p e = p f
    · have hs' : g e ∩ g f ⊆ {(p e).val} := by
        intro u hu
        obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
        by_contra hbad
        have h1 := (mem_insert.mp hu₁).resolve_left (mt mem_singleton.mpr hbad)
        unfold g at hu₂
        rw [← h] at hu₂
        have h2 := (mem_insert.mp hu₂).resolve_left (mt mem_singleton.mpr hbad)
        exact hne (congrArg g (hgood e he f hf u h1 h2 h))
      exact (card_le_card hs').trans (by simp)
    · have hs' : g e ∩ g f ⊆ e ∩ f := by
        intro u hu
        obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
        have no : u ∉ X := by
          intro hux
          have x1 := (mem_insert.mp hu₁).resolve_right fun h1 => disjoint_left.mp (hx e he) h1 hux
          have x2 := (mem_insert.mp hu₂).resolve_right fun h2 => disjoint_left.mp (hx f hf) h2 hux
          exact h (Subtype.ext (x1.symm.trans x2))
        exact mem_inter.mpr ⟨(recov e he) ▸ mem_sdiff.mpr ⟨hu₁,no⟩,
          (recov f hf) ▸ mem_sdiff.mpr ⟨hu₂,no⟩⟩
      refine (card_le_card hs').trans ?_
      by_contra! hgt
      have ef : e ∩ f = e := eq_of_subset_of_card_le inter_subset_left
        (by rw [hF e (hp he)]; omega)
      have fe : e ∩ f = f := eq_of_subset_of_card_le inter_subset_right
        (by rw [hF f (hp hf)]; omega)
      exact hne (congrArg g (ef.symm.trans fe))
  · intro t ht
    obtain ⟨j,hj⟩ := hit t ht
    obtain ⟨hjt,hjx⟩ := mem_inter.mp hj
    obtain ⟨ht3,hsub⟩ := mem_filter.mp ht
    have het : t.erase j ∈ E := hsub (mem_powersetCard.mpr
      ⟨erase_subset _ _, by rw [card_erase_of_mem hjt, (mem_powersetCard.mp ht3).2]⟩)
    have hjedge (u : V) (hu : u ∈ t.erase j) : ({u,j} : Finset V) ∈ E :=
      spoke hsub (mem_erase.mp hu).2 hjt (mem_erase.mp hu).1
    have hf : t.erase j ∈ F := by
      refine mem_filter.mpr ⟨het,disjoint_left.mpr ?_⟩
      intro u hu hux
      exact hind _ (hjedge u hu) (pairIn hux hjx)
    rcases hcover _ hf ⟨j,hjx⟩ (fun u hu => mem_filter.mpr ⟨mem_univ _, hjedge u hu⟩) with hy|hb
    · exact ⟨_, mem_inter.mpr ⟨mem_union.mpr (.inr hy),het⟩, erase_subset _ _⟩
    · obtain ⟨u,hu,hub⟩ := hb
      exact ⟨{u,j},mem_inter.mpr ⟨mem_union.mpr (.inl (mem_image.mpr ⟨_,hub,rfl⟩)),hjedge u hu⟩,
        pairIn (mem_erase.mp hu).2 hjt⟩
  · rw [hcard]
    exact (card_le_card inter_subset_left).trans
      ((card_union_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans hcost))

end Four
