import Mathlib

theorem Conjectures.ListEdgeColouring.PerfectOrdinaryClasses : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Ord : SetE → ℕ → Color → Prop := fun S k c => Proper S c ∧ (S.image c).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    (Loop → ∀ S k, Reg S k → ∀ c, Ord S k c → ∀ a ∈ S.image c, (∀ e ∈ S, ∀ u ∈ ends e, ∃! f, f ∈ Class S c a ∧ u ∈ ends f) ∧ 2*(Class S c a).card = (S.biUnion (fun e => (ends e).toFinset)).card)) := by
  classical
  intro V E _ ends SetE Color Loop Adj Proper Class Ord Star Par Full Reg hl S k hr c ho a ha
  obtain ⟨hp, hk⟩ := ho
  have inj (u : V) : Set.InjOn c (↑(Star S u) : Set E) := by
    intro i hi j hj hij
    obtain ⟨hiS, hiu⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjS, hju⟩ := Finset.mem_filter.mp hj
    by_contra ne
    exact hp i hiS j hjS ⟨ne, u, hiu, hju⟩ hij
  have cover (e : E) (he : e ∈ S) (u : V) (hu : u ∈ ends e) :
      ∃! f, f ∈ Class S c a ∧ u ∈ ends f := by
    have hi : (Star S u).image c = S.image c := by
      apply Finset.eq_of_subset_of_card_le (Finset.image_subset_image (Finset.filter_subset _ _))
      rw [Finset.card_image_of_injOn (inj u), (hr e he).2 u hu, hk]
    obtain ⟨f, hf, hfa⟩ := Finset.mem_image.mp (hi.symm ▸ ha : a ∈ (Star S u).image c)
    obtain ⟨hfS, hfu⟩ := Finset.mem_filter.mp hf
    refine ⟨f, ⟨Finset.mem_filter.mpr ⟨hfS, hfa⟩, hfu⟩, ?_⟩
    rintro g ⟨hg, hgu⟩
    obtain ⟨hgS, hga⟩ := Finset.mem_filter.mp hg
    exact inj u (Finset.mem_filter.mpr ⟨hgS, hgu⟩) hf (hga.trans hfa.symm)
  refine ⟨cover, ?_⟩
  have dis : (↑(Class S c a) : Set E).PairwiseDisjoint (fun e => (ends e).toFinset) := by
    intro e he f hf hne
    obtain ⟨heS, hea⟩ := Finset.mem_filter.mp he
    obtain ⟨hfS, hfa⟩ := Finset.mem_filter.mp hf
    apply Finset.disjoint_left.mpr
    intro u hue huf
    exact hp e heS f hfS ⟨hne, u, Sym2.mem_toFinset.mp hue, Sym2.mem_toFinset.mp huf⟩
      (hea.trans hfa.symm)
  have union : S.biUnion (fun e => (ends e).toFinset) =
      (Class S c a).biUnion (fun e => (ends e).toFinset) := by
    ext u
    rw [Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨e, he, hu⟩
      obtain ⟨f, ⟨hf, hfu⟩, _⟩ := cover e he u (Sym2.mem_toFinset.mp hu)
      exact ⟨f, hf, Sym2.mem_toFinset.mpr hfu⟩
    · rintro ⟨e, he, hu⟩
      exact ⟨e, (Finset.mem_filter.mp he).1, hu⟩
  rw [union, Finset.card_biUnion dis]
  simp [fun e => Sym2.card_toFinset_of_not_isDiag (ends e) (hl e), mul_comm]
