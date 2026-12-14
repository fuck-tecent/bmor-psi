import Conjectures.Vizing.CleanRowPackingSelection.Independent
import Conjectures.Vizing.CleanRowPackingSelection.Pair

namespace CleanRow

/-- Outside the first column, cover the non-isolated vertices for half their
number. Pair the remaining uncovered vertices within the ambient graph. -/
theorem select_rows {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : ∀ B : Finset V, (∀ x : V, ∃ y ∈ B, y = x ∨ G.Adj y x) → k ≤ B.card)
    (A C U : Finset V)
    (ha : A ⊆ C) (hu : U ⊆ C)
    (hmiss : ∀ x ∈ U, ∀ y ∈ A, ¬ (x = y ∨ G.Adj x y))
    (hc : ∀ x : V, x ∉ U → ∃ y ∈ A, y = x ∨ G.Adj y x) :
    ∃ R : Finset V, R ⊆ U ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ ∃ z : V, (z = x ∨ G.Adj z x) ∧ (z = y ∨ G.Adj z y)) ∧
      2 * k ≤ A.card + C.card + R.card ∧ (∀ x ∈ R, ∀ y ∈ C, ¬G.Adj x y) := by
  classical
  let Y := C \ A
  let M := Y.filter (fun x => ∃ y ∈ Y, G.Adj x y)
  have uY : U ⊆ Y :=
    fun x hx => Finset.mem_sdiff.mpr ⟨hu hx, fun hx' => hmiss x hx x hx' (Or.inl rfl)⟩
  have edge : ∀ x ∈ M, ∃ y ∈ M, G.Adj x y := by
    intro x hx
    obtain ⟨hxY, y, hyY, hxy⟩ := Finset.mem_filter.mp hx
    exact ⟨y, Finset.mem_filter.mpr ⟨hyY, x, hxY, hxy.symm⟩, hxy⟩
  obtain ⟨B, hB, bndB⟩ := half_cover G M edge
  obtain ⟨P, R, hR, hpack, hP, bndP⟩ := pair_cover G (U \ M)
  have sub : R ⊆ U := fun _ hx => (Finset.mem_sdiff.mp (hR hx)).1
  refine ⟨R, sub, hpack, ?_, ?_⟩
  · have lower := hk (A ∪ B ∪ P) (by
      intro x
      by_cases h : x ∈ U
      · by_cases hm : x ∈ M
        · obtain ⟨y, hy, he⟩ := hB x hm
          exact ⟨y, Finset.mem_union_left _ (Finset.mem_union_right _ hy), he⟩
        obtain ⟨y, hy, he⟩ := hP x (Finset.mem_sdiff.mpr ⟨h, hm⟩)
        exact ⟨y, Finset.mem_union_right _ hy, he⟩
      obtain ⟨y, hy, he⟩ := hc x h
      exact ⟨y, Finset.mem_union_left _ (Finset.mem_union_left _ hy), he⟩)
    have h1 := Finset.card_union_le (A ∪ B) P
    have h2 := Finset.card_union_le A B
    have h3 : (U \ M).card ≤ (Y \ M).card :=
      Finset.card_le_card fun x hx =>
        Finset.mem_sdiff.mpr ⟨uY (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    have h4 := Finset.card_sdiff_add_card_eq_card (show M ⊆ Y from Finset.filter_subset _ _)
    have h5 : Y.card + A.card = C.card := Finset.card_sdiff_add_card_eq_card ha
    omega
  · intro x hx y hy adj
    by_cases hay : y ∈ A
    · exact hmiss x (sub hx) y hay (Or.inr adj)
    exact (Finset.mem_sdiff.mp (hR hx)).2 (Finset.mem_filter.mpr
      ⟨uY (sub hx), y, Finset.mem_sdiff.mpr ⟨hy, hay⟩, adj⟩)

end CleanRow
