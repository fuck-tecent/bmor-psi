import Conjectures.Vizing.PackingPairingCompletion

namespace CleanRow

open scoped Classical

theorem pair_cover {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ B R : Finset V, R ⊆ S ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y →
        ¬ ∃ z : V, (z = x ∨ G.Adj z x) ∧ (z = y ∨ G.Adj z y)) ∧
      (∀ x ∈ S, ∃ y ∈ B, y = x ∨ G.Adj y x) ∧
      2 * B.card ≤ S.card + R.card := by
  let covers (B : Finset V) := ∀ x ∈ S, ∃ y ∈ B, y = x ∨ G.Adj y x
  let packing (R : Finset V) := ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
    ¬ ∃ z : V, (z = x ∨ G.Adj z x) ∧ (z = y ∨ G.Adj z y)
  let coverSets := (Finset.univ : Finset (Finset V)).filter covers
  let packSets := S.powerset.filter packing
  have hcoverSets : coverSets.Nonempty := by
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩⟩
    intro x hx
    exact ⟨x, hx, Or.inl rfl⟩
  have hpackSets : packSets.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), ?_⟩⟩
    intro x hx
    exact (Finset.notMem_empty x hx).elim
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image coverSets Finset.card hcoverSets
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image packSets Finset.card hpackSets
  have hBcovers : covers B := (Finset.mem_filter.mp hB).2
  have hRsubset : R ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
  have hRpacking : packing R := (Finset.mem_filter.mp hR).2
  have hleast : IsLeast {k : ℕ | ∃ C : Finset V, C.card = k ∧ covers C} B.card := by
    refine ⟨⟨B, rfl, hBcovers⟩, ?_⟩
    rintro k ⟨C, rfl, hC⟩
    exact hmin C (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)
  have hgreatest : IsGreatest
      {k : ℕ | ∃ P : Finset V, P ⊆ S ∧ P.card = k ∧ packing P} R.card := by
    refine ⟨⟨R, hRsubset, rfl, hRpacking⟩, ?_⟩
    rintro k ⟨P, hPsubset, rfl, hP⟩
    exact hmax P (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hPsubset, hP⟩)
  exact ⟨B, R, hRsubset, hRpacking, hBcovers,
    (Conjectures.Vizing.PackingPairingCompletion V G).1 S B.card R.card hleast hgreatest⟩

end CleanRow
