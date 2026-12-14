import Mathlib

theorem Conjectures.Goldbach.OaiDec12C14SpanDlog : (by
  classical
  exact
    ∀ (k : Type) {K : Type} [Field k] [Field K] [Algebra k K],
    let D := fun x : K => x⁻¹ • KaehlerDifferential.D k K x
    Submodule.span K (Set.range (D)) = ⊤) := by
  intro k K _ _ _ D
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation k K]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  by_cases hx : x = 0
  · simp [hx]
  have h : D x ∈ Submodule.span K (Set.range D) := Submodule.subset_span ⟨x,rfl⟩
  have e := (Submodule.span K (Set.range D)).smul_mem x h
  change KaehlerDifferential.D k K x ∈ Submodule.span K (Set.range D)
  simpa only [D,smul_inv_smul₀ hx] using e
