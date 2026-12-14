import Mathlib

theorem Conjectures.Erdos.Ms19GeneratedField : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (m : ℕ) (t : Fin m → K), (∀ i, t i ≠ 0 ∧ t i ≠ 1) →
    let F := IntermediateField.adjoin ℚ (Set.range t)
    ∃ u : Fin m → F, (∀ i, (u i : K) = t i) ∧ (∀ i, u i ≠ 0 ∧ u i ≠ 1) ∧
      IntermediateField.adjoin ℚ (Set.range u) = ⊤ ∧ Module.finrank ℚ F ≤ Module.finrank ℚ K ∧
      (∀ P : MvPolynomial (Fin m) ℚ, (MvPolynomial.aeval u P : K) = MvPolynomial.aeval t P)) := by
  classical
  intro K _ _ m t ht F
  let u : Fin m → F := fun i => ⟨t i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  refine ⟨u,fun i => rfl,?_,?_,?_,?_⟩
  · intro i
    exact ⟨fun h => (ht i).1 (congrArg F.val h), fun h => (ht i).2 (congrArg F.val h)⟩
  · apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    change F = IntermediateField.map F.val ⊤
    ext x
    constructor
    · intro h
      exact ⟨⟨x,h⟩,by simp,rfl⟩
    · rintro ⟨z,_,rfl⟩
      exact z.property
  · exact LinearMap.finrank_le_finrank_of_injective (f := F.val.toLinearMap) F.val.injective
  · intro P
    have h : F.val.comp (MvPolynomial.aeval u) = MvPolynomial.aeval t := by
      ext i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      rfl
    exact DFunLike.congr_fun h P
