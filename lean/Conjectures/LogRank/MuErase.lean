import Mathlib


theorem Conjectures.LogRank.MuErase : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)),
    ∀ (k : ℕ) (f : Fin k → V), LinearIndependent ℝ f →
    ∃ T : Finset (Fin n), T ⊆ B ∧
    B.card ≤ T.card + ∑ i, (B.filter (fun j => (f i).val j ≠ 0)).card ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun v : V => fun j : ↥T => v.val j.val))) + k ≤ Module.finrank ℝ V) := by
  classical
  intro n V B k f hf
  let S := fun i : Fin k => B.filter (fun j => (f i).val j ≠ 0)
  let U := Finset.univ.biUnion S
  let T := B \ U
  refine ⟨T, Finset.sdiff_subset, Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left (Finset.card_biUnion_le (s := Finset.univ) (t := S)) _), ?_⟩
  let L : V →ₗ[ℝ] (↥T → ℝ) :=
    { toFun := fun v j => v.val j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hker (i : Fin k) : f i ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    ext j
    change (f i).val j.val = 0
    by_contra h
    have hj := Finset.mem_sdiff.mp j.property
    exact hj.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hj.1, h⟩⟩)
  let g : Fin k → LinearMap.ker L := fun i => ⟨f i, hker i⟩
  have hg : LinearIndependent ℝ g := LinearIndependent.of_comp (LinearMap.ker L).subtype hf
  have hd : k ≤ Module.finrank ℝ (LinearMap.ker L) := by
    simpa only [Fintype.card_fin] using hg.fintype_card_le_finrank
  change Module.finrank ℝ (Submodule.span ℝ (↑(LinearMap.range L) : Set (↥T → ℝ))) + k ≤ _
  rw [Submodule.span_eq, ← L.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left hd _
