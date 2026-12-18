import Conjectures.Cuts.Refute51e789b66bb0bdd5e8c73888.Part2

open Polynomial Module
open scoped InnerProductSpace

section ISP_Bridge
noncomputable instance OMA.ulInner : Inner ℂ (ULift IspMinimal.ℓ2) :=
  ⟨fun x y => inner ℂ x.down y.down⟩

noncomputable instance OMA.ulIPS : InnerProductSpace ℂ (ULift IspMinimal.ℓ2) :=
  { add_left := fun x y z => inner_add_left (𝕜 := ℂ) x.down y.down z.down
    norm_sq_eq_re_inner := fun x => norm_sq_eq_re_inner (𝕜 := ℂ) x.down
    conj_inner_symm := fun x y => inner_conj_symm (𝕜 := ℂ) x.down y.down
    smul_left := fun x y r => inner_smul_left (𝕜 := ℂ) x.down y.down r }

theorem OMA.ul_sep (hs : TopologicalSpace.SeparableSpace IspMinimal.ℓ2) : TopologicalSpace.SeparableSpace (ULift IspMinimal.ℓ2) := by
  have : Function.Surjective (ULift.up : IspMinimal.ℓ2 → ULift IspMinimal.ℓ2) := fun x => ⟨x.down, rfl⟩
  exact (this.denseRange).separableSpace continuous_uliftUp
end ISP_Bridge

open IspMinimal in
theorem Conjectures.Cuts.Refute51e789b66bb0bdd5e8c73888 : ¬ (by
  classical
  exact
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] [CompleteSpace H],
     2 ≤ Module.rank ℂ H → ∀ T : H →L[ℂ] H, ∃ S : Submodule ℂ H, S ≠ ⊥ ∧ S ≠ ⊤ ∧ IsClosed (S : Set H) ∧ S.map T.toLinearMap ≤ S) := by
  intro h
  obtain ⟨T, hT⟩ := exists_no_invariant_subspace
  let T' : ULift ℓ2 →L[ℂ] ULift ℓ2 :=
    { toFun := fun x => ULift.up (T x.down)
      map_add' := fun x y => by ext1; simp
      map_smul' := fun r x => by ext1; simp
      cont := continuous_uliftUp.comp (T.continuous.comp continuous_uliftDown) }
  have hrank : 2 ≤ Module.rank ℂ (ULift ℓ2) := by
    have h1 : ¬ Module.rank ℂ (ULift ℓ2) < Cardinal.aleph0 := by
      rw [Module.rank_lt_aleph0_iff]
      intro hf
      exact ℓ2_not_finiteDimensional (Module.Finite.of_surjective
        (ULift.moduleEquiv (R := ℂ) (M := ℓ2)).toLinearMap (ULift.moduleEquiv (R := ℂ) (M := ℓ2)).surjective)
    have h2 : Cardinal.aleph0 ≤ Module.rank ℂ (ULift ℓ2) := not_lt.mp h1
    exact le_trans (by exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := 2)).le) h2
  obtain ⟨M, hbot, htop, hcl, hinv⟩ := @h (ULift ℓ2) _ _ (OMA.ul_sep ℓ2_separable) _ hrank T'
  let M0 : Submodule ℂ ℓ2 := M.comap (ULift.moduleEquiv (R := ℂ) (M := ℓ2)).symm.toLinearMap
  have hmem : ∀ x : ℓ2, x ∈ M0 ↔ ULift.up x ∈ M := fun x => Iff.rfl
  have hcl0 : IsClosed (M0 : Set ℓ2) := hcl.preimage continuous_uliftUp
  have hinv0 : ∀ x ∈ M0, T x ∈ M0 := fun x hx =>
    (hmem _).2 (hinv ⟨ULift.up x, (hmem x).1 hx, rfl⟩)
  rcases hT M0 hcl0 hinv0 with h0 | h0
  · apply hbot
    rw [eq_bot_iff]
    intro m hm
    have : m.down ∈ M0 := (hmem _).2 hm
    rw [h0] at this
    have hz : m.down = 0 := by simpa using this
    have : m = 0 := ULift.ext (by simpa using hz)
    simp [this]
  · apply htop
    rw [eq_top_iff]
    intro m _
    have : m.down ∈ M0 := by rw [h0]; trivial
    exact (hmem _).1 this
