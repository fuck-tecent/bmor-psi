import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationHeight

namespace M19

open OAI.NumberTheory.Transcendence.Arith in
theorem scale (K : Type) [Field K] [NumberField K] (E : IntermediateField ℚ K) (x : E) :
    Height.logHeight₁ x / (Module.finrank ℚ E : ℝ) =
      Height.logHeight₁ (x : K) / (Module.finrank ℚ K : ℝ) := by
  rw [← height_eq x, ← height_eq (x : K)]
  exact (height_map (algebraMap E K) x).symm

end M19


namespace M19

theorem generators (K : Type) [Field K] [NumberField K] (D : ℕ) (_hD : 1 ≤ D)
    (hd : Module.finrank ℚ K ≤ D) (T : Finset K) :
    let E := IntermediateField.adjoin ℚ (T : Set K)
    ∃ y : Fin D → E, (∀ i, (y i : K) ∈ T ∨ y i = 0) ∧
      Function.Injective (fun σ : E →ₐ[ℚ] ℂ => fun i => σ (y i)) := by
  classical
  let E := IntermediateField.adjoin ℚ (T : Set K)
  let U : Set E := {x | (x : K) ∈ T}
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent ℚ U
  have : Finite B := hli.finite
  let : Fintype B := Fintype.ofFinite B
  have hdim : Module.finrank ℚ E ≤ Module.finrank ℚ K :=
    LinearMap.finrank_le_finrank_of_injective (f := E.val.toLinearMap) E.val.injective
  have hcard : Fintype.card B ≤ Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    exact hli.fintype_card_le_finrank.trans (hdim.trans hd)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let y : Fin D → E := Function.extend e Subtype.val (fun _ => 0)
  have hy (x : B) : y (e x) = x.val := e.injective.extend_apply _ _ _
  refine ⟨y,?_,?_⟩
  · intro i
    by_cases hi : ∃ x, e x = i
    · obtain ⟨x,rfl⟩ := hi
      rw [hy]
      exact Or.inl (hB x.property)
    · exact Or.inr (Function.extend_apply' _ _ _ hi)
  · intro σ τ he
    have hsame : Set.EqOn σ.toLinearMap τ.toLinearMap B := by
      intro x hx
      have he' : σ (y (e ⟨x,hx⟩)) = τ (y (e ⟨x,hx⟩)) := congrFun he _
      rw [hy] at he'
      exact he'
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    have hm : (⟨x,IntermediateField.subset_adjoin ℚ (T : Set K) hx⟩ : E) ∈
        Submodule.span ℚ B := by
      rw [hspan]
      exact Submodule.subset_span (show (⟨x,_⟩ : E) ∈ U from hx)
    exact LinearMap.eqOn_span hsame hm

end M19

theorem Conjectures.Erdos.Ms19ShortGenerators : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ D : ℕ, 1 ≤ D → Module.finrank ℚ K ≤ D →
    ∀ M : ℝ, 0 ≤ M → ∀ T : Finset K,
    (∀ x ∈ T, Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) ≤ M) →
    let E := IntermediateField.adjoin ℚ (T : Set K)
    ∃ y : Fin D → E,
      (∀ i, (y i : K) ∈ T ∨ y i = 0) ∧
      (∀ i, Height.logHeight₁ (y i) / (Module.finrank ℚ E : ℝ) ≤ M) ∧
      Function.Injective (fun σ : E →ₐ[ℚ] ℂ => fun i => σ (y i))) := by

  classical
  intro K _ _ D hD hd M hm T ht E
  obtain ⟨y,hy,hinj⟩ := M19.generators K D hD hd T
  refine ⟨y,hy,fun i => ?_,hinj⟩
  rw [M19.scale K E (y i)]
  rcases hy i with h | h
  · exact ht _ h
  · rw [h]
    simpa using hm
