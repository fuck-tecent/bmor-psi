import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.ExtensionApproxProd
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.SubspaceTheorem
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightExtension
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PlacesOver
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.SubspaceAlgebraic
section

open Finset Height Module NumberField

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
variable {ι : Type*} [Fintype ι]

section Galois

open scoped Classical in

theorem exists_finset_submodule_of_approxProd_le_of_isGalois [Nontrivial ι] [IsGalois K E]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ)
    (hwI : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual E (ι → E))
    (hLI : ∀ v ∈ Sinf, LinearIndependent E (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent E (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w' L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  have hne : Nonempty ι := ⟨Classical.arbitrary ι⟩
  obtain ⟨T', hT', hcov⟩ := exists_finset_submodule_of_approxProd_le
    (K := E) (ι := ι) (Sinf.biUnion (InfinitePlace.placesOverFinset E))
    (Sfin.biUnion (FinitePlace.placesOverFinset E)) (conjSystem Sinf Sfin w' L)
    (fun V hV ↦ by
      obtain ⟨v, hv, hVv⟩ := Finset.mem_biUnion.1 hV
      exact linearIndependent_conjSystem_inf hwI hLI hv (InfinitePlace.mem_placesOverFinset.1 hVv))
    (fun V hV ↦ by
      obtain ⟨v, hv, hVv⟩ := Finset.mem_biUnion.1 hV
      exact linearIndependent_conjSystem_fin hwF hLF hv (FinitePlace.mem_placesOverFinset.1 hVv))
    hε
  set φ : (ι → K) →ₗ[K] (ι → E) :=
    LinearMap.pi fun j ↦ (Algebra.linearMap K E).comp (LinearMap.proj j) with hφ
  refine ⟨T'.image fun W ↦ (W.restrictScalars K).comap φ, ?_, ?_⟩
  · intro W hW
    obtain ⟨W', hW'T, rfl⟩ := Finset.mem_image.1 hW
    intro h
    refine hT' W' hW'T (top_le_iff.1 ?_)
    have hsingle : ∀ j : ι, (Pi.single j (1 : E)) ∈ W' := by
      intro j
      have hx : (Pi.single j (1 : K)) ∈ (W'.restrictScalars K).comap φ := by rw [h]; trivial
      have hval : φ (Pi.single j (1 : K)) = Pi.single j (1 : E) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [hφ]
        · simp [hφ, Pi.single_eq_of_ne hk]
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem, hval] at hx
      exact hx
    rw [← (Pi.basisFun E ι).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa [Pi.basisFun_apply] using hsingle j
  · intro x hx hbound
    have hyne : (fun j ↦ algebraMap K E (x j)) ≠ 0 := by
      intro h
      refine hx (funext fun j ↦ ?_)
      have := congrFun h j
      exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K E)).1 this
    have hH : (1 : ℝ) ≤ mulHeight x := Height.one_le_mulHeight x
    have hnn : 0 ≤ approxProd Sinf Sfin w' L x := approxProd_nonneg _ _ _ _ _
    have hle : approxProd (Sinf.biUnion (InfinitePlace.placesOverFinset E))
        (Sfin.biUnion (FinitePlace.placesOverFinset E)) (fun V ↦ V)
        (conjSystem Sinf Sfin w' L) (fun j ↦ algebraMap K E (x j))
        ≤ mulHeight (fun j ↦ algebraMap K E (x j)) ^ (-(Fintype.card ι : ℝ) - ε) := by
      rw [approxProd_conjSystem hwI hwF x,
        show mulHeight (fun j ↦ algebraMap K E (x j)) = mulHeight x ^ finrank K E from
          (NumberField.mulHeight_pow_finrank (L := E) x).symm,
        ← Real.rpow_natCast (mulHeight x) (finrank K E), ← Real.rpow_mul (by linarith),
        mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
      exact pow_le_pow_left₀ hnn hbound _
    obtain ⟨W', hW'T, hmem⟩ := hcov _ hyne hle
    exact ⟨(W'.restrictScalars K).comap φ, Finset.mem_image.2 ⟨W', hW'T, rfl⟩, hmem⟩

end Galois

section Extension

variable {F : Type*} [Field F] [NumberField F] [Algebra K F]

open scoped Classical in

theorem exists_finset_submodule_of_approxProd_le_extension [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  set E := IntermediateField.normalClosure K F (AlgebraicClosure F) with hE
  have hfd : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have hnf : NumberField E := ⟨⟩
  have hext : ∀ u : AbsoluteValue K ℝ, ∃ W : AbsoluteValue E ℝ,
      ((∃ v ∈ Sinf, u = v.1) ∨ (∃ v ∈ Sfin, u = v.1)) →
        W.LiesOver u ∧ ∀ z : F, W (algebraMap F E z) = w u z := by
    intro u
    by_cases h : (∃ v ∈ Sinf, u = v.1) ∨ (∃ v ∈ Sfin, u = v.1)
    · have hplace : IsInfinitePlace u ∨ IsFinitePlace u := by
        rcases h with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩
        · exact Or.inl v.isInfinitePlace
        · exact Or.inr v.isFinitePlace
      have hlo : (w u).LiesOver u := by
        rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact hwI v hv
        · exact hwF v hv
      obtain ⟨W, hW⟩ := exists_liesOver_of_liesOver (F' := E) u hplace (w u)
      have hWF : ∀ z : F, W (algebraMap F E z) = w u z := fun z ↦
        congrFun (congrArg (fun (a : AbsoluteValue F ℝ) ↦ (a : F → ℝ))
          (AbsoluteValue.LiesOver.under_eq W (w u) (K := F))) z
      have hwK : ∀ y : K, w u (algebraMap K F y) = u y := fun y ↦
        congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
          (AbsoluteValue.LiesOver.under_eq (w u) u (K := K))) y
      refine ⟨W, fun _ ↦ ⟨⟨AbsoluteValue.ext fun y ↦ ?_⟩, hWF⟩⟩
      change W (algebraMap K E y) = u y
      rw [IsScalarTower.algebraMap_apply K F E y, hWF, hwK]
    · exact ⟨(Classical.arbitrary (InfinitePlace E)).1, fun h' ↦ absurd h' h⟩
  choose w' hw using hext
  set L' : AbsoluteValue K ℝ → ι → Dual E (ι → E) :=
    fun u i ↦ (L u i).compRingHom (algebraMap F E) with hL'
  have hval : ∀ u : AbsoluteValue K ℝ, ((∃ v ∈ Sinf, u = v.1) ∨ (∃ v ∈ Sfin, u = v.1)) →
      ∀ (i : ι) (x : ι → K), w' u (L' u i fun j ↦ algebraMap K E (x j))
        = w u (L u i fun j ↦ algebraMap K F (x j)) := by
    intro u hu i x
    have hcomp : (fun j ↦ algebraMap K E (x j))
        = fun j ↦ algebraMap F E (algebraMap K F (x j)) := by
      funext j
      rw [IsScalarTower.algebraMap_apply K F E]
    have hstep : L' u i (fun j ↦ algebraMap K E (x j))
        = algebraMap F E (L u i fun j ↦ algebraMap K F (x j)) := by
      rw [hL', hcomp]
      exact Module.Dual.compRingHom_comp (L u i) (algebraMap F E) _
    rw [hstep, (hw u hu).2]
  have hEq : ∀ x : ι → K, approxProd Sinf Sfin w' L' x = approxProd Sinf Sfin w L x := by
    intro x
    simp only [approxProd]
    congr 1
    · exact Finset.prod_congr rfl fun v hv ↦ by
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by rw [hval v.1 (Or.inl ⟨v, hv, rfl⟩) i x]
    · exact Finset.prod_congr rfl fun v hv ↦
        Finset.prod_congr rfl fun i _ ↦ by rw [hval v.1 (Or.inr ⟨v, hv, rfl⟩) i x]
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_approxProd_le_of_isGalois (E := E)
    Sinf Sfin w' (fun v hv ↦ (hw v.1 (Or.inl ⟨v, hv, rfl⟩)).1)
    (fun v hv ↦ (hw v.1 (Or.inr ⟨v, hv, rfl⟩)).1) L'
    (fun v hv ↦ Module.Dual.linearIndependent_compRingHom (hLI v hv) _)
    (fun v hv ↦ Module.Dual.linearIndependent_compRingHom (hLF v hv) _) hε
  exact ⟨T, hT, fun x hx hb ↦ hcov x hx (by rw [hEq x]; exact hb)⟩

theorem exists_finset_submodule_setOf_approxProd_le_extension_subset [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ approxProd Sinf Sfin w L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  classical
  obtain ⟨T, hT, hx⟩ := exists_finset_submodule_of_approxProd_le_extension Sinf Sfin w hwI hwF
    L hLI hLF hε
  refine ⟨T, hT, fun x hxmem ↦ ?_⟩
  obtain ⟨W, hWT, hxW⟩ := hx x hxmem.1 hxmem.2
  exact Set.mem_biUnion hWT hxW

end Extension

section Examples

example [Nontrivial ι] (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLI : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W :=
  exists_finset_submodule_of_approxProd_le_extension (F := K) Sinf Sfin (fun v ↦ v)
    (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩) (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩)
    L hLI hLF hε

end Examples

end NumberField
