import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.SubspaceReduction
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.ParametricSubspace
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightNorthcott

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.SubspaceTheorem
section

open Finset Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Classical in

theorem exists_finset_submodule_of_approxProd_le [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by

  obtain ⟨Sfin', hsub, L', hLI, hLF, hIndI, hIndF, 𝒞, h𝒞, Qstart, hQstart⟩ :=
    exists_forall_approxProd_le_imp Sinf Sfin L hLInf hLFin hε

  have hfam : ∀ c : AbsoluteValue K ℝ → ι → ℝ, ∃ (T : Finset (Submodule K (ι → K))) (Q : ℝ),
      c ∈ 𝒞 → ((∀ W ∈ T, W ≠ ⊤) ∧ ∀ Q' ≥ Q, ∃ W ∈ T, approxDomain Sfin' L' c Q' ⊆ W) := by
    intro c
    by_cases hc : c ∈ 𝒞
    · obtain ⟨T, hT, Q, hQ⟩ := exists_finset_submodule_forall_approxDomain_subset hIndI hIndF
        (lt_of_le_of_lt (h𝒞 c hc) (by linarith))
      exact ⟨T, Q, fun _ ↦ ⟨hT, hQ⟩⟩
    · exact ⟨∅, 0, fun h ↦ absurd h hc⟩
  choose Tc Qc hTc using hfam
  obtain ⟨Qmax, hQmax⟩ := (𝒞.image Qc).exists_le
  set Q₀ : ℝ := max Qstart Qmax with hQ₀

  set Kinf : Finset (Submodule K (ι → K)) :=
    (Finset.univ : Finset (InfinitePlace K × ι)).image
      fun p ↦ LinearMap.ker (L' p.1.1 p.2) with hKinf
  set Kfin : Finset (Submodule K (ι → K)) :=
    (Sfin' ×ˢ (Finset.univ : Finset ι)).image fun p ↦ LinearMap.ker (L' p.1.1 p.2) with hKfin

  have hNor : {P : Projectivization K (ι → K) | Projectivization.mulHeight P ≤ Q₀}.Finite :=
    Projectivization.finite_setOfPred_mulHeight_le Q₀
  set Tsmall : Finset (Submodule K (ι → K)) :=
    (hNor.image Projectivization.submodule).toFinset with hTsmall
  refine ⟨Kinf ∪ Kfin ∪ Tsmall ∪ 𝒞.biUnion Tc, ?_, ?_⟩
  · intro W hW
    simp only [Finset.mem_union, Finset.mem_biUnion] at hW
    rcases hW with ((hW | hW) | hW) | ⟨c, hc, hW⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hW
      exact fun h ↦ (hIndI p.1).ne_zero p.2 (LinearMap.ker_eq_top.1 h)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hW
      exact fun h ↦ (hIndF p.1 (Finset.mem_product.1 hp).1).ne_zero p.2 (LinearMap.ker_eq_top.1 h)
    · rw [hTsmall, Set.Finite.mem_toFinset] at hW
      obtain ⟨P, -, rfl⟩ := hW
      intro h
      have h1 : finrank K (P.submodule) = 1 := by
        rw [Projectivization.submodule_eq]
        exact finrank_span_singleton P.rep_nonzero
      rw [h] at h1
      have htop : finrank K (⊤ : Submodule K (ι → K)) = Fintype.card ι := by
        simp [finrank_top]
      have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
      omega
    · exact (hTc c hc).1 W hW
  · intro x hx happ
    rcases le_or_gt (mulHeight x) Q₀ with hsmall | hlarge

    · refine ⟨(Projectivization.mk K x hx).submodule, ?_, ?_⟩
      · simp only [Finset.mem_union]
        refine Or.inl (Or.inr ?_)
        rw [hTsmall, Set.Finite.mem_toFinset]
        exact ⟨Projectivization.mk K x hx, by
          simpa [Projectivization.mulHeight_mk] using hsmall, rfl⟩
      · rw [Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self x

    · have hQs : Qstart ≤ mulHeight x := le_trans (le_max_left _ _) hlarge.le
      rcases hQstart x hx happ hQs with ⟨w, i, h⟩ | ⟨v, hv, i, h⟩ | ⟨c, hc, t, ht, hmem⟩
      · exact ⟨LinearMap.ker (L' w.1 i), by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(w, i), Finset.mem_univ _, rfl⟩))), h⟩
      · exact ⟨LinearMap.ker (L' v.1 i), by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2
            ⟨(v, i), Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩, rfl⟩))), h⟩
      · have hQc : Qc c ≤ mulHeight x :=
          le_trans (le_trans (hQmax _ (Finset.mem_image.2 ⟨c, hc, rfl⟩)) (le_max_right _ _))
            hlarge.le
        obtain ⟨W, hWT, hWsub⟩ := (hTc c hc).2 (mulHeight x) hQc
        refine ⟨W, by
          simp only [Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨c, hc, hWT⟩, ?_⟩
        have hxt : t • x ∈ W := hWsub hmem
        have := W.smul_mem t⁻¹ hxt
        rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

theorem exists_finset_submodule_setOf_approxProd_le_subset [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ approxProd Sinf Sfin (fun v ↦ v) L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  obtain ⟨T, hT, hx⟩ := exists_finset_submodule_of_approxProd_le Sinf Sfin L hLInf hLFin hε
  refine ⟨T, hT, fun x hxmem ↦ ?_⟩
  obtain ⟨W, hWT, hxW⟩ := hx x hxmem.1 hxmem.2
  exact Set.mem_biUnion hWT hxW

end NumberField
