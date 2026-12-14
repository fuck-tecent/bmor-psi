import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightNorthcott
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightSubspace

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.NorthcottSubspace
section

open Module

namespace Submodule

private lemma bddAbove_log_preimage (c : ℝ) : BddAbove (Real.log ⁻¹' {x : ℝ | x ≤ c}) :=
  bddAbove_def.mpr ⟨Real.exp c, fun _ ↦ Real.le_exp_of_log_le⟩

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

section Relative

variable [Height.AdmissibleAbsValues K] [Northcott (Height.mulHeight₁ (K := K))]

theorem finite_setOf_finrank_eq_and_mulHeight_le (k : ℕ) (B : ℝ) :
    {V : Submodule K (ι → K) | finrank K V = k ∧ V.mulHeight ≤ B}.Finite := by
  have hfin : ((fun V : {V : Submodule K (ι → K) // finrank K V = k} ↦ V.1.pluckerPoint V.2) ⁻¹'
      {x : Projectivization K (Set.powersetCard ι k → K) |
        Projectivization.mulHeight x ≤ B}).Finite :=
    (Projectivization.finite_setOfPred_mulHeight_le B).preimage (pluckerPoint_injective k).injOn
  refine (hfin.image Subtype.val).subset ?_
  rintro V ⟨hV, hB⟩
  refine ⟨⟨V, hV⟩, ?_, rfl⟩
  have : Projectivization.mulHeight (V.pluckerPoint hV) ≤ B := by
    rwa [← mulHeight_eq_mulHeight_pluckerPoint hV]
  exact this

theorem finite_setOf_mulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.mulHeight ≤ B}.Finite := by
  refine ((Set.finite_Iic (Fintype.card ι)).biUnion
    fun k _ ↦ finite_setOf_finrank_eq_and_mulHeight_le k B).subset fun V hV ↦ ?_
  have hle : finrank K V ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le V
  exact Set.mem_biUnion (Set.mem_Iic.2 hle) ⟨rfl, hV⟩

instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_mulHeight_le

instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from
    funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage

theorem finite_setOf_logHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.logHeight ≤ B}.Finite :=
  Northcott.finite_le B

end Relative

section Arakelov

variable [NumberField K]

theorem finite_setOf_arakelovMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.arakelovMulHeight ≤ B}.Finite :=
  (finite_setOf_mulHeight_le B).subset fun V hV ↦ (mulHeight_le_arakelovMulHeight V).trans hV

instance instNorthcottArakelovMulHeight : Northcott (arakelovMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_arakelovMulHeight_le

instance instNorthcottArakelovLogHeight : Northcott (arakelovLogHeight (K := K) (ι := ι)) := by
  rw [show arakelovLogHeight (K := K) (ι := ι) = Real.log ∘ arakelovMulHeight from
    funext arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage

theorem finite_setOf_arakelovLogHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.arakelovLogHeight ≤ B}.Finite :=
  Northcott.finite_le B

end Arakelov

section Absolute

variable [NumberField K]

theorem finite_setOf_absMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.absMulHeight ≤ B}.Finite := by
  refine (finite_setOf_mulHeight_le (B ^ (finrank ℚ K : ℝ))).subset fun V hV ↦ ?_
  simp only [Set.mem_ofPred_eq, absMulHeight_eq] at hV ⊢
  have hd : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hH : (0 : ℝ) < V.mulHeight := mulHeight_pos V
  have key := Real.rpow_le_rpow (Real.rpow_nonneg hH.le _) hV hd.le
  rwa [← Real.rpow_mul hH.le, inv_mul_cancel₀ hd.ne', Real.rpow_one] at key

instance instNorthcottAbsMulHeight : Northcott (absMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_absMulHeight_le

instance instNorthcottAbsLogHeight : Northcott (absLogHeight (K := K) (ι := ι)) := by
  rw [show absLogHeight (K := K) (ι := ι) = Real.log ∘ absMulHeight from
    funext absLogHeight_eq_log_absMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage

theorem finite_setOf_absLogHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.absLogHeight ≤ B}.Finite :=
  Northcott.finite_le B

end Absolute

end Submodule

section Examples

open Submodule

private lemma span_pair_injective {m n : ℕ}
    (h : span ℚ {![(1 : ℚ), (m : ℚ)]} = span ℚ {![(1 : ℚ), (n : ℚ)]}) : m = n := by
  have hm : ![(1 : ℚ), (m : ℚ)] ∈ span ℚ {![(1 : ℚ), (n : ℚ)]} := by
    rw [← h]
    exact mem_span_singleton_self _
  rw [mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  have h0 : c = 1 := by simpa using congrFun hc 0
  have h1 : (n : ℚ) = m := by simpa [h0] using congrFun hc 1
  exact_mod_cast h1.symm

example : {V : Submodule ℚ (Fin 2 → ℚ) | finrank ℚ V = 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ span ℚ {![(1 : ℚ), (n : ℚ)]}) (fun m n h ↦ span_pair_injective h) fun n ↦ ?_
  exact finrank_span_singleton fun h ↦ by simpa using congrFun h 0

example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s : Set (Submodule K (ι → K))) (hs : s.Nonempty) :
    ∃ V ∈ s, ∀ W ∈ s, V.mulHeight ≤ W.mulHeight :=
  Northcott.exists_min_image _ s hs

example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (k : ℕ) (B : ℝ) :
    {V : Submodule K (ι → K) | finrank K V = k ∧ V.mulHeight ≤ B}.Finite ∧
      {V : Submodule K (ι → K) | V.mulHeight ≤ B}.Finite ∧
        {V : Submodule K (ι → K) | V.arakelovMulHeight ≤ B}.Finite ∧
          {V : Submodule K (ι → K) | V.absMulHeight ≤ B}.Finite :=
  ⟨finite_setOf_finrank_eq_and_mulHeight_le k B, finite_setOf_mulHeight_le B,
    finite_setOf_arakelovMulHeight_le B, finite_setOf_absMulHeight_le B⟩

end Examples

end
