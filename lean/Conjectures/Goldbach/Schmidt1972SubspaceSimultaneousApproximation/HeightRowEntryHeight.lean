import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightHadamard
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightMatrix
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightNonarchimedean
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightRowSpace
import Mathlib.NumberTheory.Height.Basic

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.RowEntryHeight
section

open Finset Matrix Module NumberField Real

namespace Function

theorem hasFiniteMulSupport_prod {α β M : Type*} [CommMonoid M] (s : Finset β) (f : β → α → M)
    (h : ∀ b ∈ s, (f b).HasFiniteMulSupport) :
    (fun a ↦ ∏ b ∈ s, f b a).HasFiniteMulSupport := by
  classical
  induction s using Finset.induction with
  | empty => simp [Function.HasFiniteMulSupport]
  | insert b s hb ih =>
      have h1 := (h b (Finset.mem_insert_self b s)).mul
        (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))
      simp only [Finset.prod_insert hb]
      exact h1

end Function

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

theorem iSup_plucker_le_prod {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (X : Fin k → (ι → K)) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s)) ≤ ∏ i, ⨆ j, v (X i j) := by
  have hnn : ∀ i, (0 : ℝ) ≤ ⨆ j, v (X i j) := fun i ↦ Real.iSup_nonneg fun j ↦ v.nonneg _
  refine Real.iSup_le (fun s ↦ ?_) (Finset.prod_nonneg fun i _ ↦ hnn i)
  rw [plucker_apply, Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ ↦ ?_)
  rw [map_mul]
  have h1 : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, one_mul, map_prod]
  calc ∏ i, v (Matrix.of (fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s j)) (σ i) i)
      ≤ ∏ i, ⨆ j, v (X (σ i) j) :=
        Finset.prod_le_prod₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ Finite.le_ciSup_of_le _ le_rfl
    _ = ∏ i, ⨆ j, v (X i j) := Equiv.prod_comp σ fun i ↦ ⨆ j, v (X i j)

end exteriorPower

namespace Matrix

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

omit [NumberField K] in

theorem sum_sq_plucker_row_le_prod (v : InfinitePlace K) (A : Matrix (Fin m) ι K) :
    ∑ s : Set.powersetCard ι m, v (plucker m A.row s) ^ 2 ≤ ∏ i, ∑ j, v (A i j) ^ 2 := by
  have h := Matrix.sum_sq_norm_plucker_row_le_prod (A.map v.embedding)
  simpa only [Matrix.plucker_row_map, Matrix.map_apply, InfinitePlace.norm_embedding_eq] using h

omit [NumberField K] in

theorem row_ne_zero_of_plucker_row_ne_zero {A : Matrix (Fin m) ι K}
    (h0 : plucker m A.row ≠ 0) (i : Fin m) : A i ≠ 0 := by
  intro hi
  apply h0
  funext s
  rw [Pi.zero_apply, Matrix.plucker_row_eq_det_submatrix]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
  rw [Matrix.submatrix_apply]
  exact congrFun hi _

theorem arakelovMulHeight_plucker_row_le_prod (A : Matrix (Fin m) ι K) :
    NumberField.arakelovMulHeight (plucker m A.row)
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  classical
  rcases eq_or_ne (plucker m A.row) 0 with h0 | h0
  · rw [h0, NumberField.arakelovMulHeight_zero]
    exact Finset.one_le_prod₀ fun _ _ ↦ NumberField.one_le_arakelovMulHeight _
  have hrow : ∀ i, A i ≠ 0 := row_ne_zero_of_plucker_row_ne_zero h0
  have hfinp : (fun v : FinitePlace K ↦
      ⨆ s : Set.powersetCard ι m, v (plucker m A.row s)).HasFiniteMulSupport :=
    Height.finiteSupportNonarchSup h0
  have hfini : ∀ i, (fun v : FinitePlace K ↦ ⨆ j, v (A i j)).HasFiniteMulSupport :=
    fun i ↦ Height.finiteSupportNonarchSup (hrow i)
  have hexp : (∏ i, NumberField.arakelovMulHeight (A i))
      = (∏ i, ∏ v : InfinitePlace K, (∑ j, v (A i j) ^ 2) ^ (v.mult / 2 : ℝ))
        * ∏ i, ∏ᶠ v : FinitePlace K, ⨆ j, v (A i j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ NumberField.arakelovMulHeight_eq (hrow i)
  rw [NumberField.arakelovMulHeight_eq h0, hexp]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [Finset.prod_comm]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [Real.finsetProd_rpow _ _ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) _]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦ by positivity)
      (sum_sq_plucker_row_le_prod v A) (by positivity)
  · rw [← finprod_prod_comm Finset.univ (fun (v : FinitePlace K) i ↦ ⨆ j, v (A i j))
      fun i _ ↦ hfini i]
    refine finprod_le_finprod₀ hfinp (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (Function.hasFiniteMulSupport_prod _ _ fun i _ ↦ hfini i) fun v ↦ ?_
    exact iSup_plucker_le_prod (NumberField.FinitePlace.add_le v) A.row
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity

theorem arakelovMulHeight_span_range_row_le_prod {A : Matrix (Fin m) ι K}
    (hA : LinearIndependent K A.row) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  rw [Matrix.arakelovMulHeight_span_range_row hA]
  refine le_trans (le_of_eq ?_) (arakelovMulHeight_plucker_row_le_prod A)
  exact congrArg _ (funext fun s ↦ (Matrix.plucker_row_eq_det_submatrix A s).symm)

theorem arakelovMulHeight_span_range_row_le_prod' (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  classical
  obtain ⟨R, f, hR, hind, hspan⟩ := Matrix.exists_submatrix_row_linearIndependent A
  have hinj : Function.Injective f := fun a b hab ↦
    hind.injective (funext fun j ↦ by simp [Matrix.submatrix_apply, hab])
  rw [← hspan]
  refine (arakelovMulHeight_span_range_row_le_prod hind).trans ?_
  calc ∏ i : Fin R, NumberField.arakelovMulHeight ((A.submatrix f id) i)
      = ∏ i : Fin R, NumberField.arakelovMulHeight (A (f i)) := rfl
    _ = ∏ i ∈ Finset.univ.image f, NumberField.arakelovMulHeight (A i) :=
        (Finset.prod_image (f := fun i ↦ NumberField.arakelovMulHeight (A i))
          hinj.injOn).symm
    _ ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image f))]
        exact le_mul_of_one_le_left
          (Finset.prod_nonneg fun i _ ↦ (NumberField.arakelovMulHeight_pos _).le)
          (Finset.one_le_prod₀ fun i _ ↦ NumberField.one_le_arakelovMulHeight _)

omit [Fintype ι] [LinearOrder ι] in

theorem mulHeight_row_le [Finite ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    Height.mulHeight (A i) ≤ Matrix.mulHeight A := by
  rw [Matrix.mulHeight]
  exact Height.mulHeight_comp_le (fun j ↦ (i, j)) fun q : Fin m × ι ↦ A q.1 q.2

omit [LinearOrder ι] in

theorem arakelovMulHeight_row_le [Nonempty ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    NumberField.arakelovMulHeight (A i)
      ≤ (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A :=
  (NumberField.arakelovMulHeight_le_mulHeight (A i)).trans
    (mul_le_mul_of_nonneg_left (mulHeight_row_le A i) (by positivity))

theorem arakelovMulHeight_span_range_row_le_pow [Nonempty ι] (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ((Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A) ^ A.rank
    := by
  obtain ⟨R, f, hR, hind, hspan⟩ := Matrix.exists_submatrix_row_linearIndependent A
  rw [← hspan, hR]
  refine (arakelovMulHeight_span_range_row_le_prod hind).trans ?_
  calc ∏ i : Fin R, NumberField.arakelovMulHeight ((A.submatrix f id) i)
      ≤ ∏ _i : Fin R, (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2)
          * Matrix.mulHeight A :=
        Finset.prod_le_prod₀ (fun i _ ↦ (NumberField.arakelovMulHeight_pos _).le)
          fun i _ ↦ arakelovMulHeight_row_le A (f i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Matrix

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem arakelovMulHeight_span_range_le_prod {μ : Type*} [Fintype μ] (v : μ → (ι → K)) :
    (Submodule.span K (Set.range v)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (v i) := by
  let e : Fin (Fintype.card μ) ≃ μ := (Fintype.equivFin μ).symm
  have hrange :
      Set.range (Matrix.of fun l ↦ v (e l) : Matrix (Fin (Fintype.card μ)) ι K).row
        = Set.range v := by
    rw [show (Matrix.of fun l ↦ v (e l) : Matrix (Fin (Fintype.card μ)) ι K).row = v ∘ e from rfl,
      Set.range_comp, e.range_eq_univ, Set.image_univ]
  rw [← hrange]
  exact (Matrix.arakelovMulHeight_span_range_row_le_prod' _).trans
    (le_of_eq (Equiv.prod_comp e fun i ↦ NumberField.arakelovMulHeight (v i)))

end Submodule

end
