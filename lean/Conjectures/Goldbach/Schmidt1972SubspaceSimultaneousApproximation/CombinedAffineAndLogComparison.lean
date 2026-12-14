import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.Affine
section

open Function Real

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ι' : Type*}

noncomputable def mulHeightAff (x : ι → K) : ℝ := mulHeight fun o : Option ι ↦ o.elim 1 x

noncomputable def logHeightAff (x : ι → K) : ℝ := log (mulHeightAff x)

theorem logHeightAff_eq_log_mulHeightAff (x : ι → K) :
    logHeightAff x = log (mulHeightAff x) :=
  rfl

omit [AdmissibleAbsValues K] in

theorem optionElim_one_ne_zero (x : ι → K) : (fun o : Option ι ↦ o.elim 1 x) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h none)

section Affine

variable [Finite ι]

theorem one_le_mulHeightAff (x : ι → K) : 1 ≤ mulHeightAff x := one_le_mulHeight _

theorem mulHeightAff_pos (x : ι → K) : 0 < mulHeightAff x := mulHeight_pos _

theorem mulHeightAff_ne_zero (x : ι → K) : mulHeightAff x ≠ 0 := mulHeight_ne_zero _

theorem logHeightAff_nonneg (x : ι → K) : 0 ≤ logHeightAff x := logHeight_nonneg _

theorem mulHeight_le_mulHeightAff (x : ι → K) : mulHeight x ≤ mulHeightAff x :=
  mulHeight_comp_le some fun o : Option ι ↦ o.elim 1 x

theorem logHeight_le_logHeightAff (x : ι → K) : logHeight x ≤ logHeightAff x :=
  log_le_log (mulHeight_pos _) (mulHeight_le_mulHeightAff x)

theorem mulHeight₁_le_mulHeightAff (x : ι → K) (i : ι) : mulHeight₁ (x i) ≤ mulHeightAff x := by
  have h : (![x i, 1] : Fin 2 → K) = (fun o : Option ι ↦ o.elim 1 x) ∘ ![some i, none] := by
    ext j
    fin_cases j <;> rfl
  rw [mulHeight₁_eq_mulHeight, h]
  exact mulHeight_comp_le _ _

theorem logHeight₁_le_logHeightAff (x : ι → K) (i : ι) : logHeight₁ (x i) ≤ logHeightAff x :=
  log_le_log (mulHeight₁_pos _) (mulHeight₁_le_mulHeightAff x i)

theorem mulHeightAff_comp_le [Finite ι'] (f : ι → ι') (x : ι' → K) :
    mulHeightAff (x ∘ f) ≤ mulHeightAff x := by
  have h : (fun o : Option ι ↦ o.elim 1 (x ∘ f))
      = (fun o : Option ι' ↦ o.elim 1 x) ∘ Option.map f := by
    funext o
    cases o <;> rfl
  rw [mulHeightAff, mulHeightAff, h]
  exact mulHeight_comp_le _ _

theorem logHeightAff_comp_le [Finite ι'] (f : ι → ι') (x : ι' → K) :
    logHeightAff (x ∘ f) ≤ logHeightAff x :=
  log_le_log (mulHeightAff_pos _) (mulHeightAff_comp_le f x)

omit [Finite ι] in

theorem mulHeightAff_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    mulHeightAff (x ∘ e) = mulHeightAff x := by
  have h : (fun o : Option ι ↦ o.elim 1 (x ∘ e))
      = (fun o : Option ι' ↦ o.elim 1 x) ∘ Equiv.optionCongr e := by
    funext o
    cases o <;> rfl
  rw [mulHeightAff, mulHeightAff, h]
  exact mulHeight_comp_equiv _ _

omit [Finite ι] in

theorem logHeightAff_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    logHeightAff (x ∘ e) = logHeightAff x := by
  rw [logHeightAff_eq_log_mulHeightAff, logHeightAff_eq_log_mulHeightAff, mulHeightAff_comp_equiv]

@[simp]
theorem mulHeightAff_zero : mulHeightAff (0 : ι → K) = 1 := by
  have hsup (v : AbsoluteValue K ℝ) :
      (⨆ o : Option ι, v (Option.elim o 1 (0 : ι → K))) = 1 :=
    le_antisymm (ciSup_le fun o ↦ by cases o <;> simp)
      (Finite.le_ciSup_of_le none (by simp))
  rw [mulHeightAff, mulHeight_eq (optionElim_one_ne_zero (0 : ι → K))]
  simp [hsup]

@[simp]
theorem logHeightAff_zero : logHeightAff (0 : ι → K) = 0 := by
  rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff_zero, log_one]

end Affine

theorem mulHeightAff_fin_one (x : K) : mulHeightAff ![x] = mulHeight₁ x := by
  have h : (fun o : Option (Fin 1) ↦ o.elim 1 ![x]) ∘ finSuccEquiv 1 = ![(1 : K), x] := by
    ext j
    fin_cases j <;> rfl
  rw [mulHeightAff, ← mulHeight_comp_equiv (finSuccEquiv 1), h, mulHeight_swap,
    ← mulHeight₁_eq_mulHeight]

theorem logHeightAff_fin_one (x : K) : logHeightAff ![x] = logHeight₁ x := by
  rw [logHeightAff_eq_log_mulHeightAff, logHeight₁_eq_log_mulHeight₁, mulHeightAff_fin_one]

private lemma mulHeightAff_two : mulHeightAff (![2] : Fin 1 → ℚ) = 2 := by
  rw [show (![2] : Fin 1 → ℚ) = ![((2 : ℕ) : ℚ)] by norm_num, mulHeightAff_fin_one,
    Rat.mulHeight₁_natCast]
  norm_num

theorem exists_mulHeightAff_smul_ne :
    ∃ (c : ℚ) (x : Fin 1 → ℚ), c ≠ 0 ∧ mulHeightAff (c • x) ≠ mulHeightAff x := by
  refine ⟨2, ![1], two_ne_zero, ?_⟩
  have h : (2 : ℚ) • (![1] : Fin 1 → ℚ) = ![2] := by
    ext j
    fin_cases j
    norm_num
  rw [h, mulHeightAff_two, mulHeightAff_fin_one, mulHeight₁_one]
  norm_num

example : mulHeightAff (![2] : Fin 1 → ℚ) = 2 ∧ mulHeight (![2] : Fin 1 → ℚ) = 1 :=
  ⟨mulHeightAff_two, mulHeight_eq_one_of_subsingleton _⟩

end Height

end

-- Adapted from DiophantineApproximation.LogComparison
section

theorem Real.exists_le_and_mul_log_add_lt {B E c D₁ : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ D : ℝ, D₁ ≤ D ∧ 0 < D ∧ B * Real.log (D + 2) + E < c * D := by
  set t : ℝ := 4 * B / c + 1 with htdef
  have ht0 : (0 : ℝ) < t := by positivity
  have hBt : B / t ≤ c / 4 := by
    rw [div_le_div_iff₀ ht0 (by norm_num), htdef]
    field_simp
    nlinarith
  set D : ℝ := max (max D₁ 1) ((c / 2 + B * Real.log t + E + 1) * 4 / (3 * c)) with hDdef
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD0 : (1 : ℝ) ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hDbig : (c / 2 + B * Real.log t + E + 1) * 4 / (3 * c) ≤ D := le_max_right _ _
  refine ⟨D, hD1, by linarith, ?_⟩
  have hlog : Real.log (D + 2) ≤ (D + 2) / t + Real.log t - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (D + 2) / t) (by positivity)
    rw [Real.log_div (by linarith) ht0.ne'] at h
    linarith
  have hstep : B * Real.log (D + 2) ≤ (c / 4) * (D + 2) + B * Real.log t := by
    calc B * Real.log (D + 2) ≤ B * ((D + 2) / t + Real.log t - 1) := by
          exact mul_le_mul_of_nonneg_left hlog hB
      _ = (B / t) * (D + 2) + B * Real.log t - B := by field_simp
      _ ≤ (c / 4) * (D + 2) + B * Real.log t - B := by
          have : (B / t) * (D + 2) ≤ (c / 4) * (D + 2) :=
            mul_le_mul_of_nonneg_right hBt (by linarith)
          linarith
      _ ≤ (c / 4) * (D + 2) + B * Real.log t := by linarith
  have hfin : (c / 2 + B * Real.log t + E + 1) ≤ (3 * c / 4) * D := by
    rw [div_le_iff₀ (by positivity)] at hDbig
    nlinarith
  nlinarith

end
