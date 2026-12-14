import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.IndexConditions
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.MvPolynomialEvalBound
import Mathlib.Analysis.Normed.Ring.WithAbs

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.RothLocalBound
section

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem exists_apply_eval_le_of_liesOver {v : AbsoluteValue K ℝ} {W : AbsoluteValue F ℝ}
    (hW : W.LiesOver v) {d : σ → ℕ} {Q : MvPolynomial σ K} (hQ : ∀ j, Q.degreeOf j ≤ d j)
    (α : σ → F) {β : σ → K} (hβ : eval β Q ≠ 0) :
    ∃ ν : σ →₀ ℕ, (∀ j, ν j ≤ d j) ∧
      eval α (hasseDeriv ν (Q.map (algebraMap K F))) ≠ 0 ∧
      v (eval β Q) ≤ (∏ j, ((d j : ℝ) + 1)) * (⨆ μ, v (Q.coeff μ))
          * (∏ j, max (v (β j)) 1 ^ d j)
        * ((∏ j, ((d j : ℝ) + 1)) * 4 ^ (∑ j, d j) * (∏ j, max (W (α j)) 1 ^ d j) ^ 2
          * ∏ j, min 1 (W (algebraMap K F (β j) - α j)) ^ ν j) := by
  have hWv : ∀ z : K, W (algebraMap K F z) = v z := fun z ↦ by
    rw [show W (algebraMap K F z) = (W.under K) z from rfl, AbsoluteValue.LiesOver.under_eq W v]
  have hQFdeg : ∀ j, (Q.map (algebraMap K F)).degreeOf j ≤ d j := fun j ↦
    le_trans (degreeOf_map_le _ Q j) (hQ j)
  have hkey : ∀ P : MvPolynomial σ K,
      eval₂ (algebraMap K F) (fun j ↦ algebraMap K F (β j)) P = algebraMap K F (eval β P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  have hevalb : eval (fun j ↦ algebraMap K F (β j)) (Q.map (algebraMap K F))
      = algebraMap K F (eval β Q) := by
    rw [eval_map]
    exact hkey Q
  have hbne : eval (fun j ↦ algebraMap K F (β j)) (Q.map (algebraMap K F)) ≠ 0 := by
    rw [hevalb]
    exact fun h ↦ hβ ((map_eq_zero_iff _ (algebraMap K F).injective).mp h)
  obtain ⟨ν, hν, hνne, hbound⟩ :=
    exists_apply_eval_le_of_sub W hQFdeg α (fun j ↦ algebraMap K F (β j)) hbne
  refine ⟨ν, hν, hνne, ?_⟩
  have hcoeff : (⨆ μ, W ((Q.map (algebraMap K F)).coeff μ)) = ⨆ μ, v (Q.coeff μ) := by
    refine iSup_congr fun μ ↦ ?_
    rw [coeff_map, hWv]
  have hb : ∀ j, max (W (algebraMap K F (β j))) 1 = max (v (β j)) 1 := fun j ↦ by rw [hWv]
  rw [hevalb, hWv] at hbound
  rw [hcoeff] at hbound
  simp only [hb] at hbound
  refine le_trans hbound (le_of_eq ?_)
  ring

end MvPolynomial

end
