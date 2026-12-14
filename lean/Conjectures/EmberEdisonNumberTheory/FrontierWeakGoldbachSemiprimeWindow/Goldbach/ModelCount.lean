import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelCountAux4
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelCountAux5

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ModelCount (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

theorem modelSumLower : ModelSumLower := by
  intro Q0 N n Wm hQ hW hn1 hnN hev
  have happ := ModelCount.addCount_model_approx Q0 N n Wm hW hn1 hnN
  have hsing : (1 : ℝ) ≤ ModelCount.sing Q0 n := by
    rw [ModelCount.sing_eq]
    exact ModelCount.singSeries_ge_one Q0 n hQ hn1 (even_iff_two_dvd.mp hev)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := (abs_le.mp happ).1
  have h2 : (n : ℝ) * 1 ≤ (n : ℝ) * ModelCount.sing Q0 n :=
    mul_le_mul_of_nonneg_left hsing hn0
  linarith

theorem modelL2Bound : ModelL2Bound := by
  intro Q0 N Wm _ hW
  have happ := ModelCount.model_l2_approx Q0 N Wm hW
  rw [ModelCount.sing_zero] at happ
  have h1 := (abs_le.mp happ).2
  have h2 : (0 : ℝ) ≤ ((Q0 : ℝ) * Wm) ^ 2 := sq_nonneg _
  linarith

theorem modelDiffLower : ModelDiffLower := by
  intro Q0 N h Wm hQ hW hh1 hhN hev
  have happ := ModelCount.subCount_model_approx Q0 N h Wm hW hhN
  have hsing : (1 : ℝ) ≤ ModelCount.sing Q0 h := by
    rw [ModelCount.sing_eq]
    exact ModelCount.singSeries_ge_one Q0 h hQ hh1 (even_iff_two_dvd.mp hev)
  have hT : (0 : ℝ) ≤ (N : ℝ) - h := sub_nonneg.mpr (by exact_mod_cast hhN)
  have h1 := (abs_le.mp happ).1
  have h2 : ((N : ℝ) - h) * 1 ≤ ((N : ℝ) - h) * ModelCount.sing Q0 h :=
    mul_le_mul_of_nonneg_left hsing hT
  have h3 : (0 : ℝ) ≤ ((Q0 : ℝ) * Wm) ^ 2 := sq_nonneg _
  linarith

theorem selbergGLog : SelbergGLog :=
  ⟨3, by norm_num, fun Q0 hQ => ModelCount.selbergG_le Q0 hQ⟩

end Goldbach
