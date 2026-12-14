import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelMajorAux1
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelMajorAux2
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelMajorAux3

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ModelMajor (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace ModelMajor

end ModelMajor

open ModelMajor

theorem modelMajorArcBound : ModelMajorArcBound := by
  obtain ⟨C, hC, h⟩ := modelMajorArcBoundSharp
  refine ⟨C, hC, ?_⟩
  intro Q0 q a N β Wm hQ0 hq hcop hN hW hβ
  have hWm : 0 ≤ Wm := (abs_nonneg _).trans (hW 0)
  refine (h Q0 q a N β Wm hQ0 hq hcop hN hW hβ).trans ?_
  have hA : 0 ≤ (Q0 : ℝ) / q := div_nonneg (Nat.cast_nonneg Q0) (Nat.cast_nonneg q)
  have hB : 0 ≤ (N : ℝ) * |β| := mul_nonneg (Nat.cast_nonneg N) (abs_nonneg β)
  have hCW : 0 ≤ C * Wm := mul_nonneg hC.le hWm
  apply mul_le_mul_of_nonneg_left _ hCW
  nlinarith [mul_nonneg hB hA]

end Goldbach
