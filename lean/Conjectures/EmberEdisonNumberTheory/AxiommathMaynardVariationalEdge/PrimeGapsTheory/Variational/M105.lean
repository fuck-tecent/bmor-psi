import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardVariationalEdge.PrimeGapsTheory.Variational.MkVerified

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Variational.M105 (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open scoped Nat

open MeasureTheory EuclideanSpace
open scoped RealInnerProductSpace

namespace PrimeGaps

noncomputable def Vclm (k : ℕ) (m : Fin k) :
    Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1))) →L[ℝ] Lp ℝ 2 (volume (α := EuclideanSpace ℝ (Fin (k - 1)))) :=
  Lp.integralVarCLM m isClosed_scaledStdSimplex.measurableSet
    (.of_isCompact isCompact_scaledStdSimplex)

theorem J_eq_normSq (k : ℕ) (m : Fin k) (f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1)))) :
    PrimeGaps.J m f = ‖Vclm k m f‖ ^ 2 := by
  rw [PrimeGaps.J_apply, PrimeGaps.JBilinCLM, EuclideanSpace.tonelliBilinCLM]
  simp only [ContinuousLinearMap.bilinearComp_apply, coe_innerSL_apply]
  rw [real_inner_self_eq_norm_sq]
  rfl

theorem J_le_opNorm (k : ℕ) (m : Fin k) (f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1)))) :
    PrimeGaps.J m f ≤ ‖Vclm k m‖ ^ 2 * ‖f‖ ^ 2 := by
  rw [J_eq_normSq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Vclm k m).le_opNorm f) 2

end PrimeGaps
