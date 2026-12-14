import Mathlib.MeasureTheory.Function.L2Space
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.Analysis.Simplex
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardVariationalEdge.PrimeGapsTheory.Analysis.Tonelli.LpEuclidean

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Analysis.IntegralOperators (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open ENNReal MeasureTheory Measure EuclideanSpace Finset

theorem MeasureTheory.norm_LpToLpRestrictCLM_le
    {X F : Type*} [MeasurableSpace X] {𝕜 : Type} [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set X} {f : Lp F p μ} :
    ‖LpToLpRestrictCLM X F 𝕜 μ p s f‖ ≤ ‖f‖ := norm_Lp_toLp_restrict_le _ _

noncomputable def EuclideanSpace.tonelliBilinCLM {k : ℕ} (m : Fin k) {S : Set (EuclideanSpace ℝ (Fin (k)))}
    (hMS : MeasurableSet S) (hS : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume) :
    Lp ℝ 2 (volume.restrict S) →L[ℝ] Lp ℝ 2 (volume.restrict S) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (Lp.integralVarCLM m hMS hS) (Lp.integralVarCLM m hMS hS)

namespace PrimeGaps

open scoped Pointwise

noncomputable def JEpsBilinCLM {k : ℕ} (ε : ℝ) (m : Fin k) :
    Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) ( 1 + ε)))) →L[ℝ] Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) ( 1 + ε)))) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp
    ((LpToLpRestrictCLM _ _ _ _ _ (EuclideanSpace.scaledStdSimplex (k - 1) ( 1 - ε))).comp (Lp.integralVarCLM m
      isClosed_scaledStdSimplex.measurableSet (.of_isCompact isCompact_scaledStdSimplex)))
    ((LpToLpRestrictCLM _ _ _ _ _ (EuclideanSpace.scaledStdSimplex (k - 1) ( 1 - ε))).comp (Lp.integralVarCLM m
      isClosed_scaledStdSimplex.measurableSet (.of_isCompact isCompact_scaledStdSimplex)))

noncomputable def JEps {k : ℕ} (ε : ℝ) (m : Fin k) :
    QuadraticForm ℝ (Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) ( 1 + ε))))) :=
  (JEpsBilinCLM ε m).toBilinForm.toQuadraticMap

theorem JEps_coe {k : ℕ} {ε : ℝ} (m : Fin k) : ⇑(JEps ε m) = (fun f ↦ JEpsBilinCLM ε m f f) := rfl

theorem JEps_apply {k : ℕ} {ε : ℝ} (m : Fin k) (f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) ( 1 + ε))))) :
    JEps ε m f = JEpsBilinCLM ε m f f := rfl

theorem continuous_JEps {k : ℕ} {ε : ℝ} (m : Fin k) : Continuous (JEps ε m) := by
  rw [JEps_coe]
  fun_prop

noncomputable def JBilinCLM {k : ℕ} (m : Fin k) :
    Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1))) →L[ℝ] Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1))) →L[ℝ] ℝ :=
  tonelliBilinCLM m isClosed_scaledStdSimplex.measurableSet <|
    .of_isCompact isCompact_scaledStdSimplex

noncomputable def J {k : ℕ} (m : Fin k) : QuadraticForm ℝ (Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1)))) :=
  (JBilinCLM m).toBilinForm.toQuadraticMap

theorem J_coe {k : ℕ} (m : Fin k) : ⇑(J m) = (fun f ↦ JBilinCLM m f f) := rfl

theorem J_apply {k : ℕ} (m : Fin k) (f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1)))) :
    J m f = JBilinCLM m f f := rfl

theorem continuous_J {k : ℕ} (m : Fin k) : Continuous (J m) := by
  rw [J_coe]
  fun_prop

noncomputable def M (k : ℕ) : ℝ := ⨆ f, (∑ m : Fin k, J m f) / ‖f‖ ^ 2

noncomputable def MEps (k : ℕ) (ε : ℝ) : ℝ := ⨆ f, (∑ m : Fin k, JEps ε m f) / ‖f‖ ^ 2

noncomputable def r (θ : ℝ) (k : ℕ) : ℕ := ⌈θ * M k / 2⌉₊

theorem JEps_nonneg {k : ℕ} {ε : ℝ} {m : Fin k} {f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) ( 1 + ε))))} :
    0 ≤ JEps ε m f := by simp [JEps_apply, JEpsBilinCLM]

theorem JEps_le {k : ℕ} {ε : ℝ} {m : Fin k} {f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) ( 1 + ε))))} :
    JEps ε m f ≤ 2 * max 0 (1 + ε) * ‖f‖ ^ 2 := by
  simp only [JEps_apply, JEpsBilinCLM, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, coe_innerSL_apply, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_real_eq_id, id_eq]
  grw [norm_LpToLpRestrictCLM_le, Lp.norm_integralVarCLM_le 2, ← ENNReal.toReal_rpow,
    essSupSnd_le_of_subset_closedBall scaledStdSimplex_subset_closedBall]
  · rw [mul_pow]
    simp [← Real.rpow_mul_natCast, toReal_ofReal', max_comm]
  · exact (mul_lt_top ofNat_lt_top ofReal_lt_top).ne

theorem J_nonneg {k : ℕ} {m : Fin k} {f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1)))} :
    0 ≤ J m f := by simp [J_apply, JBilinCLM, tonelliBilinCLM]

theorem J_le {k : ℕ} {m : Fin k} {f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1)))} : J m f ≤ 2 * ‖f‖ ^ 2 := by
  simp only [J_apply, JBilinCLM, tonelliBilinCLM, ContinuousLinearMap.bilinearComp_apply,
    coe_innerSL_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq]
  grw [Lp.norm_integralVarCLM_le 2,
    essSupSnd_le_of_subset_closedBall scaledStdSimplex_subset_closedBall]
  · rw [mul_pow, ← toReal_rpow, ← Real.rpow_mul_natCast (by positivity)]
    simp
  · simp

theorem M_bounded_two_mul {k : ℕ} {f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1)))} :
    (∑ m : Fin k, J m f) / ‖f‖ ^ 2 ≤ 2 * k := by
  grw [J_le]
  by_cases! hf : ‖f‖ = 0
  · simp [hf]
  simp [← mul_assoc, hf, mul_comm]

theorem M_bounded {k : ℕ} : BddAbove (Set.range fun f ↦ (∑ m : Fin k, J m f) / ‖f‖ ^ 2) :=
  ⟨2 * k, Set.forall_mem_range.2 fun _ ↦ M_bounded_two_mul⟩

theorem M_ge {k : ℕ} {f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) 1)))} : (∑ m, J m f) / ‖f‖ ^ 2 ≤ M k :=
  le_ciSup M_bounded f

theorem M_nonneg {k : ℕ} : 0 ≤ M k := by simpa using M_ge (f := 0)

theorem M_le_two_mul {k : ℕ} : M k ≤ 2 * k := ciSup_le fun _ ↦ M_bounded_two_mul

theorem MEps_bounded_explicit {k : ℕ} {ε : ℝ} {f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) ( 1 + ε))))} :
    (∑ m : Fin k, JEps ε m f) / ‖f‖ ^ 2 ≤ 2 * max 0 (1 + ε) * k := by
  grw [JEps_le]
  by_cases! hf : ‖f‖ = 0
  · simpa [hf] using by positivity
  simp [← mul_assoc, hf, mul_comm]

theorem MEps_bounded {k : ℕ} {ε : ℝ} :
    BddAbove (Set.range fun f ↦ (∑ m : Fin k, JEps ε m f) / ‖f‖ ^ 2) :=
  ⟨2 * max 0 (1 + ε) * k, Set.forall_mem_range.2 fun _ ↦ MEps_bounded_explicit⟩

theorem MEps_ge {k : ℕ} {ε : ℝ} {f : Lp ℝ 2 (volume.restrict ((EuclideanSpace.scaledStdSimplex (k) ( 1 + ε))))} :
    (∑ m : Fin k, JEps ε m f) / ‖f‖ ^ 2 ≤ MEps k ε :=
  le_ciSup MEps_bounded f

theorem MEps_nonneg {k : ℕ} {ε : ℝ} : 0 ≤ MEps k ε := by simpa using MEps_ge (f := 0)

theorem MEps_le {k : ℕ} {ε : ℝ} : MEps k ε ≤ 2 * max 0 (1 + ε) * k :=
  ciSup_le fun _ ↦ MEps_bounded_explicit

end PrimeGaps
