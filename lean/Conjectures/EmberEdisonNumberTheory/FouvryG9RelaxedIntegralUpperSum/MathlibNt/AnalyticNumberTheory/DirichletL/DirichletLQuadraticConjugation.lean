import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLConditionalValueSeries
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLPrimitiveRootNumberNorm

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticConjugation (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open Complex Finset Filter Set
open scoped Topology

namespace DirichletCharacter

open DirichletLAbelWeightVariation DirichletLConditionalValueSeries

variable {q : ℕ} [NeZero q]

omit [NeZero q] in

lemma star_eq_self_of_sq_eq_one (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) :
    star χ = χ := by
  rw [MulChar.star_eq_inv, (MulChar.isQuadratic_iff_sq_eq_one.mpr hquad).inv]

omit [NeZero q] in
private lemma conj_character_apply_of_sq_eq_one
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (k : ℕ) :
    (starRingEnd ℂ) (χ k) = χ k := by
  have h := congrArg (fun ψ : DirichletCharacter ℂ q => ψ k)
    (star_eq_self_of_sq_eq_one χ hquad)
  simpa using h

private lemma conj_cpowWeight (s : ℂ) (k : ℕ) :
    (starRingEnd ℂ) (cpowWeight s k) = cpowWeight ((starRingEnd ℂ) s) k := by
  unfold cpowWeight
  have harg : ((k : ℂ)).arg ≠ Real.pi := by
    change (((k : ℝ) : ℂ)).arg ≠ Real.pi
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact ne_of_lt Real.pi_pos
  simpa using (Complex.cpow_conj (k : ℂ) (-s) harg).symm

omit [NeZero q] in

lemma conj_sum_range_cpowWeight_character_of_sq_eq_one
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (s : ℂ) (n : ℕ) :
    (starRingEnd ℂ) (∑ k ∈ range n, cpowWeight s k * χ k) =
      ∑ k ∈ range n, cpowWeight ((starRingEnd ℂ) s) k * χ k := by
  rw [map_sum]
  apply sum_congr rfl
  intro k hk
  rw [map_mul, conj_cpowWeight, conj_character_apply_of_sq_eq_one χ hquad k]

theorem LFunction_conj_eq_conj_LFunction_of_sq_eq_one
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hquad : χ ^ 2 = 1)
    (s : ℂ) (hs : 0 < s.re) :
    χ.LFunction ((starRingEnd ℂ) s) = (starRingEnd ℂ) (χ.LFunction s) := by
  have hsc : 0 < ((starRingEnd ℂ) s).re := by simpa using hs
  have hleft := tendsto_sum_range_orderedValueSeries χ hχ ((starRingEnd ℂ) s) hsc
  have hright0 := tendsto_sum_range_orderedValueSeries χ hχ s hs
  have hright :
      Tendsto (fun n : ℕ => (starRingEnd ℂ) (∑ k ∈ range n, cpowWeight s k * χ k)) atTop
        (𝓝 ((starRingEnd ℂ) (orderedValueSeries χ hχ s hs))) :=
    (Complex.continuous_conj.tendsto (orderedValueSeries χ hχ s hs)).comp hright0
  have hright' :
      Tendsto (fun n : ℕ => ∑ k ∈ range n, cpowWeight ((starRingEnd ℂ) s) k * χ k) atTop
        (𝓝 ((starRingEnd ℂ) (orderedValueSeries χ hχ s hs))) := by
    refine (tendsto_congr' (Eventually.of_forall fun n => ?_)).mp hright
    exact conj_sum_range_cpowWeight_character_of_sq_eq_one χ hquad s n
  have hordered :
      orderedValueSeries χ hχ ((starRingEnd ℂ) s) hsc =
        (starRingEnd ℂ) (orderedValueSeries χ hχ s hs) :=
    tendsto_nhds_unique hleft hright'
  rw [orderedValueSeries_eq_LFunction_of_re_pos χ hχ ((starRingEnd ℂ) s) hsc,
    orderedValueSeries_eq_LFunction_of_re_pos χ hχ s hs] at hordered
  exact hordered

theorem LFunction_ofReal_im_eq_zero_of_sq_eq_one
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hquad : χ ^ 2 = 1)
    (β : ℝ) (hβ : 0 < β) :
    (χ.LFunction (β : ℂ)).im = 0 := by
  have hs : 0 < ((β : ℂ).re) := by simpa using hβ
  have h := LFunction_conj_eq_conj_LFunction_of_sq_eq_one χ hχ hquad (β : ℂ) hs
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

end DirichletCharacter
