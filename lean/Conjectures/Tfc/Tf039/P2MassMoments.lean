import Conjectures.Tfc.Tf000.ConstraintConsequences
import Conjectures.Tfc.Tf000.FixedCostInteraction
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Original quadratic ground moments

Steps 1 and the parameter identities for Steps 2--3 of the existing
U-P2-MASS consumer.  The original Gamma kernel, real L2/Lq class and
full own-P minimum are the imported TfcTf000 definitions.  No mass is prescribed.
This file does not prove uniqueness or a height-interpolation theorem.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

/-- The probability entropy exponent, with the original real q. -/
def entropyExponent (params : Parameters) : ℝ := params.q / 2

/-- The local-moment exponent of the sharp quadratic quotient. -/
def beta (params : Parameters) : ℝ :=
  2 * ((params.N : ℝ) - params.alpha) / ((params.N : ℝ) * (params.q - 2))

/-- The mass exponent of the sharp quadratic quotient. -/
def massExponent (params : Parameters) : ℝ :=
  1 + params.alpha / (params.N : ℝ) - beta params

/-- Both excluded source endpoints are retained: q=4 and N=1 are allowed. -/
theorem parameters_admissible {params : Parameters} (hN : 1 ≤ params.N)
    (ha : 0 < params.alpha) (haN : params.alpha < (params.N : ℝ))
    (hp : params.p = 2) (hq : 4 ≤ params.q) : params.IsAdmissible := by
  have hNr : (0 : ℝ) < params.N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNa : 0 < (params.N : ℝ) + params.alpha := by positivity
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [hp, div_lt_iff₀ hNr]
    linarith
  · rw [hp]
    apply lt_of_lt_of_le _ hq
    rw [div_lt_iff₀ hNa]
    nlinarith

theorem entropyExponent_ge_two {params : Parameters} (hq : 4 ≤ params.q) :
    2 ≤ entropyExponent params := by
  unfold entropyExponent
  linarith

theorem beta_pos {params : Parameters} (hparams : params.IsAdmissible) :
    0 < beta params := by
  unfold beta
  exact div_pos (mul_pos two_pos (sub_pos.mpr hparams.alpha_lt_N))
    (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))

theorem beta_lt_one {params : Parameters} (hparams : params.IsAdmissible)
    (hq : 4 ≤ params.q) : beta params < 1 := by
  unfold beta
  rw [div_lt_one (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))]
  have hN := hparams.N_pos_real
  have ha := hparams.alpha_pos
  nlinarith

theorem massExponent_pos {params : Parameters} (hparams : params.IsAdmissible)
    (hq : 4 ≤ params.q) : 0 < massExponent params := by
  have hb := beta_lt_one hparams hq
  have ha := div_pos hparams.alpha_pos hparams.N_pos_real
  unfold massExponent
  linarith

theorem exponents_dilation {params : Parameters} (hparams : params.IsAdmissible) :
    (params.N : ℝ) * (massExponent params + beta params) =
      (params.N : ℝ) + params.alpha := by
  unfold massExponent
  field_simp [hparams.N_pos_real.ne']
  ring

theorem exponents_amplitude {params : Parameters} (hparams : params.IsAdmissible) :
    2 * massExponent params + params.q * beta params = 4 := by
  unfold massExponent beta
  field_simp [hparams.N_pos_real.ne', (sub_pos.mpr hparams.q_gt_two).ne']
  ring

theorem ground_localLq_eq_beta_interaction {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp : params.p = 2) :
    localLq params.q u = params.q * beta params / 4 * interaction params u := by
  have hqne := hu.isAdmissible.q_pos.ne'
  have hNne := hu.isAdmissible.N_pos_real.ne'
  have hq2ne := (sub_pos.mpr hu.isAdmissible.q_gt_two).ne'
  have hcost := hu.isPohozaevCompetitor.cost_balance
  rw [hp] at hcost
  unfold localEnergy at hcost
  have hclear : 2 * (params.N : ℝ) * params.q * massL2 u +
      4 * (params.N : ℝ) * localLq params.q u =
      params.q * ((params.N : ℝ) + params.alpha) * interaction params u := by
    field_simp [hqne] at hcost
    nlinarith [hcost]
  have hneh := hu.isSolution.nehari hu.isAdmissible
  have hB : 2 * (params.N : ℝ) * (params.q - 2) * localLq params.q u =
      params.q * ((params.N : ℝ) - params.alpha) * interaction params u := by
    linear_combination -hclear - 2 * (params.N : ℝ) * params.q * hneh
  unfold beta
  field_simp [hNne, hq2ne]
  nlinarith [hB]

theorem ground_massL2_eq_interaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) :
    massL2 u = (1 - params.q * beta params / 4) * interaction params u := by
  have hB := ground_localLq_eq_beta_interaction hu hp
  have hneh := hu.isSolution.nehari hu.isAdmissible
  nlinarith

theorem ground_energy_eq_interaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) :
    energy params u = params.alpha * interaction params u / (4 * (params.N : ℝ)) := by
  have hcost := hu.isPohozaevCompetitor.cost_balance
  rw [hp] at hcost
  rw [energy_eq_localEnergy, hp]
  field_simp [hu.isAdmissible.N_pos_real.ne']
  nlinarith [hcost]

/-- This is a consumer of the existing common-moment proofs, not a new
definition of a ground or a premise of prescribed common mass. -/
theorem original_common_moments {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    energy params u = energy params v ∧
      interaction params u = interaction params v ∧
      massL2 u = massL2 v ∧ localLq params.q u = localLq params.q v :=
  ⟨hu.common_energy hv, hu.common_interaction hv,
    hu.common_massL2 hv, hu.common_localLq hv⟩

end TfcTf000.P2Mass
