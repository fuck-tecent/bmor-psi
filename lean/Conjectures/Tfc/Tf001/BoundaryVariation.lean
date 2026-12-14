import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf001.GeneralRestorationVariation

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Ground minimality and the two normalized shell variations

F024 translates the source S1c/S3c/S4b consumers. The families below are actual
original L2/Lq profiles, compared after their exact spatial restoration against
the original full-real own-P ground state. Normalized local/interaction cost
limits are explicit hypotheses: their shell-specific proofs belong to F020-F023.
No boundary existence, original shell jet, or complete J-STRICT is asserted here.
-/

noncomputable section

open Filter
open scoped Topology

namespace TfcTf000

/-- A genuine original competitor family has a nonnegative limiting restored
first variation. No stationarity or equation is required of the competitors. -/
theorem IsGroundState.normalized_first_variation_nonnegative
    {params : Parameters} {u : Profile params.N} (hu : IsGroundState params u)
    {ι : Type*} {L : Filter ι} [NeBot L]
    {w : ι → Profile params.N} {m : ι → ℝ} {c d : ℝ}
    (hw : ∀ᶠ i in L, AdmissibleFunction params (w i) ∧ NonzeroAE (w i))
    (hmpos : ∀ᶠ i in L, 0 < m i) (hm : Tendsto m L (𝓝 0))
    (hC : Tendsto (fun i => (localEnergy params (w i) - localEnergy params u) / m i)
      L (𝓝 c))
    (hD : Tendsto (fun i => (interaction params (w i) - interaction params u) / m i)
      L (𝓝 d)) :
    0 ≤ c - d / (2 * params.p) := by
  have hp := hu.isAdmissible
  have hP : Restoration.scalarPohozaev (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = 0 := by
    simpa only [Restoration.scalarPohozaev, pohozaev_eq_localEnergy] using
      hu.isPohozaevCompetitor.2.2
  have hDpos := hu.isPohozaevCompetitor.interaction_pos hp
  have hJbase : Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = energy params u := by
    rw [Restoration.restoredEnergy,
      Restoration.restoringRatio_eq_one_at_constraint hp.N_pos_real hp.alpha_pos
        hp.p_pos hDpos hP, Real.one_rpow, mul_one,
      hu.isPohozaevCompetitor.energy_eq_local hp]
  have hlimit := Restoration.restoredEnergy_normalized_first_variation
    hp.N_pos_real hp.alpha_pos hp.p_pos hu.localEnergy_pos hDpos hP
    hm (hmpos.mono fun _ hi => hi.ne') hC hD
  rw [hJbase] at hlimit
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
  filter_upwards [hw, hmpos] with i hwi hmi
  exact div_nonneg (sub_nonneg.mpr (hu.le_restored_energy hwi.1 hwi.2)) hmi.le

/-- The scalar boundary conclusion consumed by the actual original ground and
two admissible profile families, with every as-yet-unpaid shell jet explicit. -/
theorem IsGroundState.boundary_law_of_original_family_cost_limits
    {params : Parameters} {u : Profile params.N} (hu : IsGroundState params u)
    (hp2 : 2 < params.p) {lam V : ℝ} (hlam : 0 < lam)
    (hV : V = BoundaryScalar.boundaryNonlinearity params.p params.q lam)
    {ι : Type*} {L : Filter ι} [NeBot L]
    {wminus wplus : ι → Profile params.N} {mminus mplus : ι → ℝ}
    (hwminus : ∀ᶠ i in L, AdmissibleFunction params (wminus i) ∧ NonzeroAE (wminus i))
    (hwplus : ∀ᶠ i in L, AdmissibleFunction params (wplus i) ∧ NonzeroAE (wplus i))
    (hmminuspos : ∀ᶠ i in L, 0 < mminus i)
    (hmpluspos : ∀ᶠ i in L, 0 < mplus i)
    (hmminus : Tendsto mminus L (𝓝 0)) (hmplus : Tendsto mplus L (𝓝 0))
    (hCminus : Tendsto
      (fun i => (localEnergy params (wminus i) - localEnergy params u) / mminus i)
      L (𝓝 (-BoundaryScalar.localCost params.q lam)))
    (hCplus : Tendsto
      (fun i => (localEnergy params (wplus i) - localEnergy params u) / mplus i)
      L (𝓝 (BoundaryScalar.localCost params.q lam)))
    (hDminus : Tendsto
      (fun i => (interaction params (wminus i) - interaction params u) / mminus i)
      L (𝓝 (-2 * V * lam ^ params.p)))
    (hDplus : Tendsto
      (fun i => (interaction params (wplus i) - interaction params u) / mplus i)
      L (𝓝 (2 * V * lam ^ params.p))) :
    lam ^ (params.q - 2) = params.q * (params.p - 2) / (2 * (params.q - params.p)) ∧
    lam = BoundaryScalar.jumpValue params.p params.q ∧
    lam = (params.q / 2) ^ (1 / (params.q - 2)) *
      BoundaryScalar.lambdaStar params.p params.q ∧
    BoundaryScalar.lambdaStar params.p params.q < lam ∧
    0 < deriv (BoundaryScalar.boundaryNonlinearity params.p params.q) lam := by
  have hinner := hu.normalized_first_variation_nonnegative
    hwminus hmminuspos hmminus hCminus hDminus
  have houter := hu.normalized_first_variation_nonnegative
    hwplus hmpluspos hmplus hCplus hDplus
  have hminus : -BoundaryScalar.localCost params.q lam -
      (-2 * V * lam ^ params.p) / (2 * params.p) =
      -BoundaryScalar.localCost params.q lam + V * lam ^ params.p / params.p := by
    field_simp [hu.isAdmissible.p_pos.ne']
    ring
  have hplus : BoundaryScalar.localCost params.q lam -
      (2 * V * lam ^ params.p) / (2 * params.p) =
      BoundaryScalar.localCost params.q lam - V * lam ^ params.p / params.p := by
    field_simp [hu.isAdmissible.p_pos.ne']
  rw [hminus] at hinner
  rw [hplus] at houter
  exact BoundaryScalar.boundary_scalar_chain hp2 hu.isAdmissible.q_gt_p
    hlam hV hinner houter

end TfcTf000
