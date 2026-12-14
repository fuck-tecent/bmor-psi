import Main
import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseAnalyticPremise

/-
Pure-GRH analytic error of the coarse plain-linear slab.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError :
    (∀ (gs : BuchstabSwitchingK2.FiniteSlabs.CoarseSharedGrids)
    (trajs : List BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTraj)
    (envTab : BuchstabSwitchingK2.FiniteSlabs.CoarseEnvTab)
    (envs : List BuchstabSwitchingK2.FiniteSlabs.CoarseEnvEntry),
  BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise →
  BuchstabSwitchingK2.FiniteSlabs.checkCoarseSharedGrids gs = true →
  (∀ t ∈ trajs, BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTrajValid gs t) →
  envTab.size = envs.length →
  BuchstabSwitchingK2.FiniteSlabs.checkCoarseEnvList gs envTab 0 envs = true →
  ∀ (c : BuchstabSwitchingK2.FiniteSlabs.CoarseCellCertDP)
      (g gDp : BuchstabSwitchingK2.FiniteSlabs.CoarsePrimeGrid)
      (traj : BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTraj)
      (N : ℕ),
    BuchstabSwitchingK2.FiniteSlabs.checkCoarseCellDP gs trajs envTab c = true →
    c.b ≤ 57600 →
    300 ≤ c.zBin * c.step →
    (∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep →
      3 * c.b ≤ 5 * gr.maxBin * gr.step) →
    BuchstabSwitchingK2.FiniteSlabs.findCoarseGrid gs c.step = some g →
    BuchstabSwitchingK2.FiniteSlabs.findCoarseGrid gs c.dpStep = some gDp →
    BuchstabSwitchingK2.FiniteSlabs.findDpTraj trajs c.dpStep = some traj →
    5 * c.ordCap * c.step + 5 * gDp.head.thetaCap ≤ 3 * c.a →
    c.b < (c.zBin + 3 * c.yBin) * c.step →
    Even N →
    (c.a : ℝ) ≤ Real.log (N : ℝ) →
    Real.log (N : ℝ) ≤ (c.b : ℝ) →
    ∃ volNorm : ℝ, 0 < volNorm ∧
      ((c.netMarginLo : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.SCALE : ℝ)) ≤
        (∑ p ∈ (Finset.range N).filter
            (fun p => p.Prime ∧ 2 ≤ N - p ∧ ArithmeticFunction.cardFactors (N - p) ≤ 2),
          (1 - (p : ℝ) / (N : ℝ))) / (((N : ℝ) / 2) * volNorm)) := by
  intro gs trajs envTab envs hGRH hGrids hTrajs hEnvSz hEnvs c g gDp traj N
    hok hRight hZ300 hGridMax hfg hfgDp hftr hcap hzy3 hEven hlo hhi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ordLo, swHi, _, _, _, _, hord, hsw, hnet_eq⟩ :=
    BuchstabSwitchingK2.FiniteSlabs.checkCoarseCellDP_unpack hok
  rcases BuchstabSwitchingK2.FiniteSlabs.coarseLinearAnalyticPremise_of_grh gs trajs envTab envs
      hGRH hGrids hTrajs hEnvSz hEnvs c g gDp traj ordLo swHi N
      hok hRight hZ300 hGridMax hfg hfgDp hftr hcap hzy3 hEven hlo hhi hord hsw with
    ⟨volNorm, hvol, hscore⟩
  refine ⟨volNorm, hvol, ?_⟩
  have hsub_cast : (ordLo : ℝ) - (swHi : ℝ) = (c.netMarginLo : ℝ) := by
    rw [hnet_eq]; push_cast; rfl
  have hscoreFinal : ((c.netMarginLo : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.SCALE : ℝ)) ≤
      BuchstabSwitchingK2.FiniteSlabs.linearGoodChenScore N volNorm := by
    change ((ordLo : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.SCALE : ℝ) -
      (swHi : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.SCALE : ℝ)) ≤
        BuchstabSwitchingK2.FiniteSlabs.linearGoodChenScore N volNorm at hscore
    rw [← sub_div, hsub_cast] at hscore
    exact hscore
  simpa [BuchstabSwitchingK2.FiniteSlabs.linearGoodChenScore] using hscoreFinal
