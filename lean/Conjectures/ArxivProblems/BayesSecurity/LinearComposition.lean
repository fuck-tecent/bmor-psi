import Conjectures.ArxivProblems.BayesSecurity.LinearFeasibility
import Conjectures.ArxivProblems.BayesSecurity.Machines

/- Adapted for Goldbach from Open Math Agents PR 43388 by @3e3dev.
   Apache License 2.0, see LICENSE. -/

theorem OMA.LinearComposition : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H1_R1.H3 := by
  intro perturb ellip round hp he hr
  exact PolyTimeLib.isPolyTime_comp
    (PolyTimeLib.isPolyTime_pairId (PolyTimeLib.isPolyTime_comp hp he)) hr
