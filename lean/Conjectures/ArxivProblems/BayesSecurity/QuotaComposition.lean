import Conjectures.ArxivProblems.BayesSecurity.QuotaSweep
import Conjectures.ArxivProblems.BayesSecurity.Machines

/- Adapted for Goldbach from Open Math Agents PR 57989 by @theterabites.
   Apache License 2.0, see LICENSE. -/

theorem OMA.QuotaComposition : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H3 := by
  intro build otSweep extract hb ho hx
  exact PolyTimeLib.isPolyTime_comp
    (PolyTimeLib.isPolyTime_pairId (PolyTimeLib.isPolyTime_comp hb ho)) hx
