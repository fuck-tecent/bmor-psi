import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps035.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps035 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_144 145 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_145_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_145_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_145_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_145_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_155 156 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_156_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_155 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_156_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_145_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_156_0)
