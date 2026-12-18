import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps036.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps036 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_155 156 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_156_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_156_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_156_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_156_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_167 168 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_168_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_167 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_168_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_156_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_168_0)
