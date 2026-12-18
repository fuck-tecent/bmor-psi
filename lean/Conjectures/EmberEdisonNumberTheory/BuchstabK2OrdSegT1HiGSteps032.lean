import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps032.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps032 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_116 117 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_117_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_116 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_117_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_125 126 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_126_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_126_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_126_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_126_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_117_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_126_1)
