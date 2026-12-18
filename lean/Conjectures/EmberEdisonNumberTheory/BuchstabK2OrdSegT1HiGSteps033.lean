import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps033.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps033 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_125 126 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_126_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_126_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_126_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_126_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_134 135 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_135_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_135_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_135_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_135_2)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_126_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_135_2)
