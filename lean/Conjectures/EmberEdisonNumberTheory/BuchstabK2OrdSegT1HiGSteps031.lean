import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps031.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps031 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_106 107 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_107_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_107_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_107_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_107_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_115 116 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_116_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_116_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_116_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_116_2)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_107_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_116_2)
