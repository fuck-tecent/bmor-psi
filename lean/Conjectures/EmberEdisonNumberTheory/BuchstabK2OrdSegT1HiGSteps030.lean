import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps030.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps030 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_98 99 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_99_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_99_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_99_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_99_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_106 107 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_107_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_107_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_107_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_107_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_99_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_107_1)
