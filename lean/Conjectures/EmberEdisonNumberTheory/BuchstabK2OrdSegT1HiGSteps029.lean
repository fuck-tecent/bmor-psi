import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps029.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps029 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_90 91 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_91_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_91_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_91_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_91_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_98 99 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_99_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_99_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_99_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_99_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_91_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_99_1)
