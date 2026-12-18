import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps028.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps028 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_83 84 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_84_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_84_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_84_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_84_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_90 91 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_91_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_91_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_91_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_91_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_84_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_91_1)
