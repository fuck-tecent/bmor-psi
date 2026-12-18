import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps027.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps027 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_76 77 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_77_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_77_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_77_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_77_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_83 84 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_84_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_83 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_84_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_77_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_84_0)
