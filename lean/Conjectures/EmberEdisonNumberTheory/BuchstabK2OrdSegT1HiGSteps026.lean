import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps026.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps026 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_70 71 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_71_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_71_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_71_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_71_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_76 77 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_77_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_77_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_77_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_77_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_71_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_77_1)
