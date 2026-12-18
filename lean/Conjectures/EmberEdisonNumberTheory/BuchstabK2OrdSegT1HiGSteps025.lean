import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps025.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps025 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_64 65 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_65_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_65_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_65_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_65_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_70 71 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_71_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_71_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_71_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_71_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_65_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_71_1)
