import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps037.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps037 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_167 168 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_168_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_168_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_168_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_168_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_179 180 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_180_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_179 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_180_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_168_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_180_0)
