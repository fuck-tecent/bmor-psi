import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps034.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps034 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_135 136 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_136_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_135 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_136_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_144 145 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_145_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_145_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_145_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_145_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_136_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_145_1)
