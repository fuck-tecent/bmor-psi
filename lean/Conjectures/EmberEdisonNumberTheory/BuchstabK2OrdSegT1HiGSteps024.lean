import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps024.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps024 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_58 59 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_59_4.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_59_5 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_59_4 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_59_5) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_64 65 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_65_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_65_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_65_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_65_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_59_5) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_65_1)
