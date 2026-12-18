import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps021.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps021 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_44 45 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_45_5.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_45_6 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_45_5 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_45_6) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_48 49 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_49_6.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_49_7 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_49_6 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_49_7)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_45_6) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_49_7)
