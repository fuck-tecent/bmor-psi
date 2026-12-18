import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps020.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps020 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_40 41 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_41_5.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_41_6 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_41_5 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_41_6) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_44 45 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_45_4.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_45_5 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_45_4 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_45_5)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_41_6) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_45_5)
