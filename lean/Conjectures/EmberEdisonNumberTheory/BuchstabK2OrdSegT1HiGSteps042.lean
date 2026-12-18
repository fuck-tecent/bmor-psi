import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps042.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps042 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 1962 (232 - 231) (231 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_231 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_232) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_227 228 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_228_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_228_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_228_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_228_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 1962 (264 - 263) (263 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_263 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_264)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gstep_232) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_228_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gstep_264))
