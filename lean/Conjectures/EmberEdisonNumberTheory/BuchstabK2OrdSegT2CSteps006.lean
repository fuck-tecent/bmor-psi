import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps006.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps006 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) (155 - 153) (153 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_153 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_155) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) (170 - 168) (168 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_168 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_170)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.cstep_155) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.cstep_170)
