import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass302To303.MassShard

/-- Fixed-point mass outputs of elementary bins 302 through 303 in the K2 middle range. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass302To303 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.evalMassShardRange 302 303 =
      [3315422559015931301570104263105425, 3305248528001499123482940665640422] :=
  BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.cert_MassS11
