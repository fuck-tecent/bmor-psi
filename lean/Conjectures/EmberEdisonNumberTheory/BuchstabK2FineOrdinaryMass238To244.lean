import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass238To244.MassShard

/-- Fixed-point mass outputs of elementary bins 238 through 244 in the K2 middle range. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass238To244 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.evalMassShardRange 238 244 =
      [4209008130307071421883191305777517, 4172944169397717616886387316813777,
      4206553807540264754452109794477611, 4144110765934374521428913266541622,
      4135396307954055248554649778345075, 4126574592716404697583834196658875,
      4103303440913700216264021422611979] :=
  BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.cert_MassS03
