import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass288To292.MassShard

/-- Fixed-point mass outputs of elementary bins 288 through 292 in the K2 middle range. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass288To292 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.evalMassShardRange 288 292 =
      [3477051682002486497814547433051065, 3469816694086138387352680054442825,
      3453809130534247193908557362404900, 3440629296035268974402290245884975,
      3431120235107376421756467656891241] :=
  BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.cert_MassS08
