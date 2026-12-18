import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass293To297.MassShard

/-- Fixed-point mass outputs of elementary bins 293 through 297 in the K2 middle range. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass293To297 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.evalMassShardRange 293 297 =
      [3416446304153341372074289131163295, 3409184153331555771497366927469211,
      3393967302541500219688627658638034, 3385977223737307745619401920855252,
      3371952977427918944386096396841868] :=
  BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.cert_MassS09
