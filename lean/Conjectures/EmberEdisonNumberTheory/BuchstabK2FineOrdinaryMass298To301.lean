import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass298To301.MassShard

/-- Fixed-point mass outputs of elementary bins 298 through 301 in the K2 middle range. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass298To301 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.evalMassShardRange 298 301 =
      [3358921907624301869240514583184451, 3351851895869447335035431107131250,
      3338197719108038714277083586894801, 3329200825559048087445045711654524] :=
  BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.cert_MassS10
