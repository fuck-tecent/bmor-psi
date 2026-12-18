import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass282To287.MassShard

/-- Fixed-point mass outputs of elementary bins 282 through 287 in the K2 middle range. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryMass282To287 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.evalMassShardRange 282 287 =
      [3550740846210033353112635604187329, 3540225897540787827686594383495941,
      3527359791031044727581145761097108, 3512238277838364506456543532437495,
      3504136522611694590193615016247170, 3488533484558380120691967099776947] :=
  BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.cert_MassS07
