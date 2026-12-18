import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksRangeChecks.RangeChecks

/-!
Entry module for the range checks of the K2 ordinary-sieve assembly. The statement is the
conjunction of the five pure-kernel `decide +kernel` checks of `OrdinaryAllChunks` section 1,
written with the two helper predicates expanded so that it mentions only archived names.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksRangeChecks :
    (BuchstabSwitchingK2.FiniteSlabs.allChunksTo3685.all (fun ch =>
      ch.certs.all (fun c =>
        Nat.ble c.zBin (if c.stepInv == 16 then 76 else if c.stepInv == 8 then 174 else if c.stepInv == 4 then 132 else if c.stepInv == 2 then 170 else if c.stepInv == 1 then 348 else 0) &&
        (!(c.ordFoldPrime != 0) ||
          ((c.stepInv == 16 && c.ordFoldPrime == 47) ||
           (c.stepInv == 8 && (c.ordFoldPrime == 47 || c.ordFoldPrime == 19)))))) = true) ∧
    ((List.range 76).all (fun i =>
      (BuchstabSwitchingK2.FiniteSlabs.bins18For 16 (i + 1)).restCountHi == BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero) = true) ∧
    ((List.range 44).all (fun i =>
      (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 (i + 1)).restCountHi == BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero) = true) ∧
    (BuchstabSwitchingK2.FiniteSlabs.chunk01.certs.all (fun c =>
      (c.stepInv == 16 && Nat.ble c.zBin 76) || (c.stepInv == 8 && Nat.ble c.zBin 44)) = true) ∧
    (BuchstabSwitchingK2.FiniteSlabs.chunk02.certs.all (fun c => c.stepInv == 8 && Nat.ble c.zBin 44) = true) :=
  ⟨BuchstabSwitchingK2.FiniteSlabs.ordRange_all18,
   BuchstabSwitchingK2.FiniteSlabs.bins18_16_zeroRest,
   BuchstabSwitchingK2.FiniteSlabs.bins18_8_zeroRest,
   BuchstabSwitchingK2.FiniteSlabs.ch01_pruned_z_bound,
   BuchstabSwitchingK2.FiniteSlabs.ch02_pruned_z_bound⟩
