import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksGridInputs.QuadBins
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksGridInputs.GridsOfGrh

/-!
Entry module for the grid inputs of the K2 ordinary-sieve assembly: validity of all five
shared prime grids from the upstream GRH premise, and quadratic-bin validity of the
width-16 and width-8 shared grids.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksGridInputs
    (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise) :
    (BuchstabSwitchingK2.FiniteSlabs.PrimeGridValid BuchstabSwitchingK2.FiniteSlabs.SharedDataInternal.sharedGrid16 285 ∧
     BuchstabSwitchingK2.FiniteSlabs.PrimeGridValid BuchstabSwitchingK2.FiniteSlabs.SharedDataInternal.sharedGrid8 603 ∧
     BuchstabSwitchingK2.FiniteSlabs.PrimeGridValid BuchstabSwitchingK2.FiniteSlabs.SharedDataInternal.sharedGrid4 458 ∧
     BuchstabSwitchingK2.FiniteSlabs.PrimeGridValid BuchstabSwitchingK2.FiniteSlabs.SharedDataInternal.sharedGrid2 590 ∧
     BuchstabSwitchingK2.FiniteSlabs.PrimeGridValid BuchstabSwitchingK2.FiniteSlabs.sharedGridExt1 1201) ∧
    (∀ j box, BuchstabSwitchingK2.FiniteSlabs.SharedDataInternal.sharedGrid16.bins.get j = some box → 1 ≤ j →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBinQuadValid BuchstabSwitchingK2.FiniteSlabs.SharedDataInternal.sharedGrid16.stepInv j box) ∧
    (∀ j box, BuchstabSwitchingK2.FiniteSlabs.SharedDataInternal.sharedGrid8.bins.get j = some box → 1 ≤ j →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBinQuadValid BuchstabSwitchingK2.FiniteSlabs.SharedDataInternal.sharedGrid8.stepInv j box) :=
  ⟨BuchstabSwitchingK2.FiniteSlabs.all5_grids_valid_of_grh hGRH,
   BuchstabSwitchingK2.FiniteSlabs.sharedGrid16_quadBins_valid,
   BuchstabSwitchingK2.FiniteSlabs.sharedGrid8_quadBins_valid⟩
