import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryArith.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertArith
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness


/-!
# Quadratic-bin validity of the width-16 and width-8 shared grids

Lines 339-355 of `BuchstabSwitchingK2/FiniteSlabs/OrdAuditChunks/OrdinaryAllChunks.lean`
(upstream commit `9cd39507d69a9b9029674950f834f6fdfc7be926`), copied verbatim.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

theorem sharedGrid16_quadBins_valid :
    ∀ j box, SharedDataInternal.sharedGrid16.bins.get j = some box → 1 ≤ j →
      PrimeBinQuadValid SharedDataInternal.sharedGrid16.stepInv j box := by
  intro j box hget hj1
  have hjlt : j < 286 := BinTab.allIdxLt_sound binTab_maxIdx_g16 j box hget
  obtain ⟨box', hget', hqv⟩ := checkGridQuadBinsRange_sound quadBins_g16_valid j hj1 (by lia)
  have hEq : box' = box := Option.some.inj (hget'.symm.trans hget)
  exact hEq ▸ hqv

theorem sharedGrid8_quadBins_valid :
    ∀ j box, SharedDataInternal.sharedGrid8.bins.get j = some box → 1 ≤ j →
      PrimeBinQuadValid SharedDataInternal.sharedGrid8.stepInv j box := by
  intro j box hget hj1
  have hjlt : j < 604 := BinTab.allIdxLt_sound binTab_maxIdx_g8 j box hget
  obtain ⟨box', hget', hqv⟩ := checkGridQuadBinsRange_sound quadBins_g8_valid j hj1 (by lia)
  have hEq : box' = box := Option.some.inj (hget'.symm.trans hget)
  exact hEq ▸ hqv

end BuchstabSwitchingK2.FiniteSlabs
