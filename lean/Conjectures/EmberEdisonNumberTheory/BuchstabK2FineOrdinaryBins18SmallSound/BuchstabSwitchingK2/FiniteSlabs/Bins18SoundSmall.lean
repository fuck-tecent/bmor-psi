import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallMask
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small8
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small4
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small1
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallBinSoundness

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

/-- The 215 bins checked by exact small-prime extraction, including the four mixed bins. -/
theorem bins18_small_valid :
    (∀ j, 1 ≤ j → j ≤ 76 → PrimeBin18Valid 16 j (bins18For 16 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 73 → PrimeBin18Valid 8 j (bins18For 8 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 37 → PrimeBin18Valid 4 j (bins18For 4 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 19 → PrimeBin18Valid 2 j (bins18For 2 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 10 → PrimeBin18Valid 1 j (bins18For 1 j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 16) (stride := 1) (n := 76)
      Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallMask (by decide) (by decide) (by decide) check_bins18_small_16
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 8) (stride := 2) (n := 73)
      Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallMask (by decide) (by decide) (by decide) check_bins18_small_8
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 4) (stride := 4) (n := 37)
      Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallMask (by decide) (by decide) (by decide) check_bins18_small_4
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 2) (stride := 8) (n := 19)
      Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallMask (by decide) (by decide) (by decide) check_bins18_small_2
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 1) (stride := 16) (n := 10)
      Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallMask (by decide) (by decide) (by decide) check_bins18_small_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
