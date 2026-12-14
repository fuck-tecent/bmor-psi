import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseSerialEndgame
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseLocalWeightExit

/-!
# Wave 2 Endgame Bridge (`PeluseLocalEndgame`)

Links `Endgame.unweightedAnySlotBoxAvg_stmt_of_readout` (`Ogp07CancellationBoth`) to
`PeluseLocal.peluseLocalU2_of_unweightedAnySlotBoxAvg` (`Ogp07CancellationDifferent`),
closing Wave 2 (`PROB-L1` + `PROB-L2`, ZERO Teräväinen) from `SingleSlotReadoutHyp` while
keeping `PeluseSerialEndgame.lean` strictly free of cross-bundle imports.
-/

namespace Conjectures.Goldbach.Ogp07.Endgame

open Conjectures.Goldbach.Ogp07.Common
open Conjectures.Goldbach.Ogp07.PeluseLocal

/-- Exact DefEq wrapper supplying `PeluseLocal.UnweightedAnySlotBoxAvgHyp` from
`SingleSlotReadoutHyp`. -/
theorem unweightedAnySlotBoxAvg_of_readout (hRead : SingleSlotReadoutHyp) :
    PeluseLocal.UnweightedAnySlotBoxAvgHyp :=
  unweightedAnySlotBoxAvg_stmt_of_readout hRead

/-- Wave 2 Endgame (`PROB-L1` + `PROB-L2`): proves `Common.PeluseLocalU2Hyp` from
`SingleSlotReadoutHyp` (ZERO Teräväinen). -/
theorem peluseLocalU2_of_readout (hRead : SingleSlotReadoutHyp) :
    Common.PeluseLocalU2Hyp :=
  PeluseLocal.peluseLocalU2_of_unweightedAnySlotBoxAvg (unweightedAnySlotBoxAvg_of_readout hRead)

end Conjectures.Goldbach.Ogp07.Endgame
