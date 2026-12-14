import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseWeyl
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseCor38
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseSlotPeelB
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseReadout
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseLocalEndgame

/-!
# Wave 2 Track A Capstone (`PeluseLocalMain`)

Wires the complete unconditional Track A chain
(`Peluse.weyl_poly_inverse` + `Peluse.peluse_cor38_phase_box` → `PeluseExt.slot_peel_all` →
`PeluseReadout.single_slot_readout_of_slotPeel` → `Endgame.peluseLocalU2_of_readout`)
to discharge `Common.PeluseLocalU2Hyp` for `PROB-L1` and `PROB-L2` (ZERO Teräväinen).
-/

namespace Conjectures.Goldbach.Ogp07.Endgame

/-- Complete unconditional Wave 2 Track A closure (`Common.PeluseLocalU2Hyp`). -/
theorem peluse_local_u2_proved : Common.PeluseLocalU2Hyp :=
  peluseLocalU2_of_readout
    (PeluseReadout.single_slot_readout_of_slotPeel
      (PeluseExt.slot_peel_all Peluse.weyl_poly_inverse Peluse.peluse_cor38_phase_box))

end Conjectures.Goldbach.Ogp07.Endgame
