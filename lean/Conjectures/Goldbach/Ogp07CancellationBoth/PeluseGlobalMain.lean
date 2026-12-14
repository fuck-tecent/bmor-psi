import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseWeyl
import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseCor38
import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseSlotPeelB
import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseReadout
import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseSerialEndgame

/-!
# Wave 1 Track A Capstone (`PeluseGlobalMain`)

Wires the complete unconditional Track A chain
(`Peluse.weyl_poly_inverse` + `Peluse.peluse_cor38_phase_box` → `PeluseExt.slot_peel_all` →
`PeluseReadout.single_slot_readout_of_slotPeel` → `Endgame.peluseGlobalU2_of_readout`)
to discharge `Common.PeluseGlobalU2Hyp` for `PROB-L3` and `PROB-L4` (ZERO Teräväinen).
-/

namespace Conjectures.Goldbach.Ogp07.Endgame

/-- Complete unconditional Wave 1 Track A closure (`Common.PeluseGlobalU2Hyp`). -/
theorem peluse_global_u2_proved : Common.PeluseGlobalU2Hyp :=
  peluseGlobalU2_of_readout
    (PeluseReadout.single_slot_readout_of_slotPeel
      (PeluseExt.slot_peel_all Peluse.weyl_poly_inverse Peluse.peluse_cor38_phase_box))

end Conjectures.Goldbach.Ogp07.Endgame
