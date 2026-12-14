import Mathlib
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Model
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4SmallAndMinor
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4PeriodicMajor

/-!
# PROB-L4 Final Entrypoint (`L4Main`)

Assembles Wave 1 Track D (`L-goldbach-ogp07-replace-distinct`) unconditionally from the three
shared Wave 1 contracts (`PeluseGlobalU2Hyp`, `MvMinorArcHyp`, `HalaszMeanValueHyp`) with zero
GRH hypothesis required, plus a convenience wrapper accepting `GrhHyp`.
-/

namespace Conjectures.Goldbach.Ogp07.L4

open Conjectures.Goldbach.Ogp07.Common

/-- Unconditional Wave 1 Track D closure (`L-goldbach-ogp07-replace-distinct`, zero GRH). -/
theorem l4_of_peluse_mv_halasz
    (hPel : PeluseGlobalU2Hyp)
    (hMV : MvMinorArcHyp)
    (hHal : HalaszMeanValueHyp) :
    L4Statement :=
  l4_of_peluse_and_calFourier hPel
    (calFourier_of_mv_and_major hMV (cal_nonsmall_major_arc_bound hHal))

/-- Wrapper with `GrhHyp` matching the legacy 4-hypothesis Track D signature. -/
theorem l4_of_peluse_mv_halasz_grh
    (_hGrh : GrhHyp)
    (hPel : PeluseGlobalU2Hyp)
    (hMV : MvMinorArcHyp)
    (hHal : HalaszMeanValueHyp) :
    L4Statement :=
  l4_of_peluse_mv_halasz hPel hMV hHal

end Conjectures.Goldbach.Ogp07.L4
