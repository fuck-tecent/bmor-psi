import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5BoxTiling
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SectorSW
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5GrossenSW
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5ZeroFree
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Siegel
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Theta

/-!
# Unconditional 4D Box Siegel-Walfisz Theorem for `Cyc5`

Assembles the full Pillar 3 chain:
`theta_hecke_L_one_pos` -> `hecke_siegel_lower_of_L_one_pos` ->
`hecke_logDeriv_strip_of_siegel` -> `grossen_sw_of_strip` ->
`sector_sw_of_grossen_sw` -> `box_siegel_walfisz_of_sector_sw`.
-/

namespace Cyc5Mitsui

theorem hecke_siegel_lower : SiegelLowerProp :=
  hecke_siegel_lower_of_L_one_pos theta_hecke_L_one_pos

theorem hecke_logDeriv_strip : HeckeLogDerivStripProp :=
  hecke_logDeriv_strip_of_siegel hecke_siegel_lower

theorem hecke_grossen_sw : GrossenSiegelWalfiszProp :=
  grossen_sw_of_strip hecke_logDeriv_strip

theorem hecke_sector_sw : SectorSiegelWalfiszProp :=
  sector_sw_of_grossen_sw hecke_grossen_sw

theorem box_siegel_walfisz : BoxSiegelWalfiszProp :=
  box_siegel_walfisz_of_sector_sw hecke_sector_sw

end Cyc5Mitsui
