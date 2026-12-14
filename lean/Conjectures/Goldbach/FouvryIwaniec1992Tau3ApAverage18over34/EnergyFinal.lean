import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.EnergyCombine
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomShiftedMain
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomZeroCross
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomECoeff
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMean

/-! The complete quadratic mean estimate for a fixed nonzero class. -/
namespace Dwork.Tau.Mean
open Geom

theorem energy_bound {a : ℤ} (ha : a ≠ 0) : EnergyBound a := by
  refine energy_of_cross (shifted_le_main a) zero_cross_bound ?_ (sum_mainCross ha)
  intro ε hε
  obtain ⟨K,hK,hc⟩ := cSum_bounds ha hε
  exact ⟨K,hK,fun U H hH hHU α hα => (hc U H hH hHU α hα).1⟩

end Dwork.Tau.Mean
