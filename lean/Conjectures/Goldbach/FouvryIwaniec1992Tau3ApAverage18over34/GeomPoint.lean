import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDefs

noncomputable section

namespace Dwork.Tau.Mean.Geom

open MeasureTheory

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℝ

def μ : Measure Point :=
  volume.withDensity (fun w => ENNReal.ofReal |w.1|)

def act (g : SL) (w : Point) : Point :=
  ((g 1 0 * w.2.2 + g 1 1) * w.1,
    w.2.1 - g 1 0 / (w.1 * ((g 1 0 * w.2.2 + g 1 1) * w.1)),
    (g 0 0 * w.2.2 + g 0 1) / (g 1 0 * w.2.2 + g 1 1))

def pointMat (w : Point) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w.2.2 * w.1, w.2.2 * w.1 * w.2.1 - 1 / w.1; w.1, w.1 * w.2.1]

end Dwork.Tau.Mean.Geom
