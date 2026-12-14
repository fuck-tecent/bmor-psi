import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntryDefs

/-! The inverse phase used to remove the orbital profile.
We use the coordinate conventions of Goldbach-Proofs contributors,
FouvryIwaniec1992Tau3ApAverage18over34.GeomDefs (Apache-2.0). -/
noncomputable section
open Dwork.Tau.Mean.Geom
namespace TDAP.Geo

abbrev Quad := Fin 4 → ℝ

def region : Set Quad := {x | ∀ i, |x i| ≤ 10}

def cancel (B : ℝ → ℂ) (a b : ℝ) (x : Quad) : ℂ :=
  let z := x 0 * x 2 * (x 1 - x 3)
  B z * expo (a * x 2 / (z * x 0) + b * x 0 / (z * x 2))

end TDAP.Geo
end
