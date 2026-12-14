import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.CriticalLineMomentsDefs
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.GaussianMellin
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.MellinContour
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.Decay
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.RiemannZeta

/- Derived from PaperLib.NumberTheory.CriticalLineMoments.Moments at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Authors: The PaperLib contributors
-/
section
open Asymptotics Complex Filter MeasureTheory Real Set Topology
namespace RiemannZeta
theorem hardyLittlewood_ingham_secondMoment :
    (fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T :=
  zetaMeanSq_sub_hardyLittlewoodMain_isBigO
end RiemannZeta
