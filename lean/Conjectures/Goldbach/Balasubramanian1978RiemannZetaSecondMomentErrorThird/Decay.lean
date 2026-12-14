import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.BochnerBasic

/- Derived from TauCeti.MeasureTheory.Integral.Exp.Decay at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace TauCeti
section Overlap
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] {K L c : ℝ}
end Overlap
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-(a * |x|))) := by
  simpa only [neg_mul] using MeasureTheory.integrable_comp_abs
    (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0)
end TauCeti
