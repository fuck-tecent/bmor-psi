import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.LocallyIntegrable
import Mathlib.Analysis.Normed.Module.Basic

/- Derived from TauCeti.MeasureTheory.Integral.Bochner.Basic at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
open MeasureTheory Filter
open scoped ENNReal NNReal Function Topology
namespace Multiset
variable {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [NormedAddCommGroup E]
end Multiset
namespace TauCeti
namespace MeasureTheory
theorem integrable_comp_abs {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi 0)) : Integrable fun x : ℝ => f |x| := by
  have hIoi : IntegrableOn (fun x : ℝ => f |x|) (Set.Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ => f |x|) (Set.Iic 0) := by
    have hIoi' : IntegrableOn (fun x : ℝ => f |x|) (Set.Ioi (-(0 : ℝ))) := by
      simpa only [neg_zero] using hIoi
    have hIio : IntegrableOn (fun x : ℝ => f |-x|) (Set.Iio 0) :=
      hIoi'.comp_neg_Iio (μ := volume) (c := 0)
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    simpa only [abs_neg] using hIio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi
end MeasureTheory
end TauCeti
