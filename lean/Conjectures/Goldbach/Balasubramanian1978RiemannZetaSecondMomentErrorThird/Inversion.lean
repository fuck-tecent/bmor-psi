import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.Strip
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Beta
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.GammaBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- Derived from PaperLib.Analysis.MellinTransform.Inversion at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
-/
section
open Filter Set Real Complex Metric
open scoped Topology FourierTransform Interval
namespace MeasureTheory
section HolomorphicMellinInvDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end HolomorphicMellinInvDefs
section BasicBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end BasicBounds
section ContourShift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end ContourShift
section StripInversion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end StripInversion
section SectorAnalyticity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos (show (0 : ℝ) < t from ht)]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos (show t ≤ (0 : ℝ) from ht), mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi
end SectorAnalyticity
section Witnesses
end Witnesses
end MeasureTheory
