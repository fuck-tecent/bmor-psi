import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Sets.Opens
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Fourier.FourierTransform

/- Derived from PaperLib.Analysis.MellinTransform.Strip at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
-/
section
open Filter Asymptotics Set Real Complex SchwartzMap
open scoped Topology FourierTransform ENNReal ContDiff
namespace MeasureTheory
section PullbackDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end PullbackDefs
section L1NormDefs
variable {E : Type*} [NormedAddCommGroup E]
end L1NormDefs
section PullbackEquiv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
private lemma aestronglyMeasurable_of_mellinConvergent {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (1 - s)) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
  refine (hpow.aestronglyMeasurable measurableSet_Ioi |>.smul hf.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (t : ℂ) ^ (1 - s) • ((t : ℂ) ^ (s - 1) • f t) = f t
  rw [smul_smul, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)),
    sub_add_sub_cancel', sub_self, Complex.cpow_zero, one_smul]
theorem mellinConvergent_iff_re {f : ℝ → E} {s : ℂ} :
    MellinConvergent f s ↔ MellinConvergent f (s.re : ℂ) := by
  constructor <;> intro h
  · have hfm := aestronglyMeasurable_of_mellinConvergent h
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm,
      Complex.ofReal_re]
    exact (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm).1 h
  · have hfm := aestronglyMeasurable_of_mellinConvergent h
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm]
    simpa only [Complex.ofReal_re] using
      (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm).1 h
theorem MellinConvergent.re {f : ℝ → E} {s : ℂ} (hf : MellinConvergent f s) :
    MellinConvergent f (s.re : ℂ) :=
  mellinConvergent_iff_re.1 hf
end PullbackEquiv
section StripConvexity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end StripConvexity
section RiemannLebesgue
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end RiemannLebesgue
section InversionAndUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end InversionAndUniqueness
section IteratedDerivAndAnalyticity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end IteratedDerivAndAnalyticity
section Witnesses
end Witnesses
end MeasureTheory
