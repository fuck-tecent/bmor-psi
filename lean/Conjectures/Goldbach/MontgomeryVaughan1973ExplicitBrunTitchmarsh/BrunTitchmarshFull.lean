import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.BrunTitchmarshFinite
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.BrunTitchmarshLargeRange
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.SelbergEffectiveLower
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.WeightedRoughSieve

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.SieveMethods.BrunTitchmarshFull, Apache License 2.0. -/
open Real Finset

open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.SieveMethods

 

theorem brun_titchmarsh_two {x y : ℝ} {q a : ℕ} (hx : 0≤ x) (hq : 1≤ q) (hy : (q:ℝ)<y) :
    piAP (x+y) q a-piAP x q a ≤ 2*y/(q.totient*log (y/(q:ℝ))) := by
  let u := y/(q:ℝ)
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hu : 1<u := (one_lt_div hq').2 hy
  by_cases hsmall : u≤20000
  · exact brun_titchmarsh_two_finite hx hq hu hsmall
  have hlarge : 16000≤ u := by linarith
  let N := ⌈u⌉₊
  let z := (5/6:ℝ)*sqrt N
  have hlo : u≤(N:ℝ) := Nat.le_ceil _
  have hhi : (N:ℝ)≤ u+1 := (Nat.ceil_lt_add_one (zero_lt_one.trans hu).le).le
  have hN := hlarge.trans hlo
  have hN₀ : 0≤(N:ℝ) := Nat.cast_nonneg N
  have hroot : 120≤ sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hN])
  have hz : 100≤ z := by dsimp [z]; linarith
  have hz' : 1≤ z := by linarith
  have hl : 0<log z+31/100 := by linarith [Real.log_nonneg hz']
  have hcost : weightedHilbertConstant/π ≤ 36/25 := (div_le_iff₀ pi_pos).2
    (by linarith only [weightedHilbertConstant_lt,Real.pi_gt_d2])
  have hscale : weightedHilbertConstant/π*z^2≤(N:ℝ) := by
    apply (mul_le_mul_of_nonneg_right hcost (sq_nonneg z)).trans_eq
    dsimp only [z]
    rw [mul_pow,Real.sq_sqrt hN₀]
    ring
  have hd := selbergWeightedDenominator_ge_log hz
  rw [show (0.31:ℝ)=31/100 by norm_num] at hd
  have hblock := brun_titchmarsh_of_rough_block (a:=a) hx (hq'.trans hy) hq z ((N:ℝ)/(log z+31/100)) (by
    intro m T hT hr
    apply (le_div_iff₀ hl).2
    exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg T.card)).trans
      (card_rough_mul_weighted_denominator hz' hscale T hT
        (fun n hn p hp hpz => hr n hn p hp.one_lt hpz)))
  have hnum := brun_titchmarsh_large_range_numeric hlarge hlo hhi
  have H := hblock.trans (mul_le_mul_of_nonneg_left hnum hq'.le)
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlog : 0<log u := Real.log_pos hu
  have he : (q:ℝ)*u=y := by dsimp [u]; field_simp
  apply (le_div_iff₀ (mul_pos hφ hlog)).mpr
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right H hlog.le).trans_eq
  change (q:ℝ)*(2*u/log u)*log u=2*y
  field_simp [hlog.ne']
  linarith only [he]

 

end AnalyticNumberTheory.SieveMethods
