import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.Geometry.Euclidean.Angle.Bisector
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Order.Compact
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Function.Floor
import Conjectures.Erdos.P1087.Growth

/-
Erdős and Purdy, problem 1087. Four-point subsets with equal distances.

The mathematical solution and the main formal development are due equally
to Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
Repeated distances in planar four-point sets, December 2026, with AI assistance.
Source used for this port, with dependencies, notices and license
https://github.com/Ghuffy1/erdos-1087/tree/f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc
https://github.com/Ghuffy1/erdos-1087/blob/f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc/NOTICE.md
https://github.com/Ghuffy1/erdos-1087/blob/f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc/Sources.json
Apache License, Version 2.0
https://github.com/Ghuffy1/erdos-1087/blob/f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc/LICENSE
https://www.apache.org/licenses/LICENSE-2.0

Earlier formal contributions retained in this adaptation
* The Formal Conjectures Authors, copyright 2025 and 2026, metric definitions
  and problem formulations, revision 9c07ad104a66d835e6318480010d5c17f940adec.
* ChironTheCentaur, formal-conjectures-proofs, Erdos1087QuadruplesFC,
  revision 3ebbe229c6da72563ddc994daf507a32dc972271, classical grid estimates.
* OpenAI, math, Geometry/PinnedDistances and the weak pinned planar
  distance theorem, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
  The credited material includes arithmetic and geometric transfer,
  depth hierarchies, variance, overlap, cut transport, product laws,
  compactness and the limiting obstruction. See the source map above.

Changes for this submission
Port to version 4.36.0. Regroup the required source closure, specialize
dependencies, expand the local plane abbreviation and four-element
permutations, adapt measurability proofs and instances. The final step
identifies unequal symmetric pairs with unequal unordered two-point sets,
then transfers both bounds to the exact maximum in the frozen statement.
-/

namespace PurdyBridge

open Filter Finset ErdosPurdy

lemma distinguish {a b c d : Plane} (hab : a ≠ b) :
    s(a,b) ≠ s(c,d) ↔ ({a,b} : Finset Plane) ≠ {c,d} := by
  apply not_congr
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Finset.pair_comm _ _
  · intro h
    have ha : a ∈ ({c,d} : Finset Plane) := by rw [← h]; simp
    have hb : b ∈ ({c,d} : Finset Plane) := by rw [← h]; simp
    simp only [mem_insert,mem_singleton] at ha hb
    rw [Sym2.eq_iff]
    rcases ha with h₁|h₁ <;> rcases hb with h₂|h₂
    · exact (hab (h₁.trans h₂.symm)).elim
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr ⟨h₁,h₂⟩
    · exact (hab (h₁.trans h₂.symm)).elim

def bad (S : Finset Plane) := ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
  a ≠ b ∧ c ≠ d ∧ s(a,b) ≠ s(c,d) ∧ dist a b = dist c d

lemma iff_repeat (S : Finset Plane) : bad S ↔ repeats S := by
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,h,h',h₁,h₂⟩
    exact ⟨a,ha,b,hb,c,hc,d,hd,h,h',(distinguish h).mp h₁,h₂⟩
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,h,h',h₁,h₂⟩
    exact ⟨a,ha,b,hb,c,hc,d,hd,h,h',(distinguish h).mpr h₁,h₂⟩

lemma common [DecidablePred bad] (A : Finset Plane) :
    ((A.powersetCard 4).filter bad).card = Erdos1087.degenerateCount A := by
  rw [← ErdosPurdy.count_eq]
  unfold ErdosPurdy.count
  apply congrArg Finset.card
  ext S
  simp only [mem_filter,iff_repeat]

lemma bounds [DecidablePred bad] :
    let f (n : ℕ) := sSup {k : ℕ | ∃ A : Finset Plane, A.card=n ∧
      ((A.powersetCard 4).filter bad).card=k}
    (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^3*Real.log n ≤ f n) ∧
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ C*(n : ℝ)^(3+ε) := by
  intro f
  have same : f = Erdos1087.f := by
    funext n
    unfold f Erdos1087.f
    simp only [common]
  rw [same]
  constructor
  · refine ⟨1 / 10^10, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop (49*49)] with n hn
    linarith only [Erdos1087.lower_main n hn]
  · intro ε hε
    obtain ⟨C,hC,hb⟩ := (Erdos1087.erdos_1087 ε hε).exists_pos
    refine ⟨C,hC,?_⟩
    filter_upwards [hb] with n hn
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ Erdos1087.f n by positivity),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (3+ε))] using hn

end PurdyBridge

theorem Conjectures.Erdos.P1087 :
(
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let V := EuclideanSpace ℝ (Fin 2);
let degenerate (T : Finset V) := ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T,
  a ≠ b ∧ c ≠ d ∧ s(a,b) ≠ s(c,d) ∧ dist a b = dist c d;
let f (n : ℕ) := sSup {k : ℕ | ∃ A : Finset V, A.card=n ∧ ((A.powersetCard 4).filter degenerate).card=k};
(∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^3*Real.log n ≤ f n) ∧
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ C*(n : ℝ)^(3+ε)
) := by
  classical
  exact PurdyBridge.bounds
