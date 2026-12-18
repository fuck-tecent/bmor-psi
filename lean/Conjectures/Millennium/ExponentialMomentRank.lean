import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-
OpenAI, NavierStokesAndEuler, Apache-2.0.
https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes
Adapted PowerMomentMatrix.lean and ExponentialMomentMatrix.lean.
Selected only required lemmas, combined modules and specialized the final statement.


Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS basis, without warranties or conditions of any kind.
-/
noncomputable section

open scoped BigOperators
open MeasureTheory

namespace NavierStokes.PowerMomentMatrix

/-- A finite exponential sum with arbitrary real exponents. -/
def expSum {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j, c j * Real.exp (a j * t)

theorem expSum_hasDerivAt {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (expSum a c) (expSum a (fun j => c j * a j) t) t := by
  apply HasDerivAt.fun_sum
  intro j _
  convert! (((hasDerivAt_id t).const_mul (a j)).exp).const_mul (c j) using 1
  simp only [id_eq]
  ring

/-- Shifting all exponents multiplies the exponential sum by a nonzero factor. -/
theorem expSum_shift {n : ℕ} (a c : Fin n → ℝ) (s t : ℝ) :
    expSum (fun j => a j - s) c t = expSum a c t * Real.exp (-s * t) := by
  unfold expSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (a j - s) * t = a j * t + (-s * t) by ring, Real.exp_add]
  ring

/-- Consecutive equal values yield strictly ordered derivative zeros. -/
theorem exists_ordered_derivative_zeros {n : ℕ} (f f' : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (hz : ∀ j, f (x j) = 0) :
    ∃ y : Fin n → ℝ, StrictMono y ∧
      (∀ j, x j.castSucc < y j ∧ y j < x j.succ) ∧ (∀ j, f' (y j) = 0) := by
  have hex : ∀ j : Fin n, ∃ t, t ∈ Set.Ioo (x j.castSucc) (x j.succ) ∧ f' t = 0 := by
    intro j
    apply exists_hasDerivAt_eq_zero (f := f) (f' := f') (hx j.castSucc_lt_succ)
    · exact (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    · rw [hz, hz]
    · intro t _
      exact hf t
  choose y hy hzero using hex
  refine ⟨y, ?_, hy, hzero⟩
  intro i j hij
  exact lt_trans (lt_of_lt_of_le (hy i).2 (hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)))
    (hy j).1

/--
An exponential sum with `n` distinct real exponents which vanishes at `n`
strictly ordered nodes has all coefficients zero. This is the full finite
Rolle induction, with no nonsingularity premise.
-/
theorem expSum_coefficients_zero :
    ∀ (n : ℕ) (a c x : Fin n → ℝ), Function.Injective a → StrictMono x →
      (∀ j, expSum a c (x j) = 0) → c = 0 := by
  intro n
  induction n with
  | zero =>
      intro a c x ha hx hz
      ext j
      exact Fin.elim0 j
  | succ n ih =>
      intro a c x ha hx hz
      let a' : Fin n → ℝ := fun j => a j.succ - a 0
      let d : Fin n → ℝ := fun j => c j.succ * (a j.succ - a 0)
      let g : ℝ → ℝ := expSum (fun j => a j - a 0) c
      have hgzero : ∀ j, g (x j) = 0 := by
        intro j
        dsimp [g]
        rw [expSum_shift, hz, zero_mul]
      have hgderiv : ∀ t, HasDerivAt g (expSum a' d t) t := by
        intro t
        convert! expSum_hasDerivAt (fun j => a j - a 0) c t using 1
        simp [expSum, Fin.sum_univ_succ, a', d]
      obtain ⟨y, hy, _, hyzero⟩ := exists_ordered_derivative_zeros g (expSum a' d)
        hgderiv x hx hgzero
      have ha' : Function.Injective a' := by
        intro i j hij
        have hij' : a i.succ = a j.succ := by
          dsimp [a'] at hij
          linarith
        exact Fin.succ_inj.mp (ha hij')
      have hd : d = 0 := ih a' d y ha' hy hyzero
      have htail : ∀ j : Fin n, c j.succ = 0 := by
        intro j
        have hj := congrFun hd j
        change c j.succ * (a j.succ - a 0) = 0 at hj
        apply (mul_eq_zero.mp hj).resolve_right
        intro heq
        have hindex := ha (sub_eq_zero.mp heq)
        exact Fin.succ_ne_zero j hindex
      have hhead : c 0 = 0 := by
        have h := hz 0
        simpa [expSum, Fin.sum_univ_succ, htail, Real.exp_ne_zero] using h
      ext j
      exact Fin.cases hhead htail j

/-- A continuous function with zero integral against a positive finite measure
of nonzero mass on an interval has a zero in that interval. -/
theorem exists_zero_of_setIntegral_eq_zero
    (μ : Measure ℝ) [IsFiniteMeasure μ] (l u : ℝ) (f : ℝ → ℝ)
    (hmass : μ (Set.Icc l u) ≠ 0) (hf : ContinuousOn f (Set.Icc l u))
    (hzero : ∫ t in Set.Icc l u, f t ∂μ = 0) :
    ∃ t ∈ Set.Icc l u, f t = 0 := by
  have hμ : μ.restrict (Set.Icc l u) ≠ 0 := by
    intro h
    exact hmass (Measure.restrict_eq_zero.mp h)
  have hint : Integrable f (μ.restrict (Set.Icc l u)) := hf.integrableOn_Icc
  have hnull : (μ.restrict (Set.Icc l u)) (Set.Icc l u)ᶜ = 0 := by simp
  have havg : ⨍ t in Set.Icc l u, f t ∂μ = 0 := by
    rw [average_eq, hzero, smul_zero]
  obtain ⟨x, hx, hfx⟩ := exists_notMem_null_le_average hμ hint hnull
  obtain ⟨y, hy, hfy⟩ := exists_notMem_null_average_le hμ hint hnull
  have hx' : x ∈ Set.Icc l u := by simpa using hx
  have hy' : y ∈ Set.Icc l u := by simpa using hy
  rw [havg] at hfx hfy
  exact isPreconnected_Icc.intermediate_value hx' hy' hf ⟨hfx, hfy⟩
end NavierStokes.PowerMomentMatrix
end
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NavierStokes.ExponentialMomentMatrix

open PowerMomentMatrix

/-- Exponential moments against finite positive measures on real intervals. -/
def expIntervalMomentMatrix {n : ℕ} (a l u : Fin n → ℝ)
    (μ : Fin n → Measure ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ t in Set.Icc (l j) (u j), Real.exp (a i * t) ∂μ j

theorem integral_expSum {n : ℕ} (a c : Fin n → ℝ) (l u : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ t in Set.Icc l u, expSum a c t ∂μ) =
      ∑ i, c i * ∫ t in Set.Icc l u, Real.exp (a i * t) ∂μ := by
  unfold expSum
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro i _
    apply ContinuousOn.integrableOn_Icc
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn

/-- Distinct exponents and strictly separated positive masses give an
invertible integrated matrix. No sign restriction is imposed on the interval
endpoints in the logarithmic coordinate. -/
theorem expIntervalMomentMatrix_det_ne_zero {n : ℕ} (a l u : Fin n → ℝ)
    (μ : Fin n → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (ha : Function.Injective a) (hsep : ∀ i j, i < j → u i < l j)
    (hmass : ∀ j, μ j (Set.Icc (l j) (u j)) ≠ 0) :
    (expIntervalMomentMatrix a l u μ).det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro c d hcd
  dsimp only at hcd
  have hzero : (expIntervalMomentMatrix a l u μ).vecMul (c - d) = 0 := by
    rw [Matrix.sub_vecMul, hcd, sub_self]
  have hroots : ∀ j, ∃ t ∈ Set.Icc (l j) (u j), expSum a (c - d) t = 0 := by
    intro j
    apply exists_zero_of_setIntegral_eq_zero (μ j) (l j) (u j) _ (hmass j)
    · exact (continuous_iff_continuousAt.mpr
        (fun t => (expSum_hasDerivAt a (c - d) t).continuousAt)).continuousOn
    · rw [integral_expSum]
      exact congrFun hzero j
  choose x hx hroot using hroots
  have hxmono : StrictMono x := by
    intro i j hij
    exact lt_of_le_of_lt (hx i).2 (lt_of_lt_of_le (hsep i j hij) (hx j).1)
  exact sub_eq_zero.mp (expSum_coefficients_zero n a (c - d) x ha hxmono hroot)
end NavierStokes.ExponentialMomentMatrix
end

theorem Conjectures.Millennium.ExponentialMomentRank : (by
  classical
  exact
    ∀ n : ℕ, ∀ a l u : Fin n → ℝ, ∀ μ : Fin n → MeasureTheory.Measure ℝ,
      ∀ [∀ j, MeasureTheory.IsFiniteMeasure (μ j)], Function.Injective a →
      (∀ i j, i < j → u i < l j) → (∀ j, μ j (Set.Icc (l j) (u j)) ≠ 0) →
      Matrix.det (fun i j : Fin n => ∫ t in Set.Icc (l j) (u j), Real.exp (a i*t) ∂μ j) ≠ 0) := by
  intro n a l u μ hf ha hs hm
  exact NavierStokes.ExponentialMomentMatrix.expIntervalMomentMatrix_det_ne_zero a l u μ ha hs hm
