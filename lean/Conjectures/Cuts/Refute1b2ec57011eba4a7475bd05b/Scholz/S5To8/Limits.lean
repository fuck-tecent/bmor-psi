import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

open Filter Topology

namespace Scholz.S58

theorem tendsto_inv_atTop' : Tendsto (fun M : ℝ => 1 / M) atTop (𝓝 0) := by
  simpa using tendsto_inv_atTop_zero

theorem tendsto_affine_const (a c : ℝ) :
    Tendsto (fun M : ℝ => a + 0 * M + c * (1 / M)) atTop (𝓝 a) := by
  have := (tendsto_inv_atTop'.const_mul c).const_add a
  simp only [mul_zero, add_zero] at this
  refine this.congr' (Eventually.of_forall fun M => by ring)

theorem tendsto_affine_top {a b c : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => a + b * M + c * (1 / M)) atTop atTop := by
  have h1 : Tendsto (fun M : ℝ => a + b * M) atTop atTop :=
    tendsto_atTop_add_const_left _ a (Tendsto.const_mul_atTop hb tendsto_id)
  have h2 : Tendsto (fun M : ℝ => c * (1 / M)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop'.const_mul c
  exact tendsto_atTop_add_right_of_le' _ (c * 0 - 1) h1 (by
    filter_upwards [h2.eventually (lt_mem_nhds (show c * 0 - 1 < 0 by ring_nf; norm_num))] with M hM
    linarith)

theorem tendsto_two_rpow_neg_atTop :
    Tendsto (fun x : ℝ => (2:ℝ) ^ (-x)) atTop (𝓝 0) := by
  have : Tendsto (fun x : ℝ => (2:ℝ)⁻¹ ^ x) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one _ (by norm_num) (by norm_num)
  refine this.congr' (Eventually.of_forall fun x => ?_)
  show (2:ℝ)⁻¹ ^ x = (2:ℝ) ^ (-x)
  rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

theorem tendsto_pow_affine_zero {a b c : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => (2:ℝ) ^ (-(a + b * M + c * (1 / M)))) atTop (𝓝 0) :=
  tendsto_two_rpow_neg_atTop.comp (tendsto_affine_top hb)

theorem tendsto_pow_affine_const (a c : ℝ) :
    Tendsto (fun M : ℝ => (2:ℝ) ^ (-(a + 0 * M + c * (1 / M)))) atTop (𝓝 ((2:ℝ) ^ (-a))) := by
  have hc : Continuous (fun x : ℝ => (2:ℝ) ^ (-x)) :=
    (Real.continuous_const_rpow (by norm_num)).comp continuous_neg
  exact (hc.tendsto a).comp (tendsto_affine_const a c)

theorem tendsto_pow_affine {a b c : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun M : ℝ => (2:ℝ) ^ (-(a + b * M + c * (1 / M)))) atTop
      (𝓝 (if b = 0 then (2:ℝ) ^ (-a) else 0)) := by
  rcases hb.lt_or_eq with h | h
  · rw [if_neg h.ne']; exact tendsto_pow_affine_zero h
  · rw [if_pos h.symm, ← h]; exact tendsto_pow_affine_const a c

end Scholz.S58
