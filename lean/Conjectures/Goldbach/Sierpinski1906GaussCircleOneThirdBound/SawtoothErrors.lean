import Mathlib.Analysis.Real.Pi.Leibniz
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.TwoSquares

/- Adapted from the AnalyticNumberTheory project by lixiang90, AnalyticNumberTheory.DivisorProblems.SawtoothErrors. Apache License 2.0. -/

open scoped BigOperators

open Filter Topology MeasureTheory

namespace Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

section ExactSawtoothIdentities

open Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation

private theorem natFloor_cast_eq_intFloor {y : ℝ} (hy : 0 ≤ y) :
    (⌊y⌋₊ : ℝ) = (⌊y⌋ : ℝ) := by
  have hiff : (⌊y⌋₊ : ℤ) = ⌊y⌋ := by
    rw [eq_comm, Int.floor_eq_iff]
    constructor
    · exact_mod_cast Nat.floor_le hy
    · exact_mod_cast Nat.lt_floor_add_one y
  exact_mod_cast hiff

theorem nat_floor_eq_sub_half_sub_sawtooth {y : ℝ} (hy : 0 ≤ y) :
    (⌊y⌋₊ : ℝ) = y - 1 / 2 - sawtooth y := by
  rw [sawtooth, Int.fract]
  have h := natFloor_cast_eq_intFloor hy
  linarith

end ExactSawtoothIdentities

end Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
