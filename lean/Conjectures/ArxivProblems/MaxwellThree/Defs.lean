import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Open Math Agents contributors: senamakel, aliuyar1234, LiJiaHua1024.
Licensed under the Apache License, Version 2.0.
适配保留原数学命题与证明，将题目类型引用替换为独立命题。
Sources: https://github.com/lefttosolve2/open-math-agents
-/

namespace MaxwellThreeData
open scoped Gradient
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x => ∑ j, q j / dist x (a j)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def HasNondegenerateHessianAt (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ v ≠ 0, ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def equilibria {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∉ Set.range a ∧ ∇ (potential q a) x = 0}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def threeChargesGoal : Prop :=
  ∀ (q : Fin 3 → ℝ) (a : Fin 3 → EuclideanSpace ℝ (Fin 3)), Function.Injective a →
      (∀ j, q j ≠ 0) →
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
      (equilibria q a).encard ≤ 4
end MaxwellThreeData

