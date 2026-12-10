import Mathlib

/-
Copyright (c) 2026 contributors to lixiang90's Analytic Number Theory project. All rights reserved.
Adapted from InfiniteProducts. Licensed under Apache 2.0.
-/

open Filter Function Set Topology

open scoped BigOperators

namespace GoldbachPartition.Products

section ConvergenceCriteria

variable {ι R : Type*}

theorem multipliable_one_add_of_summable_norm [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
    {a : ι → R} (ha : Summable fun i => ‖a i‖) :
    Multipliable fun i => 1 + a i :=
  multipliable_one_add_of_summable ha

end ConvergenceCriteria

section ZeroCriterion

variable {ι R : Type*}

theorem tprod_one_add_ne_zero [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
    [NormMulClass R] {a : ι → R} (ha : Summable fun i => ‖a i‖) (hne : ∀ i, 1 + a i ≠ 0) :
    ∏' i, (1 + a i) ≠ 0 :=
  tprod_one_add_ne_zero_of_summable hne ha

end ZeroCriterion

end GoldbachPartition.Products
