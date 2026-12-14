import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Topology.Algebra.InfiniteSum.Real

/- Derived from TauCeti.NumberTheory.LSeries.CompletedRiemannZeta at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
open Complex Filter Topology Set
namespace TauCeti
theorem analyticAt_completedRiemannZeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    AnalyticAt ℂ completedRiemannZeta s := by
  have h₀ : AnalyticAt ℂ completedRiemannZeta₀ s := differentiable_completedZeta₀.analyticAt s
  have h1' : 1 - s ≠ 0 := sub_ne_zero.2 h1.symm
  rw [funext completedRiemannZeta_eq]
  fun_prop (disch := assumption)
end TauCeti
