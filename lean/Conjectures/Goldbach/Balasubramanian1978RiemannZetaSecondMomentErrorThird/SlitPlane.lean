import Mathlib.Analysis.Complex.Convex

/- Derived from TauCeti.Analysis.Complex.SlitPlane at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
open Complex
open scoped NNReal
namespace TauCeti
theorem ofReal_add_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + z ∈ slitPlane := by
  refine (mem_slitPlane_iff.mp hz).imp (fun h ↦ ?_) (fun h ↦ by simpa using h)
  rw [add_re, ofReal_re]
  positivity
end TauCeti
namespace Complex
end Complex
end
