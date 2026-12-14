import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.Lemmas
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.UpperTail
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.AbelSummation

/- Derived from TauCeti.NumberTheory.LSeries.SumCoeff at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
open Finset Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace TauCeti.LSeries
theorem integrableOn_sum_mul_cpow_of_isBigO (f : ℕ → ℂ) {r : ℝ}
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) {s : ℂ} (hs : r < s.re) :
    IntegrableOn (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) :=
  integrableOn_mul_cpow_of_isBigO
    ((locallyIntegrableOn_sum_Icc_natFloor f 1).mono_set (Set.Ici_subset_Ici.mpr zero_le_one))
    hO.comp_natFloor_rpow hs
end TauCeti.LSeries
