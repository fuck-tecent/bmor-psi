import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/- Derived from TauCeti.Analysis.SpecialFunctions.Integrals.Basic at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors and Matteo Cipollina. All rights reserved.
Authors: The Tau Ceti contributors, Matteo Cipollina
-/
section
open scoped Nat
namespace TauCeti
end TauCeti
namespace Real
open Set intervalIntegral in
theorem integral_one_div_add_sq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ t : ℝ in 0..b, 1 / (a + t) ^ 2 = a⁻¹ - (a + b)⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 b) :
      HasDerivAt (fun u : ℝ ↦ -(a + u)⁻¹) (1 / (a + t) ^ 2) t := by
    rw [uIcc_of_le hb] at ht
    have h := (((hasDerivAt_id t).const_add a).inv
      (by linarith [ht.1] : a + t ≠ 0)).neg
    convert h using 1
    · ext u
      rfl
    · simp [neg_div]
  have hc : ContinuousOn (fun t : ℝ ↦ 1 / (a + t) ^ 2) (Icc 0 b) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun t ht ↦ (show (a + t) ^ 2 ≠ 0 from pow_ne_zero 2 (by linarith [ht.1])))
  simpa [sub_eq_add_neg, add_comm] using integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc hb)
end Real
