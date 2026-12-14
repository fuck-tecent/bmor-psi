import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathPrimeCountingBridge.PrimeGapsTheory.NumberTheory.PrimeCountingZMod
import Conjectures.EmberEdisonNumberTheory.AxiommathBombieriVinogradov.Transfer

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathBombieriVinogradov :
    (∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    (Finset.Icc 1 ⌊x ^ θ⌋₊).sum (fun q =>
      ⨆ a : (ZMod q)ˣ, |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
        PrimeGaps.primeCountingReal x / (q.totient : ℝ)|) ≤ c * x / (Real.log x) ^ A) := by
  exact PrimeGaps.bombieriVinogradov_of_zero_density
