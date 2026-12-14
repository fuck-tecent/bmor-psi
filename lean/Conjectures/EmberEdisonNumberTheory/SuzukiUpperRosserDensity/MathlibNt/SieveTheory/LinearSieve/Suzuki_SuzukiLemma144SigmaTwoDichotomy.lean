import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144SigmaTwoDichotomy (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

set_option maxHeartbeats 1600000 in
noncomputable def lemma144RealTau (D : ℕ) (s : ℝ) : ℝ :=
  max s ((1 - Real.log 2 / Real.log (D : ℝ))⁻¹)

end MathlibNt.SieveTheory
