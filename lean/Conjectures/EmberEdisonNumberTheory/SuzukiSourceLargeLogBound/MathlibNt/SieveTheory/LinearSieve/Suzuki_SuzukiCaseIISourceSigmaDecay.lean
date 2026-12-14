import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiCaseIIEndpointQuantitative

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIISourceSigmaDecay (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def sourceSigma (D d : ℝ) : ℝ :=
  (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D))

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
