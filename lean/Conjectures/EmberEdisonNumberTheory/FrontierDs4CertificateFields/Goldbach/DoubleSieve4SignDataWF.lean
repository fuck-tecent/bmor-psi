import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4SignAuxSplitCompute
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables.Goldbach.DoubleSieve4SignDataWords

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4SignDataWF (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wfP : ds4TabWF tabP1 tabP2 tabP3 tabP4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wfM : ds4TabWF tabM1 tabM2 tabM3 tabM4 = true := by
  decide +kernel

end Goldbach.DS4Sign
