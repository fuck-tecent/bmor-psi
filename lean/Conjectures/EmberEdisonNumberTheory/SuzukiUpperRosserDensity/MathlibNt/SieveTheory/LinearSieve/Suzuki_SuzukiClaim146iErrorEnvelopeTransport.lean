import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146iErrorEnvelopeTransport (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

theorem errorEnvelope_eq_lambda_div_internal
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    errorEnvelope H N D d s =
      lambda H (ErrorSign.ofDepth N) D d 0 s / s := by
  exact errorEnvelope_eq_lambda_div H hs

theorem errorEnvelope_antitoneOn_of_claim14_6_internal
    {H : Section13HatLayers} {β D d σ : ℝ} (N : ℕ)
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ) :
    AntitoneOn (errorEnvelope H N D d)
      (Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) := by
  exact errorEnvelope_antitoneOn_of_claim14_6 N hH hD hi

theorem errorEnvelope_endpoint_le_of_claim14_6
    {H : Section13HatLayers} {β D d σ s : ℝ} {N : ℕ}
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ)
    (hs : s ∈ Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) :
    errorEnvelope H N D d σ ≤ errorEnvelope H N D d s := by
  have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
  exact hanti hs ⟨hs.1.trans hs.2, le_rfl⟩ hs.2

end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
