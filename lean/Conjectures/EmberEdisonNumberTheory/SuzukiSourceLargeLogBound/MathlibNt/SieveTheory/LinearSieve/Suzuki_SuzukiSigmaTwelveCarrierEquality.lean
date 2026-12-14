import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiSigmaTwelveGlobalScaling

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSigmaTwelveCarrierEquality (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410

theorem sigmaOneCarrier_filter_lt_eq
    (support : Finset ℕ) {D z : ℕ} {σ τ : ℝ}
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaOneCarrier (support.filter fun p => p < z) D σ τ =
      sigmaOneCarrier support D σ τ := by
  ext p
  simp only [sigmaOneCarrier, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, _⟩, hlow, hupp⟩
    exact ⟨hp, hlow, hupp⟩
  · rintro ⟨hp, hlow, hupp⟩
    refine ⟨⟨hp, ?_⟩, hlow, hupp⟩
    exact_mod_cast hupp.trans_le hvz

theorem sigmaTwelve_filter_lt_eq
    (support : Finset ℕ) (omega V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (support.filter fun p => p < z) omega V E
        Vz C K Δ N D σ τ =
      sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
  unfold sigmaTwelve
  rw [sigmaOneCarrier_filter_lt_eq support hvz]

theorem sigmaTwelve_supportedBelow_eq_full
    (S : BoundingSieve) (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (S.prodPrimes.primeFactors.filter fun p => p < z)
        S.nu V E Vz C K Δ N D σ τ =
      sigmaTwelve S.prodPrimes.primeFactors S.nu V E
        Vz C K Δ N D σ τ :=
  sigmaTwelve_filter_lt_eq S.prodPrimes.primeFactors S.nu V E
    Vz C K Δ N D z σ τ hvz

end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
