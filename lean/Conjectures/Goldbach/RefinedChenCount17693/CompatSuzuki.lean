import Mathlib
import Conjectures.EmberEdisonNumberTheory.SuzukiLowerRosserDensity
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.Arithmetic.MertensTheorem

/-!
SPDX-License-Identifier: Apache-2.0

Compatibility lemmas for the Goldbach linear sieve. The Suzuki density
input and arithmetic Mertens theorem come from the EmberEdisonNumberTheory
modules by UyNewNas. The following short bridges are taken from
Goldbach-Proofs, RoughFifthMass.lean, lines 35970–36033, 36112–36150
and 44505–44518. The source credits Nous Research on the density bridge.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/acd786e73c02e7cfeba4e7cda998230a839c7413/lean/Conjectures/Goldbach/RoughFifthMass.lean
-/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiChenAdaptiveDepthAbsorption
section

open Set Filter Topology

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem eventually_all_depth_suzuki_error_half
    (H : Section13HatLayers) {β C K s : ℝ}
    (hH : Section13HatContract H β) (hC : 0 ≤ C) (hs : 0 < s)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ depth : ℕ,
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H depth D 16 s *
          (Real.log D) ^ (-(1 / 2 : ℝ)) ∧
      C * Real.exp (Real.sqrt K) * errorEnvelope H depth D 16 s *
          (Real.log D) ^ (-(1 / 2 : ℝ)) < ρ := by
  have hlog : Tendsto (fun D : ℝ => Real.log D) atTop atTop := Real.tendsto_log_atTop
  have hratio : Tendsto (fun D : ℝ => s ^ (16 : ℝ) / Real.log D) atTop (𝓝 0) :=
    hlog.const_div_atTop (s ^ (16 : ℝ))
  have hbase : Tendsto (fun D : ℝ => 1 + s ^ (16 : ℝ) / Real.log D) atTop (𝓝 1) := by
    simpa using (hratio.const_add 1)
  have hperturb : Tendsto
      (fun D : ℝ => (1 + s ^ (16 : ℝ) / Real.log D) ^ s) atTop (𝓝 1) := by
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  have hsqrt : Tendsto (fun D : ℝ => Real.sqrt (Real.log D)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hdecay' : Tendsto (fun D : ℝ => 1 / Real.sqrt (Real.log D)) atTop (𝓝 0) :=
    hsqrt.const_div_atTop 1
  have hlog_nonneg : ∀ᶠ D : ℝ in atTop, 0 ≤ Real.log D :=
    (eventually_ge_atTop (1 : ℝ)).mono fun D hD => Real.log_nonneg hD
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    apply tendsto_congr' (hlog_nonneg.mono ?_) |>.mpr hdecay'
    intro D hD
    rw [Real.rpow_neg hD, ← Real.sqrt_eq_rpow]
    simp only [one_div]
  have hsign : ∀ sign : ErrorSign, Tendsto
      (fun D : ℝ =>
        C * Real.exp (Real.sqrt K) *
          ((1 + s ^ (16 : ℝ) / Real.log D) ^ s * s * H.T sign s) *
            (Real.log D) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    intro sign
    have hp := hperturb.mul_const s |>.mul_const (H.T sign s)
    have hp' := (hp.const_mul (C * Real.exp (Real.sqrt K))).mul hdecay
    simpa only [mul_zero] using hp'
  have hplus := (tendsto_order.1 (hsign .plus)).2 ρ hρ
  have hminus := (tendsto_order.1 (hsign .minus)).2 ρ hρ
  filter_upwards [hplus, hminus, eventually_gt_atTop (1 : ℝ)] with D hDp hDm hD
  intro depth
  have hE : 0 ≤ errorEnvelope H depth D 16 s :=
    errorEnvelope_nonneg H depth hD hs.le
      (hH.positive (ErrorSign.ofDepth depth) s hs).le
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD.le
  have hnonneg :
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H depth D 16 s *
        (Real.log D) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) hE)
      (Real.rpow_nonneg hlog0 _)
  refine ⟨hnonneg, ?_⟩
  rcases Nat.even_or_odd depth with heven | hodd
  · rw [errorEnvelope_even heven]
    simpa [Real.rpow_natCast, Section13HatLayers.T] using hDm
  · rw [errorEnvelope_odd hodd]
    simpa [Real.rpow_natCast, Section13HatLayers.T] using hDp

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDensityBoundingSieveBridge
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open LinearSieve

namespace SwitchingPrinciple

theorem suzukiSupportedBelow_eq_primeFactors_of_all_lt
    (S : BoundingSieve) {z : ℕ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    suzukiSupportedBelow S z = S.prodPrimes.primeFactors := by
  apply Finset.filter_eq_self.mpr
  intro p hp
  exact hz p hp

theorem suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt
    (S : BoundingSieve) {z : ℝ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) :
    suzukiVProduct S z =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
  unfold suzukiVProduct AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
  rw [Finset.filter_eq_self.mpr hz]

theorem mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt
    (S : BoundingSieve) (D : ℕ) {z : ℕ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  rw [suzukiSupportedBelow_eq_primeFactors_of_all_lt S hz]
  exact mainSum_lowerRosserWeight_eq_setDensitySum S D

end SwitchingPrinciple
end MathlibNt.SieveTheory

end

namespace GoldbachRoughFifth

noncomputable def progressionDensity : ArithmeticFunction ℝ :=
  ⟨fun d => ((d.totient : ℝ))⁻¹, by simp⟩

lemma progressionDensity_mult : progressionDensity.IsMultiplicative := by
  constructor
  · simp [progressionDensity]
  · intro m n h
    change ((Nat.totient (m*n) : ℝ))⁻¹ = ((m.totient : ℝ))⁻¹ * ((n.totient : ℝ))⁻¹
    rw [Nat.totient_mul h, Nat.cast_mul, mul_inv_rev, mul_comm]

lemma progressionDensity_prime {q : ℕ} (hp : q.Prime) :
    progressionDensity q = 1/((q:ℝ)-1) := by
  change ((q.totient : ℝ))⁻¹ = _
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one, one_div]

end GoldbachRoughFifth

namespace RoughFifthLocalProduct

theorem exists_goldbach_inverse_interval_bound :
    ∃ K : ℝ, 1 < K ∧ ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ 2 < p) →
      ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
        (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) :=
  MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound

end RoughFifthLocalProduct
