import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity
import Conjectures.EmberEdisonNumberTheory.SuzukiLowerRosserDensity

/- 
SPDX-License-Identifier: Apache-2.0
The error estimate adapts SuzukiUpperRosserAllDepth by UyNewNas in subfish-zhou/goldbach-lean.
The density argument adapts MidpointSharpRosser by Yanhao Huang and contributors.
-/
/-
SPDX-License-Identifier: MIT
https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointSharpRosser.lean
Adapted for Goldbach.
MIT License

Copyright (c) 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


namespace SignedDebit.Sieve
open Set Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped Classical Topology
noncomputable section

theorem errorEnvelope_even_le_sixteen_on_lower_window
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {N : ℕ} (hN : Even N) {D d s : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D) (hlog : 4 ^ d ≤ Real.log D)
    (hslo : 2 ≤ s) (hshi : s ≤ 4) :
    errorEnvelope H N D d s ≤ 16 := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hsd : s ^ d ≤ (4 : ℝ) ^ d :=
    Real.rpow_le_rpow hs0 (by linarith) hd
  have hlogpos : 0 < Real.log D := Real.log_pos hD
  have hratio : s ^ d / Real.log D ≤ 1 :=
    (div_le_one hlogpos).2 (hsd.trans hlog)
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := by positivity
  have hperturb : (1 + s ^ d / Real.log D) ^ s ≤ 16 := by
    calc
      (1 + s ^ d / Real.log D) ^ s ≤ (2 : ℝ) ^ s :=
        Real.rpow_le_rpow hbase0 (by linarith) hs0
      _ ≤ (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hshi
      _ = 16 := by norm_num

  have hanti : AntitoneOn (weightedHat H .minus) (Icc (2 : ℝ) s) :=
    weightedHat_antitoneOn_Icc_closed hH .minus (by norm_num [ErrorSign.epsilon])
  have hweighted := hanti ⟨le_rfl,hslo⟩ ⟨hslo,le_rfl⟩ hslo
  rw [hH.initial_minus 2 (by norm_num) le_rfl] at hweighted
  have hT : 0 ≤ H.Tminus s := (hH.positive .minus s (by linarith)).le
  have hsT : s * H.Tminus s ≤ 1 := by
    have hw : s ^ 2 * H.Tminus s ≤ 2 := by
      simpa [weightedHat, Section13HatLayers.T] using hweighted
    nlinarith [mul_nonneg (show 0 ≤ s * (s-2) by exact mul_nonneg hs0 (by linarith)) hT]
  rw [errorEnvelope_even hN]
  rw [mul_assoc]
  exact (mul_le_mul hperturb hsT (mul_nonneg hs0 hT) (by norm_num)).trans_eq (mul_one _)

theorem eventually_all_even_depth_suzuki_error_lower_window
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {C K d Δ ρ : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hΔ : 0 < Δ)
    (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ N : ℕ, Even N → ∀ s : ℝ,
      2 ≤ s → s ≤ 4 →
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) ∧
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) < ρ := by
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-Δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hΔ).comp Real.tendsto_log_atTop
  let A : ℝ := C * Real.exp (Real.sqrt K) * 16
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsmall : ∀ᶠ D : ℝ in atTop, A * (Real.log D) ^ (-Δ) < ρ := by
    have hmul : Tendsto (fun D : ℝ => A * (Real.log D) ^ (-Δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (𝓝 A)).mul hdecay)
    exact (tendsto_order.1 hmul).2 ρ hρ
  have hlargeLog : ∀ᶠ D : ℝ in atTop, (4 : ℝ) ^ d ≤ Real.log D :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((4 : ℝ) ^ d))
  filter_upwards [hsmall, hlargeLog, eventually_gt_atTop (1 : ℝ)] with D hsmallD hlogD hD
  intro N hN s hslo hshi
  have hE := errorEnvelope_even_le_sixteen_on_lower_window H hH hN hd hD hlogD hslo hshi
  have hE0 : 0 ≤ errorEnvelope H N D d s :=
    errorEnvelope_nonneg H N hD (by linarith)
      (hH.positive (ErrorSign.ofDepth N) s (by linarith)).le
  have hlog0 : 0 ≤ Real.log D := (Real.log_pos hD).le
  have hdecay0 : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlog0 _
  constructor
  · positivity
  · calc
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) ≤ A * (Real.log D) ^ (-Δ) := by
            apply mul_le_mul_of_nonneg_right _ hdecay0
            dsimp [A]
            exact mul_le_mul_of_nonneg_left hE
              (mul_nonneg hC (Real.exp_pos _).le)
      _ < ρ := hsmallD

def firstFactor (s : ℝ) := 2*Real.exp Real.eulerMascheroniConstant*Real.log (s-1)/s

theorem firstFactor_exact {s : ℝ} (hs : 2 ≤ s) (h4 : s ≤ 4) :
    suzukiContinuousLowerFactor s = firstFactor s := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail firstFactor
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    jr1965Section13HatSourceContract hs h4, suzukiLowerSieveFactorFirstInterval_eq_log hs h4,
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract]

theorem lower_window {K ε : ℝ} (hK : 2 ≤ K)
    (hε : 0 < ε) : ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ s : ℝ, 2 ≤ s → s ≤ 4 → ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K → 2 ≤ ⌈(D:ℝ)^(1/s)⌉₊ →
      let z := ⌈(D:ℝ)^(1/s)⌉₊
      (firstFactor s-ε)*suzukiVProduct S (z:ℝ) ≤
        LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  have hsrc : SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) (7:ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16:ℝ) 4 (by norm_num)
  obtain ⟨DE,hE⟩ := eventually_atTop.1 (eventually_all_even_depth_suzuki_error_lower_window
    (H := jr1965Section13HatLayers) (C := C) (K := K) (d := 16) (Δ := 1/2) (ρ := ε)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) (by norm_num) (by norm_num) hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD s hs h4 S hlocal hz
  have h₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D:ℝ) := Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D:ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  let z := ⌈(D:ℝ)^(1/s)⌉₊
  have he := (hE (D:ℝ) hDE (2*((suzukiSupportedBelow S z).card+1)) (even_two_mul _) s hs h4).2
  have hm := h S K hK hlocal D h₂ s hs (h4.trans (hσ _ hDσ)) hz
  change suzukiVProduct S (z:ℝ)*(suzukiContinuousLowerFactor s - _) ≤ _ at hm
  rw [firstFactor_exact hs h4] at hm
  change (_-ε)*suzukiVProduct S (z:ℝ) ≤ _
  rw [mul_comm (_-ε)]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left he.le _) (suzukiVProduct_pos S _).le).trans hm


end
end SignedDebit.Sieve
