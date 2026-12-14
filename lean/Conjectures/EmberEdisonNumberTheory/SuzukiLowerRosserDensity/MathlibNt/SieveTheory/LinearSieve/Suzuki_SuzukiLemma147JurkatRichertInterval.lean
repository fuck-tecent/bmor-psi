import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147JurkatRichertInterval (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem suzukiContinuousLowerFactor_le_adaptive_finiteLowerFactor
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {α : Type*} (carrier : Finset α) {s : ℝ} (hs : 2 ≤ s) :
    suzukiContinuousLowerFactor s ≤
      suzukiFiniteLowerFactor (2 * (carrier.card + 1)) s := by
  have htail :=
    finiteSourceLayer_adaptive_le_suzukiProposition118SourceTMinus
      hH carrier hs
  rw [suzukiContinuousLowerFactor, suzukiContinuousLowerTail,
    suzukiFiniteLowerFactor]
  linarith

theorem exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ D : ℕ, 2 ≤ D →
              ∀ s : ℝ, 2 ≤ s → s ≤ sourceSigma (D : ℝ) d →
                2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
                let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
                let N := 2 * ((suzukiSupportedBelow S z).card + 1)
                suzukiVProduct S (z : ℝ) *
                    (suzukiContinuousLowerFactor s -
                      C * Real.exp (Real.sqrt K) *
                        errorEnvelope H N (D : ℝ) d s *
                          (Real.log (D : ℝ)) ^ (-Δ)) ≤
                  lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  obtain ⟨C1min, hC1min, hheadline⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
      H hH hsrc
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  obtain ⟨C145, Clow, C, hC145, hClow, hC3, hall⟩ := hheadline C1 hC1
  refine ⟨C145, Clow, C, hC145, hClow, hC3, ?_⟩
  intro S K hK hlocal D hD s hs hsSigma hz2
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let N : ℕ := 2 * ((suzukiSupportedBelow S z).card + 1)
  have hNeven : Even N := by
    dsimp [N]
    exact even_two_mul _
  have hN1 : 1 ≤ N := by
    dsimp [N]
    omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.even_iff.mp hNeven, hs]
  have hzD : z ≤ D := by
    dsimp [z]
    exact natCeil_rpow_le_self_on_parityDomain hD hsdom
  have hSuzuki := hall S K hK hlocal N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hdensity := lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
    S (show 1 < D by omega) hzD
  have hEuler := sourceDiscreteEuler_eq_suzukiVProduct_nat S z
  have hfactor :
      suzukiContinuousLowerFactor s ≤ suzukiFiniteLowerFactor N s := by
    dsimp only [N]
    exact suzukiContinuousLowerFactor_le_adaptive_finiteLowerFactor
      hH (suzukiSupportedBelow S z) hs
  have hV : 0 ≤ suzukiVProduct S (z : ℝ) :=
    (suzukiVProduct_pos S (z : ℝ)).le
  have hfactorV := mul_le_mul_of_nonneg_left hfactor hV
  dsimp only [z, N] at hSuzuki hdensity hEuler hfactorV ⊢
  rw [suzukiFiniteLowerFactor] at hfactorV
  rw [hdensity, hEuler]
  linarith

theorem exists_lowerRosserDensity_dimensionOneLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ D : ℕ, 2 ≤ D →
              ∀ s : ℝ, 4 ≤ s → s ≤ 6 →
                s ≤ sourceSigma (D : ℝ) d →
                2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
                let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
                let N := 2 * ((suzukiSupportedBelow S z).card + 1)
                suzukiVProduct S (z : ℝ) *
                    (SwitchingPrinciple.dimensionOneLowerLinearSieveFactor s -
                      C * Real.exp (Real.sqrt K) *
                        errorEnvelope H N (D : ℝ) d s *
                          (Real.log (D : ℝ)) ^ (-Δ)) ≤
                  lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  obtain ⟨C1min, hC1min, hbound⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      H hH hsrc
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  obtain ⟨C145, Clow, C, hC145, hClow, hC, hall⟩ := hbound C1 hC1
  refine ⟨C145, Clow, C, hC145, hClow, hC, ?_⟩
  intro S K hK hlocal D hD s hs4 hs6 hsSigma hz2
  have h := hall S K hK hlocal D hD s (by linarith) hsSigma hz2
  rw [suzukiContinuousLowerFactor_eq_dimensionOne_of_sourceContract
    hH hs4 hs6] at h
  exact h

end MathlibNt.SieveTheory
