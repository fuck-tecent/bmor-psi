import Conjectures.EmberEdisonNumberTheory.SuzukiLowerRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma147JurkatRichertInterval

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SuzukiLowerRosserDensity :
    (let H := MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatLayers;
    ∀ d Δ Θ : ℝ, MathlibNt.SieveTheory.SuzukiClaim145SourceParameters d Δ Θ →
      ∃ C1min : ℝ, 0 < C1min ∧
        ∀ C1 : ℝ, C1min ≤ C1 →
          ∃ C145 Clow C : ℝ,
            0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
            ∀ (S : BoundingSieve) (K : ℝ), 2 ≤ K →
              MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K →
              ∀ D : ℕ, 2 ≤ D →
                ∀ s : ℝ, 4 ≤ s → s ≤ 6 →
                  s ≤ MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.sourceSigma (D : ℝ) d →
                  2 ≤ Nat.ceil ((D : ℝ) ^ (1 / s)) →
                  let z := Nat.ceil ((D : ℝ) ^ (1 / s));
                  let P := MathlibNt.SieveTheory.SwitchingPrinciple.suzukiSupportedBelow S z;
                  let N := 2 * (P.card + 1);
                  MathlibNt.SieveTheory.SwitchingPrinciple.suzukiVProduct S (z : ℝ) *
                    (MathlibNt.SieveTheory.SwitchingPrinciple.dimensionOneLowerLinearSieveFactor s -
                      C * Real.exp (Real.sqrt K) *
                        MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.errorEnvelope H N (D : ℝ) d s *
                        (Real.log (D : ℝ)) ^ (-Δ)) ≤
                    MathlibNt.SieveTheory.LinearSieve.lowerRosserSetDensitySum S.nu D P) := by
  dsimp only
  intro d Δ Θ hsrc
  exact MathlibNt.SieveTheory.exists_lowerRosserDensity_dimensionOneLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatLayers
    MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatSourceContract
    hsrc
