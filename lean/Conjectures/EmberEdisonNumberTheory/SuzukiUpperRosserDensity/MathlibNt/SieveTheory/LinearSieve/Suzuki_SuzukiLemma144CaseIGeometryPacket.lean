import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma144IHInstantiation
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIGeometryPacket (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators
open Filter Finset Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
structure CaseIPreThresholdGeometryPacket
    (D : ℕ) (d s : ℝ) : Prop where
  hD4 : 4 ≤ D
  hsigma : 1 < sourceSigma (D : ℝ) d
  hpowerSigma : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
  hpowerS : 2 ≤ (D : ℝ) ^ (1 / s)
  hpowerOrder :
    (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (D : ℝ) ^ (1 / s)

set_option maxHeartbeats 1200000 in
theorem exists_caseI_preThreshold_geometry_packet
    (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧
      ∀ (D _N : ℕ), D0 ≤ (D : ℝ) →
      ∀ s : ℝ, 2 ≤ s → s ≤ sourceSigma (D : ℝ) d →
        CaseIPreThresholdGeometryPacket D d s := by
  obtain ⟨Dσ, hDσ, hσ⟩ :=
    exists_sourceSigma_geometry_threshold d hd
  let D0 : ℝ := max Dσ 4
  refine ⟨D0, hDσ.trans_le (le_max_left _ _), ?_⟩
  intro D N hD s hs hsσ
  have hDσD : Dσ ≤ (D : ℝ) := (le_max_left Dσ 4).trans hD
  have hD4R : (4 : ℝ) ≤ (D : ℝ) := (le_max_right Dσ 4).trans hD
  have hD4 : 4 ≤ D := by exact_mod_cast hD4R
  obtain ⟨hσ3aux, _hroot, hpowσaux⟩ := hσ (D : ℝ) hDσD
  have hσ3 : 3 ≤ sourceSigma (D : ℝ) d := by
    simpa [sourceSigma] using hσ3aux
  have hpowσ : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) := by
    simpa [sourceSigma] using hpowσaux
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have horder := rpow_one_div_mono_of_le hD1 hs0 hsσ
  exact {
    hD4 := hD4
    hsigma := (by linarith : 1 < sourceSigma (D : ℝ) d)
    hpowerSigma := hpowσ
    hpowerS := hpowσ.trans horder
    hpowerOrder := horder }

end MathlibNt.SieveTheory
