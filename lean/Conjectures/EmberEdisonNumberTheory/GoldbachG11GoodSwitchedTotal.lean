import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.LiLiuGoldbachG11EffectiveProductSupport
import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.LiLiuGoldbachG11ProductCoefficient
import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.LiLiuGoldbachG11ProductGrouping
import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.LiLiuGoldbachG11SwitchedMother
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9GridIndex
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeSW
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9MainUpper
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9MotherSieve
import Conjectures.EmberEdisonNumberTheory.GoldbachG11GoodSwitchedTotal.MathlibNt.SieveTheory.LiLiuGoldbachG11MixedAnalyticCount
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.LiLiuGoldbachBasicToSieve
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.LiLiuGoldbachClosedTriples

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.GoldbachG11GoodSwitchedTotal :
    (∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 1 < K ∧
    ∀ A : ℕ, ∀ ε ρ δ θ : ℝ, 0 < ε → ε ≤ 1 → 1 < ρ → ρ ≤ 5 / 4 →
      0 < δ → δ < 1 / 4 → 0 < θ → θ < 1 / 8 →
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        let z := (N : ℝ) ^ (4 / 53 : ℝ)
        let b := (N : ℝ) ^ (4 / 33 : ℝ)
        let atoms := ((MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11ProductSupport N z b) ×ˢ Finset.range N).filter
          (fun v : ℕ × ℕ => v.2 ∈ MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11ProductFirstPrimeFiber N ε z v.1)
        let used := atoms.image (fun v : ℕ × ℕ =>
          (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9GridIndex ρ v.2, MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9GridIndex ρ v.1))
        let euler := ∏ p ∈ MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9SievePrimes N (Real.sqrt N), (1 - 1 / ((p : ℝ) - 1))
        let localMain := fun k : ℕ × ℕ =>
          let long := (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11EffectiveProductSupport N ε).filter
            (fun m : ℕ => ρ ^ k.2 ≤ (m : ℝ) ∧ (m : ℝ) < ρ ^ (k.2 + 1) ∧ ρ ^ k.1 ≤ (m.minFac : ℝ))
          let short := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.primeSWInterval ((⌈max (ρ ^ k.1) z⌉ : ℝ) - 1) ((⌈ρ ^ (k.1 + 1)⌉ : ℝ) - 1)
          let level := if ρ ^ k.1 ≤ (N : ℝ) ^ (1 / 10 : ℝ)
            then (N : ℝ) ^ (5 / 9 - δ) / ((2 / 3 : ℝ) * ρ ^ k.1) ^ (5 / 9 : ℝ)
            else (N : ℝ) ^ (1 / 2 - δ)
          MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9UpperFactor N level C K θ * euler * (1 + 1 / (z - 2)) ^ 21 *
            (∑ v ∈ long ×ˢ short, (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11ProductCoefficient N z b v.1 : ℝ) * MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.primeSWBeta v.2)
        (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11GoodSwitchedTotal N ε z b : ℝ) ≤
          (∑ k ∈ used, localMain k) + 5 * (N : ℝ) / Real.log (N : ℝ) ^ A) := by
  have h := MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachG11GoodSwitchedTotal_le_analyticMain
  exact h
