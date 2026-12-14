import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.NumberTheory.PrimeCountingSubset

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.NumberTheory.LevelOfDistribution (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open Real

namespace Nat

def HasLevelOfDistribution (S : Set ℕ) (θ : ℝ) (Ξ : ℕ) : Prop :=
  ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊ with Nat.gcd q Ξ = 1,
      ⨆ a : (ZMod q)ˣ, |((Real.primeCountingZModWithin x q a (S)) : ℝ) - ((Real.primeCountingWithin x (S)) : ℝ) / q.totient| ≤ c * x / (Real.log x) ^ A

lemma hasLevelOfDistribution_def (S : Set ℕ) (θ : ℝ) (Ξ : ℕ) : HasLevelOfDistribution S θ Ξ ↔
    ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
      ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊ with Nat.gcd q Ξ = 1,
        ⨆ a : (ZMod q)ˣ, |((Real.primeCountingZModWithin x q a (S)) : ℝ) - ((Real.primeCountingWithin x (S)) : ℝ) / q.totient| ≤
        c * x / (Real.log x) ^ A := Iff.rfl

lemma hasLevelOfDistribution_inter_Prime {S : Set ℕ} {θ : ℝ} {Ξ : ℕ} :
    HasLevelOfDistribution (S ∩ {p | p.Prime}) θ Ξ ↔ HasLevelOfDistribution S θ Ξ := by
  simp only [hasLevelOfDistribution_def, Real.primeCountingZModWithin_inter_setOf_prime,
    Real.primeCountingWithin_inter_setOf_prime]

lemma hasLevelOfDistribution_zero {S : Set ℕ} {Ξ : ℕ} : HasLevelOfDistribution S 0 Ξ := by
  simp only [hasLevelOfDistribution_def, Real.rpow_zero, floor_one, Finset.Icc_self]
  intro _ _
  refine ⟨1, by positivity, fun x _ ↦ ?_⟩
  calc _
      = ∑ q ∈ {1}, ⨆ a : (ZMod q)ˣ, |((Real.primeCountingZModWithin x q a (S)) : ℝ) - (Real.primeCountingWithin x (S)) / (Nat.totient q)| := by
        congr
        simp
    _ = ⨆ a : (ZMod 1)ˣ, |((Real.primeCountingZModWithin x 1 a (S)) : ℝ) - (Real.primeCountingWithin x (S)) / (Nat.totient 1)| := Finset.sum_singleton _ _
    _ = 0 := by simp
    _ ≤ _ := div_nonneg (by positivity) (by positivity [log_nonneg (x := x) <| by linarith])

lemma hasLevelOfDistribution_of_le {S : Set ℕ} {ϑ : ℝ} {Ξ : ℕ}
    (hlevel : HasLevelOfDistribution S ϑ Ξ) {θ : ℝ} (hθ : θ ≤ ϑ) :
    HasLevelOfDistribution S θ Ξ := by
  rw [hasLevelOfDistribution_def]
  intro A hA
  obtain ⟨c, hc₁, hc₂⟩ := hlevel A hA
  refine ⟨c, hc₁, fun x hx ↦ ?_⟩
  have h_le_pow_vartheta : x ^ θ ≤ x ^ ϑ :=
    (Real.strictMono_rpow_of_base_gt_one (b := x) (by linarith)).monotone hθ
  calc _
      ≤ ∑ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊ with q.gcd Ξ = 1,
            ⨆ a : (ZMod q)ˣ, |((Real.primeCountingZModWithin x q a (S)) : ℝ) - (Real.primeCountingWithin x (S)) / (Nat.totient q)| := by
        gcongr
        intro i hi₁ hi₂
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and, and_imp] at hi₁ hi₂
        apply iSup_nonneg
        grind
    _ ≤ _ := hc₂ x hx

lemma hasLevelOfDistribution_of_nonpos {S : Set ℕ} {θ : ℝ} (hθ : θ ≤ 0) {Ξ : ℕ} :
    HasLevelOfDistribution S θ Ξ :=
  hasLevelOfDistribution_of_le hasLevelOfDistribution_zero hθ

end Nat
