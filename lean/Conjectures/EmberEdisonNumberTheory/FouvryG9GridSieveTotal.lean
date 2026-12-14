import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9GridCarrier
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9RectangleSieve
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9SieveTotal

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.FouvryG9GridSieveTotal :
    (∀ (A : ℕ) {e ε δ η ρ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hεa : ε < 4/53) (hεδ : ε < δ) (hδ : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4), ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ P : (ℕ × ℕ × ℕ) → Finset ℕ, ∀ z : (ℕ × ℕ × ℕ) → ℝ, (∀ k ∈ MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9GridUsed N e ρ, ∀ p ∈ P k, p.Prime) → (∀ k ∈ MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9GridUsed N e ρ, ∀ p ∈ P k, p.Coprime N) → (∀ k ∈ MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9GridUsed N e ρ, ∀ p ∈ P k, (p : ℝ) < z k) → (∑ k ∈ MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9GridUsed N e ρ, MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RectangleSifted N ρ k (P k)) ≤ (∑ k ∈ MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9GridUsed N e ρ, MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RectangleMain N ρ δ η k (P k) (z k)) + (N : ℝ)/Real.log (N : ℝ)^A) := by
  exact MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9Sieve_total
