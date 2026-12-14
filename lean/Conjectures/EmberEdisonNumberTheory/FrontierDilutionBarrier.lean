import Conjectures.EmberEdisonNumberTheory.FrontierRowEnergy
import Conjectures.EmberEdisonNumberTheory.FrontierDilutionBarrier.Goldbach.Barrier2Counting
import Conjectures.EmberEdisonNumberTheory.FrontierDilutionBarrier.Goldbach.Barrier2Smooth

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDilutionBarrier :
    (by
  classical
  exact ∀ N : ℕ, 17 ≤ N →
      let Λ₁ := fun n : ℕ => if n.Prime then Real.log n else 0
      let P := Nat.findGreatest (fun c =>
        ((((Finset.range N).filter (fun p => p.Prime ∧ p < N - p ∧ (N - p).Prime)).filter
          (fun p => p ≤ c)).card ≤ 3)) ((N - 1) / 2)
      ∃ w : ℕ → ℝ,
        ((∀ n, w n ≠ 0 → n.Prime ∧ n < N) ∧
          (∀ n, 0 ≤ w n ∧ w n ≤ 3 * Λ₁ n) ∧
          (∀ a b : ℕ, a + b = N → w a * w b = 0)) ∧
        (∀ n, w n ≤ 2 * Λ₁ n) ∧
        (∀ y ≤ N, |∑ n ∈ Finset.Icc 1 y, (w n - Λ₁ n)| ≤ 7 * Real.log N) ∧
        (∀ n ≤ P, w n = Λ₁ n) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y ≤ N,
          ‖∑ n ∈ Finset.Icc 1 y, ((w n - Λ₁ n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
            26 * Real.sqrt ((y : ℝ) + 1) * Real.log N) ∧
        (∀ k ≤ N ^ 3, ∀ y ≤ N,
          ‖∑ n ∈ Finset.Icc 1 y, ((w n - Λ₁ n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.ofReal ((n : ℝ) * ((k : ℝ) / (N : ℝ) ^ 3)) * Complex.I)‖ ≤
            26 * Real.sqrt ((y : ℝ) + 1) * Real.log N) ∧
        (∀ f : ℕ → ℝ, |∑ n ∈ Finset.Icc 1 N, (w n - Λ₁ n) * f n| ≤
          7 * Real.log N * (|f N| + ∑ n ∈ Finset.Ico 1 N, |f (n + 1) - f n|)) ∧
        (|∑ n ∈ Finset.Icc 1 N, (w n - Λ₁ n) / (n : ℝ)| ≤ 7 * Real.log N / ((P : ℝ) + 1))) := by
  classical
  intro N hN
  obtain ⟨σ, hc, he⟩ := Goldbach.Barrier2.exists_good N hN
  exact ⟨Goldbach.Barrier2.weight N σ, Goldbach.Barrier2.weight_basic N σ,
    fun n => (Goldbach.Barrier2.weight_majorant N σ n).2,
    fun _ hy => Goldbach.Barrier2.weight_prefix hy σ,
    fun _ hn => Goldbach.Barrier2.weight_exact hN σ hn, hc, he,
    Goldbach.Barrier2.weight_smooth hN σ, Goldbach.Barrier2.weight_mertens hN σ⟩
