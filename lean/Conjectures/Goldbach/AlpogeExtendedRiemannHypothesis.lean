import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
The comparison and Hecke results in the B05 dependency are from OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. This argument extends the
strip conclusion to the whole open right half-plane by nonvanishing.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith

theorem Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis : (∀ (F : Type) [Field F] [NumberField F],
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)) := by
  intro F _ _
  have line : CriticalLine :=
    critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound
  obtain ⟨g, hg, h₁, agree, strip⟩ := line F
  refine ⟨g, hg, agree, ?_⟩
  intro s hs hz
  rcases lt_or_ge s.re 1 with h | h
  · exact strip s hs h hz
  have ne : s ≠ 1 := by
    rintro rfl
    exact h₁ hz
  -- For Re s ≥ 1, use nonvanishing for the trivial Hecke character.
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have cont : IsContinuation F g := ⟨hg, h₁, agree⟩
  have hzeta : meromorphicZeta g s = 0 := (meromorphicZeta_zero_iff ne).mpr hz
  rw [cont.meromorphicZeta_eq_L] at hzeta
  exact (Prime.PIT.Analytic.nonvanishing F h ne hzeta).elim
