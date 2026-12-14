import Mathlib
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta
import Conjectures.EmberEdisonNumberTheory.OeisA114362OddZetaRatio.A114362

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/schanuel_consequences/Mark/A114362.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA114362OddZetaRatio : (∀ (n : ℕ), 1 < n → Odd n →
      Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re)) := by
  intro n hn hodd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m + 3 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - 1, by omega⟩
  apply MarkA114362.key n hn
  have h := Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  let indices : Fin 2 → Option ℕ := ![none, some m]
  have hi : Function.Injective indices := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [indices]
  convert h.comp indices hi using 1
  funext i
  fin_cases i
  · rfl
  · simp [indices, hm]
