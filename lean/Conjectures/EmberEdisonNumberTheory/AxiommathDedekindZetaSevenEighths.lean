import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiErhDedekindZetaCriticalLine
import Conjectures.EmberEdisonNumberTheory.OaiHeckeLineOneNonvanishing
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath and OpenAI.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/Main.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathDedekindZetaSevenEighths : (∀ (K : Type) [Field K] [NumberField K],
      ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧
        (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) ∧
        ∀ s : ℂ, 7 / 8 < s.re → s ≠ 1 → Z s ≠ 0) := by
  intro K _ _
  letI : OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.{0} :=
    OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory
  obtain ⟨g, hg⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.exists_of_trivialL K
  let χ : OAI.NumberTheory.Transcendence.Arith.CFT.Hecke K := 1
  refine ⟨χ.L ∅, ?_, ?_, ?_⟩
  · intro s hs
    rw [← hg.meromorphicZeta_eq_L]
    exact (hg.analyticAt (show s ≠ 1 from hs)).differentiableAt.differentiableWithinAt
  · exact fun s hs => OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K hs
  · intro s hs hne
    rcases lt_trichotomy s.re 1 with h | h | h
    · exact Conjectures.EmberEdisonNumberTheory.OaiErhDedekindZetaCriticalLine.2 K ∅ s
        (by linarith) h (by linarith)
    · exact Conjectures.EmberEdisonNumberTheory.OaiHeckeLineOneNonvanishing K χ ∅ s h (Or.inl hne)
    · exact χ.L_ne_zero ∅ h
