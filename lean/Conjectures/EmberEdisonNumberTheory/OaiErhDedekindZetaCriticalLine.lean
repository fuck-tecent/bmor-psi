import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.DedekindZeta
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ComparisonUnboundedGain

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiErhDedekindZetaCriticalLine : (by
  classical
  exact
    OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine ∧
    ∀ (K : Type) [Field K] [NumberField K] (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K)) (s : ℂ),
      0 < s.re → s.re < 1 → s.re ≠ 1 / 2 →
        (1 : OAI.NumberTheory.Transcendence.Arith.CFT.Hecke K).L S s ≠ 0) := by
  classical
  letI : OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.{0} :=
    OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory
  have line : OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine :=
    OAI.NumberTheory.ExtendedRiemannHypothesis.critical_line_of_comparison OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes
      OAI.NumberTheory.ExtendedRiemannHypothesis.arithmeticBound OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound
  refine ⟨line, ?_⟩
  intro K _ _ S s hlo hhi hoff
  obtain ⟨g, hg, hg₁, hagree, hzeros⟩ := line K
  have hcont : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation K g := ⟨hg, hg₁, hagree⟩
  have hs : s ≠ 1 := by
    rintro rfl
    exact lt_irrefl _ hhi
  have hbase : (1 : OAI.NumberTheory.Transcendence.Arith.CFT.Hecke K).L ∅ s ≠ 0 := by
    rw [← hcont.meromorphicZeta_eq_L, Ne, OAI.NumberTheory.ExtendedRiemannHypothesis.meromorphicZeta_zero_iff hs]
    exact fun hz => hoff (hzeros s hlo hhi hz)
  rw [OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_excision]
  exact mul_ne_zero hbase
    (Finset.prod_ne_zero_iff.mpr fun v _ => (1 : OAI.NumberTheory.Transcendence.Arith.CFT.Hecke K).eulerDen_ne_zero v hlo.ne')
