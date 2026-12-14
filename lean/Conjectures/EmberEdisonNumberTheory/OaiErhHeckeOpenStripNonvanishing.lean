import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeContinuation.HeckeTransport
import Conjectures.EmberEdisonNumberTheory.OaiErhDedekindZetaCriticalLine
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing.ExtendedRiemannHypothesis_LFunction_Orders

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/Orders.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing : (OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeNonvanishing) := by
  classical
  letI : OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.{0} := OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory
  letI := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  letI := OAI.NumberTheory.Transcendence.Artin.Euler.theory
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.heckeNonvanishing_of_trivial
    (fun K _ s hs ht hoff => Conjectures.EmberEdisonNumberTheory.OaiErhDedekindZetaCriticalLine.2 K ∅ s hs ht hoff)
