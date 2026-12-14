import Conjectures.EmberEdisonNumberTheory.OaiErhEulerUniqueness.EulerFactors
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing
import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.LFunction.Artin
import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.AnalyticContinuation
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

/- Based on OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original module ExtendedRiemannHypothesis/LFunction/CriticalStrip.
SPDX-License-Identifier: Apache-2.0. -/

theorem Conjectures.EmberEdisonNumberTheory.OaiErhHeckeArtinCriticalStrip : OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeCriticalStrip ∧ OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinCriticalStrip := by
  classical
  letI : OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.{0} := OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory
  letI := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  letI := OAI.NumberTheory.Transcendence.Artin.Euler.theory
  have hH := Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing
  exact ⟨OAI.NumberTheory.ExtendedRiemannHypothesis.heckeCriticalStrip_of_nonvanishing hH,
    OAI.NumberTheory.ExtendedRiemannHypothesis.artinCriticalStrip_of_nonvanishing (OAI.NumberTheory.ExtendedRiemannHypothesis.artinNonvanishing_of_hecke hH)⟩
