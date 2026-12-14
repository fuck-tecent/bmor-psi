import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeContinuation.HeckeTransport
import Conjectures.EmberEdisonNumberTheory.OaiHeckeLineOneNonvanishing

/- Uses the Hecke models and continuation results of OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. SPDX-License-Identifier: Apache-2.0. -/

open Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology

theorem Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip :
    OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeNonvanishing →
      ∀ (K : Type) [Field K] [NumberField K] (ψ : OAI.NumberTheory.Transcendence.Arith.CFT.Hecke K)
        (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K)) (s : ℂ),
        (1 / 2 : ℝ) < s.re → (s ≠ 1 ∨ ψ ≠ 1) → ψ.L S s ≠ 0 := by
  classical
  intro hStrip K _ _ ψ S s hs hpole
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  rcases lt_trichotomy s.re 1 with hleft | hboundary | hright
  · let k : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let e := k.equivFieldRange.toRingEquiv
    letI : NumberField k.fieldRange := NumberField.of_ringEquiv _ _ e
    let θ := ψ.baseChange e.toRingHom
    let T := (finPlaceEquiv e).symm.finsetCongr S
    have hθ : θ.L T s ≠ 0 := hStrip k.fieldRange θ T s (by linarith) hleft hs.ne'
    have hsame := HeckeTransport.transport ψ S e
    have heq : ψ.L S = θ.L T := by
      apply Thesis.meroNF_ext (x := 2) (ψ.L_meromorphicNFOn S) hsame.nf
      apply eventually_nhdsWithin_of_eventually_nhds
      have hr : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
        Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
      filter_upwards [hr] with z hz
      exact (ψ.L_hasProd S hz).unique (hsame.euler z hz)
    rw [heq]
    exact hθ
  · exact Conjectures.EmberEdisonNumberTheory.OaiHeckeLineOneNonvanishing K ψ S s hboundary hpole
  · exact ψ.L_ne_zero S hright
