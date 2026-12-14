import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiErhEulerUniqueness.EulerFactors
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeContinuation.HeckeTransport
import Conjectures.EmberEdisonNumberTheory.OaiErhEulerUniqueness.EulerUniqueness
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/Hecke.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiErhHeckeContinuation : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K]
      (χ : OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeCharacter K),
      ∃ D, OAI.NumberTheory.ExtendedRiemannHypothesis.HasHeckeEulerFactors χ D ∧
        ∀ S, ∃! L : ℂ → ℂ,
          OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction D S L ∧
          ∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) := by
  classical
  intro K _ _ χ
  letI : OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.{0} :=
    OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory
  let θ := OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeTransport.asHecke χ
  refine ⟨θ.eulerDen,
    OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeTransport.euler_asHecke χ, ?_⟩
  intro S
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := i.equivFieldRange.toRingEquiv
  letI : NumberField i.fieldRange := NumberField.of_ringEquiv _ _ e
  let ψ := θ.baseChange e.toRingHom
  let T := (OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv e).symm.finsetCongr S
  have hh : OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction θ.eulerDen S (ψ.L T) :=
    OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeTransport.transport θ S e
  refine ⟨ψ.L T, ⟨hh, ?_⟩, ?_⟩
  · intro s _ hs
    exact ψ.L_analyticAt T (fun _ => ne_of_apply_ne Complex.re hs.ne)
  · intro L hL
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction.unique hL.1 hh
