import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part015Headline
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part027LogScaled
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part119Quotient

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Numerical.Descend
section

/-! Ordinary independence from scaled independence. -/

section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith

open IntermediateField

theorem LogAI.assemblyStep.{u} (h : LogAIScaled.{u}) : LogAI.{u} := by
  intro ι ℓ hℓ li
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  exact (ai_bot.mp ((h ι ℓ hℓ li σ).mono_base bot_le)).of_comp σ.ι

theorem ExpOverLog.assemblyStep (h : ExpOverLogScaled) : ExpOverLog := by
  intro β hβ hh
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  rw [← mem_acl, ← map_mem_acl σ.ι, mem_acl] at hh
  exact h β hβ σ (hh.mono_base le_sup_right)

end OAI.NumberTheory.Transcendence.Exponential

end
end
