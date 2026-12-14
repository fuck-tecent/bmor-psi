import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part004Columns

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.ME.Spec
section

/-!
# Binomial exclusion inputs (papers 3,4)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

/-- Separation from algebraic numbers of fixed but arbitrary bounded degree,
at a cost linear in logarithmic height. -/
def Separated (z : ℂ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d →
    Real.exp (-C * (1 + Arith.height κ)) ≤ ‖z - κ‖

/-- The mixed binomial exclusion for exponentials and (powers of)
the Tate period, in the basic case of Tate degree one. Other nonzero
degrees follow using roots. -/
def TateSeparation : Prop :=
  ∀ α : qbar, Separated ((2 * Real.pi * Complex.I) * Complex.exp α)

def ExpSeparation : Prop :=
  ∀ α : qbar, α ≠ 0 → Separated (Complex.exp α)

def LindemannWeierstrass : Prop :=
  LinearIndependent qbar (fun x : qbar => Complex.exp x)

/-- Arithmetic auxiliary-function part of binomial exclusions, both
Tate and CM versions. -/
def Auxiliary : Prop :=
  ∀ θ : ℂ, θ ≠ 0 → Obstruction θ → ∀ α : qbar, Separated (Complex.exp α / θ)

lemma Separated.transcendental {z : ℂ} (hz : Separated z) : Transcendental qbar z := by
  intro h
  have hm := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure qbar ℂ),
    IntermediateField.mem_bot] at hm
  obtain ⟨κ, hκ⟩ := hm
  change (κ : ℂ) = z at hκ
  obtain ⟨C, _, hb⟩ := hz (minpoly ℚ κ).natDegree
  have := hb κ le_rfl
  rw [hκ, sub_self, norm_zero] at this
  exact (Real.exp_pos _).not_ge this

end OAI.NumberTheory.Transcendence.Exponential.ME

end
end
end
