import Mathlib.Computability.Partrec
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Ramification
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part006LocalLoss

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Statements
section

namespace OAI.NumberTheory.Vojta
noncomputable section
def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

end
end OAI.NumberTheory.Vojta

end

-- OAI.NumberTheory.Vojta.Unbounded.FieldTerms
section

section
noncomputable section

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Vojta.Unbounded

/-- Base-field cost Bᵤ(F). -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification T(E/F). -/
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.ProjectiveRadical
section

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded
open NumberField IsDedekindDomain

variable {ι E : Type} [Field E] [NumberField E]

/-- Absolute logarithmic projective height of a tuple. -/
def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- Logarithmic radical: primes where the orders aren't all the same,
counted with log norm / absolute degree. -/
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
section

/-!
# Linear forms bound with effective degree control (interface)

A version of the paper's thm:forms with the following conventions.

* It's enough to handle unimodular frames over ℤ as basis changes, and
  we allow a list of just some bases.
* View a basis as an arbitrary tuple indexing entries in a finite tuple
  of form-values. They are not required actually independent or even
  nonrepeating; the change of basis data and pointwise relations are
  the only hypotheses connecting them.
* Rather than the field cost involving generators, already use the simpler
  (larger) one involving the degree and discriminant.
* State for arbitrary local selection function (in particular can
  select the maximizing basis at each place).
* Effective here refers just to an upper bound for the degree, and
  is expressed for an integer parameter `E` which scales as 1/ε.
  No control on the height of the equation or on the constant in the
  Diophantine bound.

`α` indexes coordinates in a basis, `β` indexes bases,
`γ` indexes form-values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Fintype (card)

/-- Coefficient of projective height in the linear forms bound. -/
def factor (α γ : Type) [Fintype α] [Fintype γ] (E : ℕ) : ℝ :=
  card α + 100 * (card α : ℝ) ^ 2 * card γ / E

/-- Linear forms bound interface. `idx` gives the list of indices of the
entries in each basis. `M` is to take basis coordinates *to* reference
basis coordinates. `deg` is the function giving the degree of the
exceptional polynomial from the number of coordinates in a basis,
number of bases, and parameter `E`. -/
def UniformFormsBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type)
    [Fintype α] [DecidableEq α] [Nontrivial α]
    [Fintype β] [DecidableEq β] [Nontrivial β],
  let d := deg (card α) (card β)
  Computable d ∧
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (idx : β → α → γ) (base : β) (M : β → (Matrix α α ℤ)ˣ)
    (E : ℕ), 10 * card α ≤ E →
  ∃ P : MvPolynomial α ℚ, P ≠ 0 ∧ P.IsHomogeneous (d E) ∧
  ∀ u : ℝ, 0 < u → ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
    aeval (a ∘ idx base) P ≠ 0 →
    (∀ i, a i ≠ 0) →
    (∀ b, ((M b).val.map (Int.castRingHom K)).mulVec (a ∘ idx b) = a ∘ idx base) →
    ∀ sel : Place K → β,
      Gauge.mean (fun v => ∑ i, lam a v (idx (sel v) i)) ≤
        factor α γ E * projectiveHeight a + radical a + C * cost u K

end OAI.NumberTheory.Vojta.Unbounded.LinearForms

end
end
end
