import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finsupp.Weight

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
section

/-!
# Long jets: concentration + dimension count (statement)

For transformations of the positive-slot polynomials as below, construct a
nonzero simultaneous *image*, with typical monomials and low-cost coefficients
in every chart. Two key estimates:

* Concentration of row weights about a common value `D` on an energy simplex,
  with high moments controlling also the energy slack
  (cf. Main, lem:row-weights). We use energy `(2j-1)p^j`.
* Slow dimension growth for coefficients of bounded cost. Typical coordinates
  hence give large finite-dimensional spaces almost invariant under elementary
  transforms: the cost per output coefficient is small on typical monomials
  and the high moment controls the tail.

This module states a shared linear-algebra construction assuming the elementary
transition estimates; establishing those estimates and supplying the relevant
determinant twist are separate tasks.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

/-- Polynomial expressions of total degree `≤ t` in elements of `S`. -/
def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥

/-- Exponents: row `i` and slot `j = j'+1` with `j' : Fin m`. -/
abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ

variable {I : Type} {m : ℕ}

open Classical in
def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0

/-- Shifted energy. -/
def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)

variable [Fintype I]

/-- Total deviation of row weights. -/
def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|

/-- Elementary transformation (e.g. coordinate change, with an appropriate
twist already applied). -/
structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))

/-- Small polynomials. -/
structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)

/-- Simultaneous small image at one scale, for a bounded number of charts,
coeff generators, and elementary transformations in each path. -/
def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f

/-- First take `m` large, then `T` large. -/
def LongJets : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale I m p (T * (p : ℝ)^m) L H δ

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

end
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.Deviation
section

/-! Deviation and internal concentration interface. -/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {I : Type} [Fintype I] {m : ℕ}

/-- Deviation including the slack from an energy cap. -/
def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)

def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D

/-- Concentration at one scale with an energy cap. The weighted count comparison
is phrased to include the cost of atypical coordinates. -/
def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card

/-- Uniform concentration as needed for `LongJets`. -/
def Concentration : Prop :=
  ∀ (I : Type) [Fintype I] (b τ a c : ℝ), 0 ≤ b → 0 < τ → 0 ≤ a → a < c →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        Concentrated I m p (T * (p : ℝ)^m) b τ a c

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

end
end
end
