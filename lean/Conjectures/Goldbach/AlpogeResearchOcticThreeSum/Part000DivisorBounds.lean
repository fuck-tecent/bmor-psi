import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part105Square
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.Valuation.ValuationSubring

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
section

/-!
# The four-term first-order curve test

This is the test described in the proof of the proposition at paper lines 5795ff., on the
affine chart where the first coordinate is one. Applied to a normalized irreducible equation
of a curve not at the boundary. Genus option `g` is zero or one, `m` is the plane degree, and
`r` the number of marks expected on the normalization. All the conditions in `test`, when
`g m r` and polynomial are fixed, are first-order in field operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open scoped Classical

variable {k : Type} [Field k]

/-- Admissible source type (line or smooth cubic). -/
def Source (g : ℕ) (a b : k) : Prop :=
  g = 0 ∨ g = 1 ∧ 4 * a^3 + 27 * b^2 ≠ 0

/-- Point on the source: `0` codes infinity, `![1, x, y]` codes an affine point. -/
def On (g : ℕ) (a b : k) (p : Fin 3 → k) : Prop :=
  p = 0 ∨ p 0 = 1 ∧ (if g = 0 then p 2 = 0 else p 2 ^ 2 = p 1 ^ 3 + a * p 1 + b)

/-- Cubic list has no term of order one. -/
def Valid (g j : ℕ) : Prop := g = 0 ∨ j ≠ 1

/-- Term with pole of order `j` at infinity (for valid `j`). -/
def term (g j : ℕ) (x y : k) : k :=
  if g = 0 then x^j else if j % 2 = 0 then x^(j/2) else x^((j-3)/2)*y

/-- Term interpreted as section of the line bundle for `m∞` (used for `j ≤ m`). -/
def wt (g m j : ℕ) (p : Fin 3 → k) : k :=
  if Valid g j then (if p 0 = 0 then if j = m then 1 else 0 else term g j (p 1) (p 2)) else 0

/-- Evaluation of section in this presentation. -/
def ev (g : ℕ) {m : ℕ} (s : Fin (m+1) → k) (p : Fin 3 → k) : k :=
  ∑ j, s j * wt g m j p

/-- Conditions on four section evaluations. -/
def Conditions (S : (Fin 3 → k) → Prop) (r : ℕ) (f : MvPolynomial (Fin 2) k)
    (v : Fin 4 → (Fin 3 → k) → k) : Prop :=
  (∀ p, S p → (∑ i, v i p) = 0) ∧
  (∀ p, S p → ∃ i, v i p ≠ 0) ∧
  (∀ i, ∃ p, S p ∧ v i p ≠ 0) ∧
  (∀ p, S p → v 0 p ≠ 0 → f.eval ![v 1 p / v 0 p, v 2 p / v 0 p] = 0) ∧
  (∃ mark : Fin r → Fin 3 → k, Function.Injective mark ∧
    ∀ p, (∃ j, mark j = p) ↔ S p ∧ ∃ i, v i p = 0)

/-- The test: exhibit admissible source and four sections as specified. -/
def test (g m r : ℕ) (f : MvPolynomial (Fin 2) k) : Prop :=
  ∃ a b : k, Source g a b ∧ ∃ s : Fin 4 → Fin (m+1) → k,
    Conditions (On g a b) r f (fun i => ev g (s i))

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.AlgebraicClosure
section

/-!
# Algebraic closure for theorem C

For C we fix an algebraic closure K of ℚ; we take curves over K,
and number fields inside K. For the algorithm's output we can view
elements of K as complex numbers using `toQbar`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open OAI.NumberTheory.Transcendence

/-- The type of complex algebraic numbers. -/
abbrev AlgebraicNumbers : Type := qbar

/-- The fixed algebraic closure. -/
def K : Type := AlgebraicNumbers

-- Keep the field data hidden alongside K.
abbrev dataK : Field K := (inferInstance : Field qbar)
instance : Field K := dataK
instance : CharZero K := (inferInstance : CharZero qbar)
instance : IsAlgClosure ℚ K := (inferInstance : IsAlgClosure ℚ qbar)
instance : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ

def toQbar : K ≃ₐ[ℚ] qbar := AlgEquiv.refl

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Places
section

/-!
# Function fields of curves

Conventions of classical algebraic function field theory (as e.g. in
Stichtenoth), over the algebraically closed ground field K:

* Curve function field = finite extension of a rational function field.
* Points on normalization = places (normalized nontrivial discrete
  valuations trivial on K).
* Genus (of the normalization) = maximum deficiency of a divisor, i.e.
  the `g` such that the Riemann space dimension is `deg D + 1 - g` for
  divisors of sufficiently high degree.

The definitions are phrased to make sense even before introducing
`IsCurve`. Their intended meaning (including finiteness and attainment
for the max defining the genus) holds on curve function fields,
as certified in other modules.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

def Nonconstant (x : F) : Prop :=
  ¬∃ a : K, algebraMap K F a = x

variable (F)

class IsCurve : Prop where
  exists_nonconstant_finite : ∃ x : F, Nonconstant x ∧ Module.Finite K⟮x⟯ F

/-- A place; valuation on nonzero elements, extended by zero at zero. -/
structure Place where
  ord : F → ℤ
  ord_zero : ord 0 = 0
  ord_mul {x y} : x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  min_ord_le {x y} : x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_algebraMap (a : K) : ord (algebraMap K F a) = 0
  exists_ord_one : ∃ z, ord z = 1

abbrev Divisor := Place F →₀ ℤ

variable {F}

namespace Place

variable (P : Place F)

/-- Regularity. -/
abbrev Reg (x : F) : Prop := 0 ≤ P.ord x

/-- Vanishing, with zero included. -/
def Van (x : F) : Prop := x = 0 ∨ 0 < P.ord x

/-- Residue, zero if not regular. -/
def res (x : F) : K :=
  if 0 ≤ P.ord x then Classical.epsilon fun a => P.Van (x - algebraMap K F a)
  else 0

/-- Value including ∞ (`none`). -/
def value (x : F) : Option K :=
  if 0 ≤ P.ord x then some (P.res x) else none

end Place

/-- Degree (sum of the coefficients of a divisor). -/
def deg : Divisor F →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id _

/-- Principal divisor (at zero the zero divisor). -/
def divs (x : F) : Divisor F :=
  Classical.epsilon fun D => ∀ P, D P = P.ord x

def poles (x : F) : Divisor F := (-divs x) ⊔ 0

/-- Map degree (pole degree). -/
def fdeg (x : F) : ℕ := (deg (poles x)).toNat

/-- Riemann space. -/
def space (D : Divisor F) : Submodule K F :=
  { add_mem' := by
      intro x y hx hy
      rcases hx with rfl | hx
      · rwa [zero_add]
      rcases hy with rfl | hy
      · rw [add_zero]; exact .inr hx
      by_cases h : x + y = 0
      · exact .inl h
      exact .inr fun P => (le_min (hx _) (hy _)).trans (P.min_ord_le h)
    carrier := {x | x = 0 ∨ ∀ P, -D P ≤ P.ord x}
    zero_mem' := .inl rfl
    smul_mem' := by
      intro a x hx
      rw [Algebra.smul_def]
      by_cases h : algebraMap K F a * x = 0
      · exact .inl h
      obtain ⟨ha, hx'⟩ := mul_ne_zero_iff.mp h
      refine Or.inr fun P => ?_
      rw [P.ord_mul ha hx', P.ord_algebraMap, zero_add]
      exact (Or.resolve_left hx hx') P }

def ell (D : Divisor F) : ℕ :=
  Module.finrank K (space D)

/-- Genus via maximum deficiency. -/
def genus (F : Type) [Field F] [Algebra K F] : ℕ :=
  ⨆ D : Divisor F, (deg D + 1 - (ell D : ℤ)).toNat

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.ClassificationStatement
section

/-!
# Low genus classification: interface

Used both in the necessity proof for C and in proving correctness of the curve test.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

/-- Weierstrass coordinates for a chosen origin. -/
structure CubicChart (O : Place F) where
  a : K
  b : K
  smooth : 4 * a^3 + 27 * b^2 ≠ 0
  x : F
  y : F
  equation : y^2 = x^3 + algebraMap K F a * x + algebraMap K F b
  poles_x : poles x = Finsupp.single O 2
  poles_y : poles y = Finsupp.single O 3

/-- Additional data and properties: generation, lifting affine points, and
the involution (opposite) and its relation to fibers of the x-coordinate. -/
structure CubicData (O : Place F) extends CubicChart O where
  generate : K⟮x, y⟯ = ⊤
  lift (u v : K) (h : v^2 = u^3 + a*u + b) :
    ∃ P : Place F, P ≠ O ∧ P.res x = u ∧ P.res y = v
  σ : F ≃ₐ[K] F
  σx : σ x = x
  σy : σ y = -y
  σ_involutive : Function.Involutive σ
  div_x (P P' : Place F) (h : P ≠ O) (h' : ∀ z, P'.ord z = P.ord (σ z)) :
    divs (x - algebraMap K F (P.res x)) =
      Finsupp.single P 1 + Finsupp.single P' 1 - Finsupp.single O 2

/-- Classification, output statement for use by other components. -/
class Classification : Prop where
  line {F : Type} [Field F] [Algebra K F] [IsCurve F] (h : genus F = 0) (O : Place F) :
    ∃ x : F, poles x = Finsupp.single O 1
  cubic {F : Type} [Field F] [Algebra K F] [IsCurve F] (h : genus F = 1) (O : Place F) :
    Nonempty (CubicData O)

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
section

/-!
# Interfaces for function-field API

To separate theorems and dependencies, some central propositions
about places, divisors, Riemann spaces and ramification are specified
here. Downstream code can take `[FunctionFieldTheory]` (or one of the smaller
interfaces) as an argument. Such arguments are discharged using the
theorem in `FunctionField.DivisorTheory`.

In particular `rr_lower`, `rr_high` certify genus and weak RR.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Filter
open scoped IntermediateField

class PlaceTheory : Prop where
  residue {F : Type} [Field F] [Algebra K F] [IsCurve F] (P : Place F)
    {x : F} (hx : P.Reg x) : ∃ a : K, P.Van (x - algebraMap K F a)
  place_of_not_top {F : Type} [Field F] [Algebra K F] [IsCurve F]
    (V : ValuationSubring F) (hne : V ≠ ⊤) (h : ∀ a : K, algebraMap K F a ∈ V) :
    ∃ P : Place F, ∀ x, P.Reg x ↔ x ∈ V

class FinitenessOfSupport : Prop extends PlaceTheory where
  finite {F : Type} [Field F] [Algebra K F] [IsCurve F] (x : F) :
    Set.Finite {P : Place F | P.ord x ≠ 0}

class DivisorTheory : Prop extends FinitenessOfSupport where
  fdeg_eq {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x : F} (hx : Nonconstant x) : fdeg x = Module.finrank K⟮x⟯ F
  separate {F : Type} [Field F] [Algebra K F] [IsCurve F] (P Q : Place F)
    (hne : P ≠ Q) {t : F} (ht : Nonconstant t) (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x

class RiemannRochBounds : Prop extends DivisorTheory where
  rr_lower {F : Type} [Field F] [Algebra K F] [IsCurve F] (D : Divisor F) :
    deg D + 1 - (genus F : ℤ) ≤ (ell D : ℤ)
  rr_high (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ n : ℤ, ∀ D : Divisor F, n ≤ deg D →
      (ell D : ℤ) = deg D + 1 - (genus F : ℤ)

variable {F : Type} [Field F] [Algebra K F]

/-- Points over `a` for the map given by `x`. -/
def fiber (x : F) (a : Option K) : Set (Place F) := {P | P.value x = a}

class FunctionFieldTheory : Prop extends RiemannRochBounds where
  generic_fiber {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x : F} (hx : Nonconstant x) :
    ∀ᶠ a : K in cofinite, (fiber x (some a)).ncard = fdeg x
  hurwitz {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x : F} (hx : Nonconstant x) :
    ∃ s : Finset (Option K),
      2 * (fdeg x : ℤ) + 2 * (genus F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg x : ℤ) - ((fiber x a).ncard : ℤ))

export PlaceTheory (place_of_not_top)
export RiemannRochBounds (rr_lower rr_high)
export FunctionFieldTheory (generic_fiber hurwitz)

variable [IsCurve F]

theorem Nonconstant.fdeg_eq [DivisorTheory] {x : F} (hx : Nonconstant x) :
    fdeg x = Module.finrank K⟮x⟯ F := DivisorTheory.fdeg_eq hx

theorem Place.separate [DivisorTheory] (P Q : Place F) (hne : P ≠ Q)
    {t : F} (ht : Nonconstant t) (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x :=
  DivisorTheory.separate P Q hne ht hp hq

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end
