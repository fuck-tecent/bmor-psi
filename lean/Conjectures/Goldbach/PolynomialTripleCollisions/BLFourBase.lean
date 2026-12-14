import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
License copy in the accompanying distribution and at https://www.apache.org/licenses/LICENSE-2.0.txt
This edition groups the component proofs into ordinary modules for version 4.36.
The constant field is generalized to any algebraically closed field of characteristic zero.
Declarations use explicit constants, local instances and ordinary structure constructors.
Original paths and further changes are recorded at the start of each component.
-/

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/Places.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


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

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

variable (K)

def Nonconstant (x : F) : Prop :=
  ¬∃ a : K, algebraMap K F a = x

variable (F)

class IsCurve : Prop where
  exists_nonconstant_finite : ∃ x : F, Nonconstant K x ∧ Module.Finite K⟮x⟯ F

/-- A place; valuation on nonzero elements, extended by zero at zero. -/
structure Place where
  ord : F → ℤ
  ord_zero : ord 0 = 0
  ord_mul {x y} : x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  min_ord_le {x y} : x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_algebraMap (a : K) : ord (algebraMap K F a) = 0
  exists_ord_one : ∃ z, ord z = 1

abbrev Divisor := Place K F →₀ ℤ

variable {K F}

namespace Place

variable (P : Place K F)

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
def deg : Divisor K F →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id _

variable (K)

/-- Principal divisor (at zero the zero divisor). -/
def divs (x : F) : Divisor K F :=
  Classical.epsilon fun D => ∀ P, D P = P.ord x

def poles (x : F) : Divisor K F := (-divs K x) ⊔ 0

/-- Map degree (pole degree). -/
def fdeg (x : F) : ℕ := (deg (poles K x)).toNat

variable {K}

/-- Riemann space. -/
def space (D : Divisor K F) : Submodule K F where
  toAddSubmonoid := ⟨⟨{x | x = 0 ∨ ∀ P, -D P ≤ P.ord x}, by
    intro x y hx hy
    rcases hx with rfl | hx
    · rwa [zero_add]
    rcases hy with rfl | hy
    · rw [add_zero]; exact .inr hx
    by_cases h : x + y = 0
    · exact .inl h
    exact .inr fun P => (le_min (hx _) (hy _)).trans (P.min_ord_le h)⟩, .inl rfl⟩
  smul_mem' := by
    intro a x hx
    rw [Algebra.smul_def]
    by_cases h : algebraMap K F a * x = 0
    · exact .inl h
    obtain ⟨ha, hx'⟩ := mul_ne_zero_iff.mp h
    refine Or.inr fun P => ?_
    rw [P.ord_mul ha hx', P.ord_algebraMap, zero_add]
    exact (Or.resolve_left hx hx') P

def ell (D : Divisor K F) : ℕ :=
  Module.finrank K (space D)

variable (K)

/-- Genus via maximum deficiency. -/
def genus (F : Type) [Field F] [Algebra K F] : ℕ :=
  ⨆ D : Divisor K F, (deg D + 1 - (ell D : ℤ)).toNat

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/DivisorBounds.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Interfaces for function-field API

To separate theorems and dependencies, some central propositions
about places, divisors, Riemann spaces and ramification are specified
here. Downstream code can take `[FunctionFieldTheory K]` (or one of the smaller
interfaces) as an argument. Such arguments are discharged using the
theorem in `FunctionField.DivisorTheory`.

In particular `rr_lower`, `rr_high` certify genus and weak RR.
-/

section
noncomputable section
namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

open Filter
open scoped IntermediateField

variable (K)

class PlaceTheory : Prop where
  residue {F : Type} [Field F] [Algebra K F] [IsCurve K F] (P : Place K F)
    {x : F} (hx : P.Reg x) : ∃ a : K, P.Van (x - algebraMap K F a)
  place_of_not_top {F : Type} [Field F] [Algebra K F] [IsCurve K F]
    (V : ValuationSubring F) (hne : V ≠ ⊤) (h : ∀ a : K, algebraMap K F a ∈ V) :
    ∃ P : Place K F, ∀ x, P.Reg x ↔ x ∈ V

class FinitenessOfSupport : Prop extends PlaceTheory K where
  finite {F : Type} [Field F] [Algebra K F] [IsCurve K F] (x : F) :
    Set.Finite {P : Place K F | P.ord x ≠ 0}

class DivisorTheory : Prop extends FinitenessOfSupport K where
  fdeg_eq {F : Type} [Field F] [Algebra K F] [IsCurve K F]
    {x : F} (hx : Nonconstant K x) : fdeg K x = Module.finrank K⟮x⟯ F
  separate {F : Type} [Field F] [Algebra K F] [IsCurve K F] (P Q : Place K F)
    (hne : P ≠ Q) {t : F} (ht : Nonconstant K t) (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x

class RiemannRochBounds : Prop extends DivisorTheory K where
  rr_lower {F : Type} [Field F] [Algebra K F] [IsCurve K F] (D : Divisor K F) :
    deg D + 1 - (genus K F : ℤ) ≤ (ell D : ℤ)
  rr_high (F : Type) [Field F] [Algebra K F] [IsCurve K F] :
    ∃ n : ℤ, ∀ D : Divisor K F, n ≤ deg D →
      (ell D : ℤ) = deg D + 1 - (genus K F : ℤ)

variable {F : Type} [Field F] [Algebra K F]

variable {K}

/-- Points over `a` for the map given by `x`. -/
def fiber (x : F) (a : Option K) : Set (Place K F) := {P | P.value x = a}

variable (K)

class FunctionFieldTheory : Prop extends RiemannRochBounds K where
  generic_fiber {F : Type} [Field F] [Algebra K F] [IsCurve K F]
    {x : F} (hx : Nonconstant K x) :
    ∀ᶠ a : K in cofinite, (fiber x (some a)).ncard = fdeg K x
  hurwitz {F : Type} [Field F] [Algebra K F] [IsCurve K F]
    {x : F} (hx : Nonconstant K x) :
    ∃ s : Finset (Option K),
      2 * (fdeg K x : ℤ) + 2 * (genus K F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg K x : ℤ) - ((fiber x a).ncard : ℤ))

variable {K}

export PlaceTheory (place_of_not_top)
export RiemannRochBounds (rr_lower rr_high)
export FunctionFieldTheory (generic_fiber hurwitz)

variable [IsCurve K F]

theorem Nonconstant.fdeg_eq [DivisorTheory K] {x : F} (hx : Nonconstant K x) :
    fdeg K x = Module.finrank K⟮x⟯ F := DivisorTheory.fdeg_eq hx

theorem Place.separate [DivisorTheory K] (P Q : Place K F) (hne : P ≠ Q)
    {t : F} (ht : Nonconstant K t) (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x :=
  DivisorTheory.separate P Q hne ht hp hq

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/Orders.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# API: orders and residues
-/

section
noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

namespace Place

variable {F : Type} [Field F] [Algebra K F] (P : Place K F) {x y : F}

@[simp] theorem ordZeroSimp : P.ord 0 = 0 := P.ord_zero
@[simp] theorem ordScalarSimp (a : K) : P.ord (algebraMap K F a) = 0 :=
  P.ord_algebraMap a

theorem ext {P Q : Place K F} (h : ∀ z, P.ord z = Q.ord z) :
    P = Q := by
  cases P; cases Q
  congr
  exact funext h

@[simp] theorem ord_one : P.ord 1 = 0 := by simpa using P.ord_algebraMap 1


theorem ord_C_mul {a : K} (ha : a ≠ 0) (x : F) :
    P.ord (algebraMap K F a * x) = P.ord x := by
  by_cases h : x = 0
  · simp [h]
  rw [P.ord_mul ((map_ne_zero _).mpr ha) h, P.ord_algebraMap, zero_add]

theorem ord_smul {a : K} (ha : a ≠ 0) (x : F) : P.ord (a • x) = P.ord x := by
  simpa only [Algebra.smul_def] using P.ord_C_mul ha x

@[simp] theorem ord_neg (x : F) : P.ord (-x) = P.ord x := by
  simpa using P.ord_C_mul (a := -1) (by simp) x

@[simp] theorem ord_inv (x : F) : P.ord x⁻¹ = -P.ord x := by
  by_cases h : x = 0
  · simp [h]
  have := P.ord_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, ord_one] at this
  omega

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord (x / y) = P.ord x - P.ord y := by
  rw [div_eq_mul_inv, P.ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]

theorem ord_pow (x : F) (n : ℕ) : P.ord (x ^ n) = n * P.ord x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, P.ord_mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]

theorem ord_zpow (x : F) (n : ℤ) : P.ord (x ^ n) = n * P.ord x := by
  cases n with
  | ofNat n => simpa using P.ord_pow x n
  | negSucc n => rw [zpow_negSucc, ord_inv, ord_pow, ← neg_mul]; rfl

theorem ne_zero_of_ord_ne (h : P.ord x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h P.ord_zero

theorem exists_ord_eq (n : ℤ) : ∃ x : F, x ≠ 0 ∧ P.ord x = n := by
  obtain ⟨t, ht⟩ := P.exists_ord_one
  have ht' : t ≠ 0 := P.ne_zero_of_ord_ne (by omega)
  exact ⟨t ^ n, zpow_ne_zero _ ht', by rw [ord_zpow, ht, mul_one]⟩

theorem min_ord_sub_le (h : x - y ≠ 0) :
    min (P.ord x) (P.ord y) ≤ P.ord (x - y) := by
  rw [sub_eq_add_neg] at h ⊢
  simpa only [ord_neg] using P.min_ord_le h

theorem add_ne_zero_of_ord_ne (h : P.ord x ≠ P.ord y) : x + y ≠ 0 := by
  intro h0
  exact h (by rw [eq_neg_of_add_eq_zero_left h0, ord_neg])

theorem ord_add_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x + y) = P.ord x := by
  have := P.min_ord_le (P.add_ne_zero_of_ord_ne hlt.ne)
  have hx' : x + y - y ≠ 0 := by simpa using hx
  have h := P.min_ord_sub_le hx'
  rw [add_sub_cancel_right] at h
  omega

theorem ord_sub_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x - y) = P.ord x := by
  rw [sub_eq_add_neg]
  exact P.ord_add_of_lt hx (by rwa [ord_neg])

theorem ord_add_eq_min (hx : x ≠ 0) (hy : y ≠ 0) (h : P.ord x ≠ P.ord y) :
    P.ord (x + y) = min (P.ord x) (P.ord y) := by
  rcases h.lt_or_gt with h | h
  · rw [P.ord_add_of_lt hx h, min_eq_left h.le]
  · rw [add_comm, P.ord_add_of_lt hy h, min_eq_right h.le]

/-! ## Valuation ring -/

@[simp] theorem reg_zero : P.Reg 0 := P.ord_zero.ge

@[simp] theorem reg_algebraMap (a : K) : P.Reg (algebraMap K F a) :=
  (P.ord_algebraMap a).ge

@[simp] theorem reg_one : P.Reg 1 := P.ord_one.ge


theorem reg_add (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x + y) := by
  by_cases h : x + y = 0
  · simp [h]
  exact le_trans (le_min hx hy) (P.min_ord_le h)

theorem reg_mul (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x * y) := by
  by_cases h : x * y = 0
  · simp [h]
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  rw [Reg, P.ord_mul h1 h2]
  exact add_nonneg hx hy

@[simp] theorem reg_neg : P.Reg (-x) ↔ P.Reg x := by simp [Reg]

theorem reg_sub (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x - y) := by
  rw [sub_eq_add_neg]
  exact P.reg_add hx (P.reg_neg.mpr hy)

theorem reg_inv_iff : P.Reg x⁻¹ ↔ P.ord x ≤ 0 := by simp [Reg]

theorem reg_div_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    P.Reg (x / y) ↔ P.ord y ≤ P.ord x := by
  rw [Reg, P.ord_div hx hy, sub_nonneg]

/-- Ring of functions regular here. -/
def O : Subalgebra K F where
  toSubsemiring := Subsemiring.mk' {x | P.Reg x}
    ⟨⟨{x | P.Reg x}, P.reg_mul⟩, P.reg_one⟩ rfl
    ⟨⟨{x | P.Reg x}, P.reg_add⟩, P.reg_zero⟩ rfl
  algebraMap_mem' := P.reg_algebraMap

def valSub : ValuationSubring F where
  toSubring := P.O.toSubring
  mem_or_inv_mem' x := (le_total 0 (P.ord x)).imp id P.reg_inv_iff.mpr

theorem mem_O : x ∈ P.O ↔ P.Reg x := .rfl

theorem mem_valSub : x ∈ P.valSub ↔ P.Reg x := .rfl

theorem valSub_ne_top : P.valSub ≠ ⊤ := by
  obtain ⟨z, -, hz⟩ := P.exists_ord_eq (-1)
  intro h
  have : z ∈ P.valSub := by rw [h]; trivial
  rw [mem_valSub, Reg, hz] at this
  omega

theorem reg_pow (hx : P.Reg x) (n : ℕ) : P.Reg (x ^ n) :=
  P.O.pow_mem hx n

theorem reg_aeval (hx : P.Reg x) (p : Polynomial K) : P.Reg (Polynomial.aeval x p) :=
  (Algebra.adjoin_le <| Set.singleton_subset_iff.mpr (P.mem_O.mpr hx))
    (Polynomial.aeval_mem_adjoin_singleton K x)

variable {ι : Type*}

theorem reg_sum {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, P.Reg (f i)) :
    P.Reg (∑ i ∈ s, f i) := P.O.sum_mem hf


theorem reg_of_isIntegral {S : Subalgebra K F} (h : S ≤ P.O) (hx : IsIntegral S x) :
    P.Reg x := by
  have hint : IsIntegral P.O x :=
    RingHom.IsIntegralElem.of_comp (f := (Subalgebra.inclusion h).toRingHom)
      (g := algebraMap P.O F) hx
  change IsIntegral P.valSub x at hint
  obtain ⟨u, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact u.property


/-! ## Vanishing and residue -/

@[simp] theorem van_zero : P.Van 0 := .inl rfl

theorem van_iff (hx : x ≠ 0) : P.Van x ↔ 0 < P.ord x :=
  or_iff_right hx

theorem reg_of_van (hx : P.Van x) : P.Reg x := by
  rcases hx with rfl | hx
  · exact P.reg_zero
  exact hx.le

theorem van_add (hx : P.Van x) (hy : P.Van y) : P.Van (x + y) := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  by_cases h : x + y = 0
  · exact .inl h
  exact .inr (lt_of_lt_of_le (lt_min ((P.van_iff hx0).mp hx) ((P.van_iff hy0).mp hy))
    (P.min_ord_le h))

theorem van_mul (hx : P.Reg x) (hy : P.Van y) : P.Van (x * y) := by
  by_cases h : x * y = 0
  · exact .inl h
  obtain ⟨hx', hy'⟩ := mul_ne_zero_iff.mp h
  refine .inr ?_
  rw [P.ord_mul hx' hy']
  exact add_pos_of_nonneg_of_pos hx ((P.van_iff hy').mp hy)

@[simp] theorem van_neg : P.Van (-x) ↔ P.Van x := by simp [Van]

theorem van_sub (hx : P.Van x) (hy : P.Van y) : P.Van (x - y) := by
  rw [sub_eq_add_neg]
  exact P.van_add hx (P.van_neg.mpr hy)


variable {a : K}

@[simp] theorem van_algebraMap : P.Van (algebraMap K F a) ↔ a = 0 := by simp [Van]

theorem reg_of_van_sub (h : P.Van (x - algebraMap K F a)) : P.Reg x := by
  simpa using P.reg_add (P.reg_of_van h) (P.reg_algebraMap a)

theorem res_eq_of_van_sub (h : P.Van (x - algebraMap K F a)) : P.res x = a := by
  have h' : P.Van (x - algebraMap K F (P.res x)) := by
    rw [res, ite_eq_left (P.reg_of_van_sub h)]
    exact Classical.epsilon_spec (p := fun b => P.Van (x - algebraMap K F b)) ⟨a, h⟩
  rw [← sub_eq_zero, ← P.van_algebraMap, map_sub]
  simpa using P.van_sub h h'

@[simp] theorem res_algebraMap (a : K) : P.res (algebraMap K F a) = a :=
  P.res_eq_of_van_sub (by simp)

@[simp] theorem res_zero : P.res 0 = 0 := by simpa using P.res_algebraMap 0

@[simp] theorem res_one : P.res 1 = 1 := by simpa using P.res_algebraMap 1

theorem value_eq_some (hx : P.Reg x) : P.value x = some (P.res x) :=
  ite_eq_left hx

@[simp] theorem value_eq_none_iff : P.value x = none ↔ P.ord x < 0 := by
  simp [value]

theorem value_eq_some_iff : P.value x = some a ↔ P.Reg x ∧ P.res x = a := by
  by_cases h : 0 ≤ P.ord x <;> simp [value, Reg, h]


@[simp] theorem value_algebraMap (a : K) : P.value (algebraMap K F a) = some a := by
  simp [value_eq_some_iff]

theorem res_eq_zero_of_not_reg (hx : ¬ P.Reg x) : P.res x = 0 := ite_eq_right hx

theorem reg_of_res_ne (hx : P.res x ≠ 0) : P.Reg x :=
  of_not_not fun h => hx (P.res_eq_zero_of_not_reg h)

variable [PlaceTheory K] [IsCurve K F]

theorem van_sub_res (hx : P.Reg x) : P.Van (x - algebraMap K F (P.res x)) := by
  rw [res, ite_eq_left hx]
  exact Classical.epsilon_spec (PlaceTheory.residue P hx)

theorem res_eq_iff (hx : P.Reg x) :
    P.res x = a ↔ P.Van (x - algebraMap K F a) :=
  ⟨by rintro rfl; exact P.van_sub_res hx, P.res_eq_of_van_sub⟩

theorem value_eq_iff_van :
    P.value x = some a ↔ P.Van (x - algebraMap K F a) := by
  rw [value_eq_some_iff]
  exact ⟨fun ⟨hx,h⟩ => (P.res_eq_iff hx).mp h,
    fun h => ⟨P.reg_of_van_sub h, P.res_eq_of_van_sub h⟩⟩

theorem res_eq_zero_iff (hx : P.Reg x) : P.res x = 0 ↔ P.Van x := by
  rw [P.res_eq_iff hx, map_zero, sub_zero]

theorem res_add (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x + y) = P.res x + P.res y := by
  apply P.res_eq_of_van_sub
  rw [map_add, add_sub_add_comm]
  exact P.van_add (P.van_sub_res hx) (P.van_sub_res hy)


theorem res_mul (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x * y) = P.res x * P.res y := by
  apply P.res_eq_of_van_sub
  let a := algebraMap K F (P.res x)
  let b := algebraMap K F (P.res y)
  rw [map_mul]
  change P.Van (x * y - a * b)
  rw [show x * y - a * b = x * (y - b) + b * (x - a) by ring]
  exact P.van_add (P.van_mul hx (P.van_sub_res hy))
    (P.van_mul (P.reg_algebraMap _) (P.van_sub_res hx))

/-- The residue hom. -/
def resHom : P.O →ₐ[K] K where
  toFun z := P.res z
  map_zero' := P.res_zero
  map_one' := P.res_one
  map_add' z w := P.res_add z.property w.property
  map_mul' z w := P.res_mul z.property w.property
  commutes' := P.res_algebraMap

@[simp] theorem resHom_apply (z : P.O) : P.resHom z = P.res z := rfl

theorem res_ne_zero_iff : P.res x ≠ 0 ↔ x ≠ 0 ∧ P.ord x = 0 := by
  constructor
  · intro h
    have hx := P.reg_of_res_ne h
    rw [Ne, P.res_eq_zero_iff hx, Van, not_or] at h
    exact ⟨h.1, le_antisymm (not_lt.mp h.2) hx⟩
  · rintro ⟨hx, he⟩
    rw [Ne, P.res_eq_zero_iff he.ge, P.van_iff hx, he]
    exact lt_irrefl _

@[simp] theorem res_neg (x : F) : P.res (-x) = -P.res x := by
  by_cases hx : P.Reg x
  · exact map_neg P.resHom ⟨x, hx⟩
  rw [P.res_eq_zero_of_not_reg (mt P.reg_neg.mp hx),
    P.res_eq_zero_of_not_reg hx, neg_zero]

theorem res_sub (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x - y) = P.res x - P.res y :=
  map_sub P.resHom ⟨x, hx⟩ ⟨y, hy⟩

@[simp] theorem res_inv (x : F) : P.res x⁻¹ = (P.res x)⁻¹ := by
  by_cases hx : P.res x = 0
  · rw [hx, inv_zero]
    by_contra h
    exact ((P.res_ne_zero_iff).mpr (by simpa using P.res_ne_zero_iff.mp h)) hx
  obtain ⟨hx', he⟩ := P.res_ne_zero_iff.mp hx
  apply eq_inv_of_mul_eq_one_left
  rw [← P.res_mul (P.reg_inv_iff.mpr he.le) he.ge, inv_mul_cancel₀ hx', res_one]

theorem res_div (hx : P.Reg x) (hy : P.ord y ≤ 0) :
    P.res (x / y) = P.res x / P.res y := by
  rw [div_eq_mul_inv, P.res_mul hx (P.reg_inv_iff.mpr hy), res_inv, div_eq_mul_inv]

theorem res_pow (x : F) (n : ℕ) : P.res (x ^ n) = P.res x ^ n := by
  by_cases hx : P.Reg x
  · exact map_pow P.resHom ⟨x, hx⟩ n
  rcases n with _ | n
  · simp
  rw [P.res_eq_zero_of_not_reg hx, zero_pow (Nat.succ_ne_zero _)]
  apply P.res_eq_zero_of_not_reg
  rw [Reg, ord_pow, not_le]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.succ_pos _)) (not_le.mp hx)


theorem res_aeval (hx : P.Reg x) (p : Polynomial K) :
    P.res (Polynomial.aeval x p) = p.eval (P.res x) := by
  let z : P.O := ⟨x, hx⟩
  change P.res (Polynomial.aeval (P.O.val z) p) = _
  rw [Polynomial.aeval_algHom_apply]
  exact (Polynomial.aeval_algHom_apply P.resHom z p).symm

omit [PlaceTheory K] [IsCurve K F] in
theorem reg_mv {f : ι → F} (hf : ∀ i, P.Reg (f i)) (p : MvPolynomial ι K) :
    P.Reg (MvPolynomial.aeval f p) := by
  let g : ι → P.O := fun i => ⟨f i, hf i⟩
  change P.Reg (MvPolynomial.aeval (fun i => P.O.val (g i)) p)
  rw [← MvPolynomial.comp_aeval_apply]
  exact (MvPolynomial.aeval g p).property

theorem res_mv {f : ι → F} (hf : ∀ i, P.Reg (f i)) (p : MvPolynomial ι K) :
    P.res (MvPolynomial.aeval f p) = MvPolynomial.eval (P.res ∘ f) p := by
  let g : ι → P.O := fun i => ⟨f i, hf i⟩
  change P.res (MvPolynomial.aeval (fun i => P.O.val (g i)) p) = _
  rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
  exact MvPolynomial.comp_aeval_apply g P.resHom p

theorem res_sum {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, P.Reg (f i)) :
    P.res (∑ i ∈ s, f i) = ∑ i ∈ s, P.res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hi := hf i (Finset.mem_insert_self ..)
    have hs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert h, Finset.sum_insert h, P.res_add hi (P.reg_sum hs), ih hs]


end Place

namespace Place

variable {F : Type} [Field F] [Algebra K F]

theorem ext_of_reg_imp {P Q : Place K F} (h : ∀ z, P.Reg z → Q.Reg z) : P = Q := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq 1
  have scale (z : F) : Q.ord z = P.ord z * Q.ord t := by
    by_cases hz : z = 0
    · simp [hz]
    let y := z / (t ^ P.ord z)
    have htz := zpow_ne_zero (P.ord z) ht0
    have py : P.ord y = 0 := by
      rw [show y = _ / _ from rfl, P.ord_div hz htz, ord_zpow, ht, mul_one, sub_self]
    have qy := le_antisymm (Q.reg_inv_iff.mp (h _ (P.reg_inv_iff.mpr py.le))) (h _ py.ge)
    unfold y at qy
    rw [Q.ord_div hz htz, ord_zpow, sub_eq_zero] at qy
    exact qy
  obtain ⟨u, hu⟩ := Q.exists_ord_one
  have htq : Q.ord t = 1 := by
    have hd : Q.ord t ∣ 1 := ⟨P.ord u, by rw [mul_comm, ← scale, hu]⟩
    have hq : 0 ≤ Q.ord t := h _ (by rw [Reg, ht]; decide)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with hh | hh <;> omega
  exact ext fun z => by rw [scale z, htq, mul_one]

end Place

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/Divisor.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Basic divisor API
-/

section
noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

open Filter

variable {F : Type} [Field F] [Algebra K F]
variable {D E : Divisor K F} {P : Place K F} {x y : F}

theorem deg_apply (D : Divisor K F) : deg D = ∑ P ∈ D.support, D P := rfl

theorem deg_eq_sum (D : Divisor K F) {s : Finset (Place K F)} (h : D.support ⊆ s) :
    deg D = ∑ P ∈ s, D P :=
  Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.mp hP

@[simp] theorem deg_single (P : Place K F) (n : ℤ) :
    deg (Finsupp.single P n) = n := Finsupp.degree_single P n

theorem single_le_divisor (h : 0 ≤ D) {n : ℤ} :
    Finsupp.single P n ≤ D ↔ n ≤ D P := by
  refine ⟨fun le => by simpa using le P, ?_⟩
  intro le Q
  by_cases e : Q = P
  · simpa [e]
  · rw [Finsupp.single_eq_of_ne e]
    exact h Q

theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D := Finset.sum_nonneg fun P _ => h P

theorem deg_mono (h : D ≤ E) : deg D ≤ deg E := by
  rw [← sub_nonneg, ← map_sub]
  exact deg_nonneg (sub_nonneg.mpr h)

theorem coeff_le_deg (h : 0 ≤ D) (P : Place K F) : D P ≤ deg D := by
  rw [← deg_single P (D P)]
  exact deg_mono ((single_le_divisor h).mpr le_rfl)

theorem deg_eq_zero_iff (h : 0 ≤ D) : deg D = 0 ↔ D = 0 := by
  refine ⟨fun e => le_antisymm (fun P => (coeff_le_deg h P).trans e.le) h, ?_⟩
  rintro rfl
  exact map_zero _

theorem eq_of_le_of_deg_eq (h : D ≤ E) (e : deg D = deg E) : D = E := by
  rw [← sub_eq_zero, ← map_sub] at e
  have := (deg_eq_zero_iff (sub_nonneg.mpr h)).mp (by rwa [← neg_sub, map_neg, neg_eq_zero])
  exact (sub_eq_zero.mp this).symm

theorem deg_strictMono : StrictMono (deg (K := K) (F := F)) :=
  fun _ _ h => lt_of_le_of_ne (deg_mono h.le) fun e => h.ne (eq_of_le_of_deg_eq h.le e)

theorem support_card_le_deg (h : 0 ≤ D) : (D.support.card : ℤ) ≤ deg D := by
  calc
    _ = ∑ _P ∈ D.support, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun P hp =>
      Int.add_one_le_iff.mpr (lt_of_le_of_ne' (h P) (Finsupp.mem_support_iff.mp hp))

theorem exists_coeff_pos (h : 0 < deg D) : ∃ P, 0 < D P := by
  by_contra! hn
  have hle : D ≤ 0 := hn
  exact (not_lt.mpr (by simpa using deg_mono hle)) h

theorem divisor_nonneg_induction {M : Divisor K F → Prop} (zero : M 0)
    (add : ∀ D, 0 ≤ D → M D → ∀ P, M (D + Finsupp.single P 1)) :
    ∀ D, 0 ≤ D → M D := by
  intro D
  induction D using (measure (fun D : Divisor K F => (deg D).toNat)).wf.induction with
  | h D ih =>
    intro hD
    rcases (deg_nonneg hD).eq_or_lt with he | hp
    · rwa [(deg_eq_zero_iff hD).mp he.symm]
    obtain ⟨P, hP⟩ := exists_coeff_pos hp
    let E := D - Finsupp.single P 1
    have hE : 0 ≤ E := sub_nonneg.mpr ((single_le_divisor hD).mpr (by omega))
    have lt : (deg E).toNat < (deg D).toNat := by
      rw [show deg E = _ from map_sub .., deg_single]
      omega
    simpa only [E, sub_add_cancel] using add E hE (ih E lt hE) P

theorem poles_nonneg (x : F) : 0 ≤ poles K x := le_sup_right

theorem deg_poles (x : F) : deg (poles K x) = fdeg K x :=
  (Int.toNat_of_nonneg (deg_nonneg (poles_nonneg _))).symm

variable [FinitenessOfSupport K] [IsCurve K F]

theorem eventually_ord_eq_zero (x : F) : ∀ᶠ P : Place K F in cofinite, P.ord x = 0 :=
  FinitenessOfSupport.finite x

theorem eventually_reg (x : F) : ∀ᶠ P : Place K F in cofinite, P.Reg x :=
  (eventually_ord_eq_zero x).mono fun _ h => h.ge

theorem eventually_res_ne_zero (hx : x ≠ 0) :
    ∀ᶠ P : Place K F in cofinite, P.res x ≠ 0 :=
  (eventually_ord_eq_zero x).mono fun P h => P.res_ne_zero_iff.mpr ⟨hx,h⟩

@[simp] theorem divs_apply (x : F) (P : Place K F) : divs K x P = P.ord x :=
  Classical.epsilon_spec (p := fun D : Divisor K F => ∀ P, D P = P.ord x)
    ⟨Finsupp.ofSupportFinite _ (FinitenessOfSupport.finite x), fun _ => rfl⟩ P

@[simp] theorem divs_algebraMap (a : K) :
    divs K (algebraMap K F a) = 0 := Finsupp.ext fun _ => by simp

@[simp] theorem divs_zero : divs K (0 : F) = 0 := by simpa using divs_algebraMap (K := K) (F := F) 0

@[simp] theorem divs_one : divs K (1 : F) = 0 := by simpa using divs_algebraMap (K := K) (F := F) 1

theorem divs_mul (hx : x ≠ 0) (hy : y ≠ 0) : divs K (x * y) = divs K x + divs K y :=
  Finsupp.ext fun _ => by simp [Place.ord_mul _ hx hy]

@[simp] theorem divs_neg (x : F) : divs K (-x) = divs K x :=
  Finsupp.ext fun _ => by simp

@[simp] theorem divs_inv (x : F) : divs K x⁻¹ = -divs K x :=
  Finsupp.ext fun _ => by simp

theorem divs_div (hx : x ≠ 0) (hy : y ≠ 0) : divs K (x / y) = divs K x - divs K y := by
  rw [div_eq_mul_inv, divs_mul hx (inv_ne_zero hy), divs_inv, sub_eq_add_neg]

theorem divs_pow (x : F) (n : ℕ) : divs K (x ^ n) = n • divs K x :=
  Finsupp.ext fun _ => by simp [Place.ord_pow]

theorem divs_zpow (x : F) (n : ℤ) : divs K (x ^ n) = n • divs K x :=
  Finsupp.ext fun _ => by simp [Place.ord_zpow]

theorem poles_apply (x : F) (P : Place K F) : poles K x P = max (-P.ord x) 0 := by
  simp [poles]

theorem poles_apply_of_neg (h : P.ord x < 0) : poles K x P = -P.ord x := by
  rw [poles_apply, max_eq_left (neg_nonneg.mpr h.le)]

@[simp] theorem poles_apply_eq_zero : poles K x P = 0 ↔ P.Reg x := by
  rw [poles_apply, max_eq_right_iff, neg_nonpos]

@[simp] theorem poles_apply_pos : 0 < poles K x P ↔ P.ord x < 0 := by
  simp [poles_apply]

@[simp] theorem poles_algebraMap (a : K) : poles K (algebraMap K F a) = 0 := by simp [poles]

@[simp] theorem poles_zero : poles K (0 : F) = 0 := by simp [poles]

@[simp] theorem poles_one : poles K (1 : F) = 0 := by simp [poles]

@[simp] theorem poles_neg (x : F) : poles K (-x) = poles K x := by simp [poles]

theorem poles_inv (x : F) : poles K x⁻¹ = poles K x + divs K x := by
  simp [poles, sup_add, sup_comm]

omit [FinitenessOfSupport K] [IsCurve K F] in
theorem poles_le_iff (hD : 0 ≤ D) : poles K x ≤ D ↔ - divs K x ≤ D := by
  simp [poles, hD]

theorem poles_add_le (x y : F) : poles K (x + y) ≤ poles K x ⊔ poles K y := by
  have h : 0 ≤ poles K x ⊔ poles K y := (poles_nonneg x).trans le_sup_left
  by_cases hxy : x + y = 0
  · simpa [hxy]
  rw [poles_le_iff h]
  intro P
  rw [Finsupp.neg_apply, divs_apply, Finsupp.sup_apply, poles_apply, poles_apply]
  have := P.min_ord_le hxy
  omega

theorem poles_mul_le (x y : F) : poles K (x * y) ≤ poles K x + poles K y := by
  have h := add_nonneg (poles_nonneg (K := K) x) (poles_nonneg y)
  by_cases hxy : x * y = 0
  · simpa [hxy]
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [poles_le_iff h, divs_mul hx hy, neg_add]
  exact add_le_add le_sup_left le_sup_left

@[simp] theorem poles_add_C (x : F) (a : K) :
    poles K (x + algebraMap K F a) = poles K x := by
  have le (y : F) (b : K) : poles K (y + algebraMap K F b) ≤ poles K y :=
    (poles_add_le y (algebraMap K F b)).trans (sup_le le_rfl (by rw [poles_algebraMap]; exact poles_nonneg _))
  refine le_antisymm (le x a) ?_
  simpa using le (x + algebraMap K F a) (-a)

@[simp] theorem poles_sub_C (x : F) (a : K) :
    poles K (x - algebraMap K F a) = poles K x := by
  rw [sub_eq_add_neg, ← map_neg, poles_add_C]

theorem poles_C_mul {a : K} (ha : a ≠ 0) (x : F) :
    poles K (algebraMap K F a * x) = poles K x :=
  Finsupp.ext fun P => by simp [poles_apply, P.ord_C_mul ha]

theorem poles_pow (x : F) (n : ℕ) : poles K (x ^ n) = n • poles K x :=
  Finsupp.ext fun P => by
    rw [poles_apply, P.ord_pow, Finsupp.smul_apply, poles_apply, nsmul_eq_mul,
      mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero, mul_neg]

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/Degree.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Degree of a function
-/

section
noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

open IntermediateField Module

variable {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L]
  {x y : F}

@[simp] theorem not_nonconstant_iff :
    ¬Nonconstant K x ↔ ∃ a, algebraMap K F a = x := not_not

theorem nonconstant_iff_transcendental : Nonconstant K x ↔ Transcendental K x := by
  rw [Transcendental, ← mem_algebraicClosure_iff,
    (algebraicClosure K F).eq_bot_of_isAlgClosed_of_isAlgebraic]
  rfl

theorem Nonconstant.transcendental (hx : Nonconstant K x) : Transcendental K x :=
  nonconstant_iff_transcendental.mp hx

theorem Nonconstant.ne (hx : Nonconstant K x) (a : K) : x ≠ algebraMap K F a :=
  fun h => hx ⟨a, h.symm⟩

theorem Nonconstant.ne_zero (hx : Nonconstant K x) : x ≠ 0 := by simpa using hx.ne 0

theorem Nonconstant.sub_algebraMap (hx : Nonconstant K x) (a : K) :
    Nonconstant K (x - algebraMap K F a) := by
  rintro ⟨b, hb⟩
  exact hx ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩

theorem Nonconstant.inv (hx : Nonconstant K x) : Nonconstant K x⁻¹ := by
  rintro ⟨a, ha⟩
  exact hx ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩


theorem nonconstant_map_iff (φ : F →ₐ[K] L) :
    Nonconstant K (φ x) ↔ Nonconstant K x := by
  refine not_congr (exists_congr fun a => ?_)
  rw [← φ.commutes]
  exact φ.injective.eq_iff

theorem Nonconstant.map (hx : Nonconstant K x) (φ : F →ₐ[K] L) : Nonconstant K (φ x) :=
  (nonconstant_map_iff φ).mpr hx

theorem Place.nonconstant_of_ord_ne (P : Place K F) (h : P.ord x ≠ 0) :
    Nonconstant K x := by
  rintro ⟨a, rfl⟩
  exact h (P.ord_algebraMap a)

variable [IsCurve K F]

theorem exists_nonconstant (F : Type) [Field F] [Algebra K F] [IsCurve K F] :
    ∃ x : F, Nonconstant K x := by
  obtain ⟨x, hx, -⟩ := IsCurve.exists_nonconstant_finite (K := K) (F := F)
  exact ⟨x, hx⟩

theorem Nonconstant.finite (hx : Nonconstant K x) : Module.Finite K⟮x⟯ F := by
  obtain ⟨y, hy, fin⟩ := IsCurve.exists_nonconstant_finite (K := K) (F := F)
  let e := RatFunc.algEquivOfTranscendental y hy.transcendental
  let f := K⟮y⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr fin)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hx.transcendental


variable [DivisorTheory K]

theorem Nonconstant.fdeg_pos (hx : Nonconstant K x) : 0 < fdeg K x := by
  have := hx.finite
  rw [hx.fdeg_eq]
  exact finrank_pos

@[simp] theorem fdeg_algebraMap (a : K) : fdeg K (algebraMap K F a) = 0 := by simp [fdeg]
@[simp] theorem fdeg_zero : fdeg K (0 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_one : fdeg K (1 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_neg (x : F) : fdeg K (-x) = fdeg K x := by simp [fdeg]

theorem fdeg_pos_iff : 0 < fdeg K x ↔ Nonconstant K x :=
  ⟨fun h => by rintro ⟨a, rfl⟩; simp at h, Nonconstant.fdeg_pos⟩

@[simp] theorem fdeg_inv (x : F) : fdeg K x⁻¹ = fdeg K x := by
  by_cases hx : Nonconstant K x
  · have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    rw [hx.inv.fdeg_eq, hx.fdeg_eq, he]
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    rw [← map_inv₀, fdeg_algebraMap, fdeg_algebraMap]


/-- Product formula on the curve. -/
@[simp] theorem deg_divs (x : F) : deg (divs K x) = 0 := by
  have h := deg_poles (K := K) x⁻¹
  rw [poles_inv, map_add, deg_poles, fdeg_inv] at h
  exact add_eq_left.mp h

theorem Nonconstant.exists_pole (hx : Nonconstant K x) : ∃ P : Place K F, P.ord x < 0 := by
  have : 0 < deg (poles K x) := by rw [deg_poles]; exact_mod_cast hx.fdeg_pos
  simpa only [poles_apply_pos] using exists_coeff_pos this

theorem Nonconstant.exists_zero (hx : Nonconstant K x) : ∃ P : Place K F, 0 < P.ord x := by
  simpa using hx.inv.exists_pole

theorem constant_of_reg (h : ∀ P : Place K F, P.Reg x) :
    ∃ a, algebraMap K F a = x := by
  by_contra hn
  obtain ⟨P, hp⟩ := Nonconstant.exists_pole hn
  exact hp.not_ge (h P)

theorem nonempty_place (F : Type) [Field F] [Algebra K F] [IsCurve K F] :
    Nonempty (Place K F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant (K := K) F
  obtain ⟨P, -⟩ := hx.exists_pole
  exact ⟨P⟩

theorem fdeg_eq_one_iff (hx : Nonconstant K x) :
    fdeg K x = 1 ↔ K⟮x⟯ = ⊤ := by rw [hx.fdeg_eq, finrank_eq_one_iff_eq_top]


variable [IsCurve K L]

theorem fdeg_algebraMap_curve [Algebra F L] [IsScalarTower K F L] (x : F) :
    fdeg K (algebraMap F L x) = fdeg K x * finrank F L := by
  let φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L
  change fdeg K (φ x) = _
  by_cases hx : Nonconstant K x
  · rw [(hx.map φ).fdeg_eq, hx.fdeg_eq, finrank_mul_finrank]
    have h : K⟮φ x⟯ = K⟮x⟯.map φ := by rw [adjoin_map, Set.image_singleton]
    rw [h]
    exact (Algebra.finrank_eq_of_equiv_equiv (K⟮x⟯.equivMap φ).toRingEquiv
      (RingEquiv.refl L) rfl).symm
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp

theorem surjective_of_fdeg_le (φ : F →ₐ[K] L) (hx : Nonconstant K x)
    (h : fdeg K (φ x) ≤ fdeg K x) : Function.Surjective φ := by
  let : Algebra F L := φ.toRingHom.toAlgebra
  have : IsScalarTower K F L := .of_algebraMap_eq fun _ => (φ.commutes _).symm
  have hp := (hx.map φ).fdeg_pos
  have he : fdeg K (φ x) = fdeg K x * finrank F L := fdeg_algebraMap_curve x
  have hr : finrank F L = 1 := by
    rw [he] at h hp
    exact le_antisymm ((Nat.mul_le_mul_left_iff hx.fdeg_pos).mp (by simpa))
      (Nat.pos_of_mul_pos_left hp)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/Fiber.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Fibers of a map to the line
-/

section
noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

open Polynomial hiding map_ne_zero

variable {F : Type} [Field F] [Algebra K F]
variable {x : F} {P : Place K F}

namespace Place

variable (P)

private theorem val_le_iff {y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x ≤ P.valSub.valuation y ↔ P.ord y ≤ P.ord x := by
  rw [← P.reg_div_iff hx hy, ← P.mem_valSub, ← P.valSub.valuation_le_one_iff, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hy))]

private theorem val_eq_iff {y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x = P.valSub.valuation y ↔ P.ord x = P.ord y := by
  rw [le_antisymm_iff, val_le_iff P hx hy, val_le_iff P hy hx, and_comm, ← le_antisymm_iff]

private theorem ord_eq_of_val_eq {y : F}
    (h : P.valSub.valuation x = P.valSub.valuation y) :
    P.ord x = P.ord y := by
  have hz : x = 0 ↔ y = 0 := by
    rw [← map_eq_zero P.valSub.valuation, h, map_eq_zero]
  by_cases hx : x = 0
  · rw [hx, hz.mp hx]
  exact (val_eq_iff P hx (mt hz.mpr hx)).mp h


theorem ord_aeval_of_neg (h : P.ord x < 0) (p : K[X]) :
    P.ord (aeval x p) = p.natDegree * P.ord x := by
  by_cases hp : p = 0
  · simp [hp]
  have : P.valSub.valuation.IsTrivialOn K := by
    refine ⟨fun a ha => ?_⟩
    rw [← P.valSub.valuation.map_one,
      val_eq_iff P ((map_ne_zero _).mpr ha) one_ne_zero]
    simp
  have hv : 1 < P.valSub.valuation x := by
    rwa [← not_le, P.valSub.valuation_le_one_iff, P.mem_valSub, Reg, not_le]
  rw [← P.ord_pow]
  exact ord_eq_of_val_eq P (by
    rw [map_pow]
    exact valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hv hp)

theorem value_aeval [PlaceTheory K] [IsCurve K F] (x : F) {p : K[X]} (hp : 0 < p.natDegree) :
    P.value (aeval x p) = (P.value x).map (fun a => p.eval a) := by
  rcases lt_or_ge (P.ord x) 0 with h | h
  · have hn : P.ord (aeval x p) < 0 := by
      rw [P.ord_aeval_of_neg h]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hp) h
    rw [P.value_eq_none_iff.mpr hn, P.value_eq_none_iff.mpr h]
    rfl
  rw [P.value_eq_some h, P.value_eq_some (P.reg_aeval h p), P.res_aeval h]
  rfl

end Place


section

variable [FinitenessOfSupport K] [IsCurve K F]

theorem poles_aeval (x : F) (p : K[X]) :
    poles K (aeval x p) = p.natDegree • poles K x := by
  ext P
  rw [Finsupp.smul_apply]
  rcases lt_or_ge (P.ord x) 0 with h | h
  · rw [poles_apply, P.ord_aeval_of_neg h, poles_apply_of_neg h, nsmul_eq_mul, ← mul_neg]
    exact max_eq_left (mul_nonneg (Int.natCast_nonneg _) (neg_nonneg.mpr h.le))
  rw [poles_apply_eq_zero.mpr h, smul_zero, poles_apply_eq_zero]
  exact P.reg_aeval h p

theorem fdeg_aeval (x : F) (p : K[X]) :
    fdeg K (aeval x p) = p.natDegree * fdeg K x := by
  refine Int.ofNat_inj.mp ?_
  rw [← deg_poles, poles_aeval, map_nsmul, deg_poles, nsmul_eq_mul, Nat.cast_mul]

end

/-- Fiber divisor, with multiplicity. -/
def fiberDiv (x : F) : Option K → Divisor K F
  | none => poles K x
  | some a => poles K (x - algebraMap K F a)⁻¹

variable [DivisorTheory K] [IsCurve K F]

theorem Nonconstant.aeval (hx : Nonconstant K x) {p : K[X]} (hp : 0 < p.natDegree) :
    Nonconstant K (Polynomial.aeval x p) := by
  rw [← fdeg_pos_iff, fdeg_aeval]
  exact mul_pos hp hx.fdeg_pos

omit [DivisorTheory K] [IsCurve K F] in
theorem fiberDiv_nonneg (x : F) (a : Option K) : 0 ≤ fiberDiv x a := by
  cases a <;> exact poles_nonneg _


theorem fiberDiv_some (x : F) (a : K) :
    fiberDiv x (some a) = poles K x + divs K (x - algebraMap K F a) := by
  rw [fiberDiv, poles_inv, poles_sub_C]

theorem deg_fiberDiv (x : F) (a : Option K) : deg (fiberDiv x a) = fdeg K x := by
  cases a with
  | none => exact deg_poles _
  | some => rw [fiberDiv_some, map_add, deg_divs, add_zero, deg_poles]

namespace Nonconstant

theorem fiberDiv_pos (hx : Nonconstant K x) {a} :
    0 < fiberDiv x a P ↔ P.value x = a := by
  cases a with
  | none => rw [fiberDiv, poles_apply_pos, P.value_eq_none_iff]
  | some a =>
      rw [fiberDiv, poles_apply_pos, P.ord_inv, neg_neg_iff_pos,
        P.value_eq_iff_van, P.van_iff ((hx.sub_algebraMap a).ne_zero)]

theorem fiberDiv_support (hx : Nonconstant K x) (a : Option K) :
    ((fiberDiv x a).support : Set (Place K F)) = fiber x a := by
  ext P
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact (fiberDiv_nonneg x a P).lt_iff_ne'.symm.trans hx.fiberDiv_pos

theorem finite_fiber (hx : Nonconstant K x) (a : Option K) : (fiber x a).Finite := by
  rw [← hx.fiberDiv_support]
  exact Finset.finite_toSet _

theorem ncard_fiber_le (hx : Nonconstant K x) (a : Option K) : (fiber x a).ncard ≤ fdeg K x := by
  rw [← hx.fiberDiv_support, Set.ncard_coe_finset]
  have := support_card_le_deg (fiberDiv_nonneg x a)
  rw [deg_fiberDiv] at this
  exact_mod_cast this


theorem ncard_fiber_eq_iff (hx : Nonconstant K x) (a : Option K) :
    (fiber x a).ncard = fdeg K x ↔ ∀ P, fiberDiv x a P ≤ 1 := by
  let D := fiberDiv x a
  have h (P) (hp : P ∈ D.support) : 1 ≤ D P :=
    Int.add_one_le_iff.mpr ((fiberDiv_nonneg x a P).lt_of_ne' (Finsupp.mem_support_iff.mp hp))
  have hone : (D.support.card : ℤ) = ∑ _P ∈ D.support, (1 : ℤ) := by simp
  rw [← hx.fiberDiv_support, Set.ncard_coe_finset, ← Int.ofNat_inj, hone,
    ← deg_fiberDiv x a, deg_apply, Finset.sum_eq_sum_iff_of_le h]
  refine ⟨fun eq P => ?_, fun le P hp => (h P hp).antisymm (le P)⟩
  by_cases hp : P ∈ D.support
  · exact (eq P hp).ge
  exact le_trans (Finsupp.notMem_support_iff.mp hp).le zero_le_one

theorem value_surjective (hx : Nonconstant K x) :
    Function.Surjective (fun P : Place K F => P.value x) := by
  intro a
  obtain ⟨P, h⟩ := exists_coeff_pos (D := fiberDiv x a)
    (by rw [deg_fiberDiv]; exact_mod_cast hx.fdeg_pos)
  exact ⟨P, hx.fiberDiv_pos.mp h⟩

theorem exists_value (hx : Nonconstant K x) (a : Option K) : ∃ P : Place K F, P.value x = a :=
  hx.value_surjective a

end Nonconstant

instance : Infinite (Place K F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant (K := K) F
  exact Infinite.of_surjective _ hx.value_surjective

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/RiemannSpace.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Riemann spaces
-/

section
noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

open Module Filter

variable {F : Type} [Field F] [Algebra K F]
variable {D E : Divisor K F} {x y : F} {P : Place K F}

theorem mem_space_iff : x ∈ space D ↔ x = 0 ∨ ∀ P, -D P ≤ P.ord x := .rfl

theorem mem_space (hx : x ≠ 0) : x ∈ space D ↔ ∀ P, -D P ≤ P.ord x :=
  or_iff_right hx

theorem space_mono (h : D ≤ E) : space D ≤ space E := by
  intro x hx
  rw [mem_space_iff] at *
  exact hx.imp_right fun hx P => (neg_le_neg (h P)).trans (hx P)

@[simp] theorem one_mem_space : (1 : F) ∈ space D ↔ 0 ≤ D := by
  rw [mem_space one_ne_zero]
  simp only [Place.ord_one, neg_nonpos]
  rfl

theorem algebraMap_mem_space (h : 0 ≤ D) (a : K) : algebraMap K F a ∈ space D :=
  mem_space_iff.mpr (.inr fun P => by rw [Place.ord_algebraMap, neg_nonpos]; exact h P)

theorem mem_space_sub_single (hx : x ≠ 0) (hxD : x ∈ space D) :
    x ∈ space (D - Finsupp.single P 1) ↔ -D P < P.ord x := by
  rw [mem_space hx]
  refine ⟨fun h => ?_, fun h Q => ?_⟩
  · specialize h P
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h
    omega
  · rw [Finsupp.sub_apply]
    by_cases e : Q = P
    · subst Q
      rw [Finsupp.single_eq_same]
      omega
    rw [Finsupp.single_eq_of_ne e, sub_zero]
    exact (mem_space hx).mp hxD Q

section
variable [DivisorTheory K] [IsCurve K F]

theorem mem_space_divs (hx : x ≠ 0) : x ∈ space D ↔ 0 ≤ divs K x + D := by
  rw [mem_space hx, ← neg_le_iff_add_nonneg, Finsupp.le_def]
  simp only [Finsupp.neg_apply, divs_apply]

theorem mem_space_poles (h : 0 ≤ D) : x ∈ space D ↔ poles K x ≤ D := by
  by_cases hx : x = 0
  · simp [hx, h]
  rw [mem_space_divs hx, poles_le_iff h, neg_le_iff_add_nonneg']

theorem mul_mem_space (hx : x ∈ space D) (hy : y ∈ space E) :
    x * y ∈ space (D + E) := by
  by_cases h : x * y = 0
  · simp [h]
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp h
  rw [mem_space_divs h, divs_mul hx' hy', add_add_add_comm]
  exact add_nonneg ((mem_space_divs hx').mp hx) ((mem_space_divs hy').mp hy)

theorem space_bot_of_neg (h : deg D < 0) : space D = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  by_contra hn
  have := deg_nonneg ((mem_space_divs hn).mp hx)
  rw [map_add, deg_divs, zero_add] at this
  exact h.not_ge this


private theorem step (D : Divisor K F) (P : Place K F) :
    ∃ y : F, y ≠ 0 ∧ space D ≤ space (D - Finsupp.single P 1) ⊔ Submodule.span K {y} := by
  by_cases hh : ∀ y ∈ space D, y ≠ 0 → -D P < P.ord y
  · refine ⟨1, one_ne_zero, le_trans ?_ le_sup_left⟩
    intro x hxD
    by_cases hx : x = 0
    · simp [hx]
    exact (mem_space_sub_single hx hxD).mpr (hh x hxD hx)
  push Not at hh
  obtain ⟨y, hyD, hy, hyP⟩ := hh
  have ey : P.ord y = -D P := le_antisymm hyP ((mem_space hy).mp hyD P)
  refine ⟨y, hy, fun x hxD => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hr : P.Reg (x / y) := by
    rw [P.reg_div_iff hx hy, ey]
    exact (mem_space hx).mp hxD P
  let a := P.res (x / y)
  let z := x - a • y
  refine Submodule.mem_sup.mpr
    ⟨z, ?_, a • y, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩, sub_add_cancel ..⟩
  by_cases hz : z = 0
  · simp [hz]
  have hzD : z ∈ space D := (space D).sub_mem hxD ((space D).smul_mem a hyD)
  rw [mem_space_sub_single hz hzD]
  have hzdiv : P.Van (z / y) := by
    unfold z
    rw [sub_div, Algebra.smul_def, mul_div_cancel_right₀ _ hy]
    exact P.van_sub_res hr
  rwa [P.van_iff (div_ne_zero hz hy), P.ord_div hz hy, ey, sub_pos] at hzdiv

instance space_finite (D : Divisor K F) : Module.Finite K (space D) := by
  induction D using (measure (fun D : Divisor K F => (deg D + 1).toNat)).wf.induction with
  | h D ih =>
    by_cases h : deg D < 0
    · rw [space_bot_of_neg h]
      infer_instance
    obtain ⟨P⟩ := nonempty_place (K := K) F
    have := ih (D - Finsupp.single P 1) (by
      change (deg _ + 1).toNat < (deg _ + 1).toNat
      rw [map_sub, deg_single]; omega)
    obtain ⟨y, -, le⟩ := step D P
    exact Submodule.finiteDimensional_of_le le

theorem ell_sub_single (D : Divisor K F) (P : Place K F) :
    ell D ≤ ell (D - Finsupp.single P 1) + 1 := by
  obtain ⟨y, hy, le⟩ := step D P
  refine (Submodule.finrank_mono le).trans ?_
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by
    rw [finrank_span_singleton hy]; exact le_rfl)


theorem ell_mono (h : D ≤ E) : ell D ≤ ell E :=
  Submodule.finrank_mono (space_mono h)

theorem ell_zero_iff : ell D = 0 ↔ space D = ⊥ :=
  Submodule.finrank_eq_zero

theorem ell_of_neg (h : deg D < 0) : ell D = 0 :=
  ell_zero_iff.mpr (space_bot_of_neg h)

theorem ell_pos_iff :
    0 < ell D ↔ ∃ x ∈ space D, x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, Ne, ell_zero_iff,
    Submodule.eq_bot_iff]
  simp

theorem ell_pos_iff_effective :
    0 < ell D ↔ ∃ x, x ≠ 0 ∧ 0 ≤ divs K x + D := by
  rw [ell_pos_iff]
  refine exists_congr fun x => ?_
  rw [and_comm]
  exact and_congr_right fun hx => mem_space_divs hx

theorem ell_jump_iff :
    ell (D - Finsupp.single P 1) < ell D ↔
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  have le := space_mono (D := D - Finsupp.single P 1)
    (E := D) (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one))
  constructor
  · intro lt
    have ne : space (D - Finsupp.single P 1) ≠ space D := fun eq =>
      lt.ne (congrArg (fun s : Submodule K F => finrank K s) eq)
    obtain ⟨x, hxD, hx⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne le ne)
    have hne : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
    rw [mem_space_sub_single hne hxD, not_lt] at hx
    exact ⟨x, hxD, hne, hx.antisymm ((mem_space hne).mp hxD P)⟩
  · rintro ⟨x, hxD, hne, hord⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le fun ge =>
        ((mem_space_sub_single hne hxD).mp (ge hxD)).ne hord.symm)

theorem deficiency_mono (h : D ≤ E) : deg D - ell D ≤ deg E - ell E := by
  obtain ⟨G,hG,rfl⟩ : ∃ G, 0 ≤ G ∧ E = D + G :=
    ⟨E-D, sub_nonneg.mpr h, (add_sub_cancel D E).symm⟩
  clear h
  refine divisor_nonneg_induction
    (M := fun C => deg D - ell D ≤ deg (D + C) - ell (D+C)) (by simp) ?_ G hG
  intro C _ ih P
  refine ih.trans ?_
  rw [← add_assoc, map_add deg (D+C), deg_single]
  have := ell_sub_single (D+C+Finsupp.single P 1) P
  rw [add_sub_cancel_right] at this
  omega


theorem ell_le_deg (h : 0 ≤ deg D) : (ell D : ℤ) ≤ deg D + 1 := by
  obtain ⟨P⟩ := nonempty_place (K := K) F
  let E := D - Finsupp.single P (deg D + 1)
  have he : deg E = -1 := by
    unfold E; rw [map_sub, deg_single]; omega
  have le : E ≤ D := sub_le_self D (Finsupp.single_nonneg.mpr (by omega))
  have := deficiency_mono le
  rw [ell_of_neg (by omega), he] at this
  omega

@[simp] theorem ell_zero : ell (0 : Divisor K F) = 1 := by
  have pos : 0 < ell (0 : Divisor K F) := ell_pos_iff.mpr ⟨1, by simp, one_ne_zero⟩
  have := ell_le_deg (D := (0 : Divisor K F)) (by simp)
  rw [map_zero] at this
  omega

theorem exists_nonconstant_mem (h : 1 < ell D) : ∃ x ∈ space D, Nonconstant K x := by
  by_contra! hn
  have le : space D ≤ space 0 := by
    intro x hx
    obtain ⟨a,rfl⟩ := not_nonconstant_iff.mp (hn x hx)
    exact algebraMap_mem_space le_rfl a
  have : ell D ≤ ell (0 : Divisor K F) := Submodule.finrank_mono le
  rw [ell_zero] at this
  omega

theorem mem_space_divs_add (hx : x ≠ 0) :
    y ∈ space (divs K x + D) ↔ y * x ∈ space D := by
  by_cases hy : y = 0
  · simp [hy]
  rw [mem_space_divs hy, mem_space_divs (mul_ne_zero hy hx), divs_mul hy hx, add_assoc]


theorem ell_divs_add (x : F) (D : Divisor K F) : ell (divs K x + D) = ell D := by
  by_cases hx : x = 0
  · simp [hx]
  have le (z : F) (hz : z ≠ 0) (E : Divisor K F) : ell (divs K z + E) ≤ ell E := by
    let f : space (divs K z + E) →ₗ[K] space E :=
      (LinearMap.mulRight K z).restrict fun _ hy => (mem_space_divs_add hz).mp hy
    exact LinearMap.finrank_le_finrank_of_injective (f := f)
      fun _ _ h => Subtype.ext (mul_right_cancel₀ hz (congrArg Subtype.val h))
  exact le_antisymm (le x hx D) (by simpa using le x⁻¹ (inv_ne_zero hx) (divs K x + D))


theorem poles_single_of_ord
    {n : ℤ} (hn : 0 ≤ n)
    (hm : x ∈ space (Finsupp.single P n)) (hord : P.ord x = -n) :
    poles K x = Finsupp.single P n := by
  refine le_antisymm ((mem_space_poles (Finsupp.single_nonneg.mpr hn)).mp hm)
    ((single_le_divisor (poles_nonneg x)).mpr ?_)
  rw [poles_apply, hord, neg_neg]
  exact le_max_left ..

theorem Place.exists_poles_single_of_jump (P : Place K F) {n : ℤ} (hn : 0 ≤ n)
    (hj : ell (Finsupp.single P (n-1)) < ell (Finsupp.single P n)) :
    ∃ x, poles K x = Finsupp.single P n := by
  rw [Finsupp.single_sub, ell_jump_iff] at hj
  obtain ⟨x, hm, -, ho⟩ := hj
  exact ⟨x, poles_single_of_ord hn hm (by simpa using ho)⟩

end

variable [IsCurve K F] [RiemannRochBounds K]

theorem exists_effective (h : (genus K F : ℤ) ≤ deg D) : ∃ x, x ≠ 0 ∧ 0 ≤ divs K x + D :=
  ell_pos_iff_effective.mp (by have := rr_lower D; omega)

theorem ell_genus_zero (hg : genus K F = 0) (hD : 0 ≤ deg D) :
    (ell D : ℤ) = deg D + 1 := by
  have := ell_le_deg hD
  have := rr_lower D
  omega


theorem section_high (F : Type) [Field F] [Algebra K F] [IsCurve K F] :
    ∃ m : ℤ, ∀ D : Divisor K F, m ≤ deg D → ∀ P,
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  obtain ⟨m,hm⟩ := rr_high (K := K) F
  refine ⟨m+1, fun D hD P => ell_jump_iff.mp ?_⟩
  have hd := hm D (by omega)
  have he := hm (D - Finsupp.single P 1) (by rw [map_sub, deg_single]; omega)
  rw [map_sub, deg_single] at he
  omega

theorem Place.exists_poles_single (P : Place K F) :
    ∀ᶠ n : ℤ in atTop, ∃ x, poles K x = Finsupp.single P n := by
  obtain ⟨m,hm⟩ := section_high (K := K) F
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (0 : ℤ)] with n hn h0
  obtain ⟨x, hx, -, ho⟩ := hm (Finsupp.single P n) (by rwa [deg_single]) P
  exact ⟨x, poles_single_of_ord h0 hx (by simpa using ho)⟩

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/Equivalence.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Equivalence of function fields

Places, divisors, and preservation of genus.
-/

section
noncomputable section
namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

variable {F G : Type} [Field F] [Field G] [Algebra K F] [Algebra K G]
  (e : F ≃ₐ[K] G)

def placeOfEquiv (P : Place K G) : Place K F where
  ord x := P.ord (e x)
  ord_zero := by simp
  ord_mul hx hy := by rw [map_mul, P.ord_mul (by simpa) (by simpa)]
  min_ord_le h := by
    rw [map_add]
    exact P.min_ord_le (by rwa [← map_add, map_ne_zero_iff _ e.injective])
  ord_algebraMap _ := by simp
  exists_ord_one := by
    obtain ⟨z, hz⟩ := P.exists_ord_one
    exact ⟨e.symm z, by simpa⟩

def placeEquiv : Place K G ≃ Place K F where
  toFun := placeOfEquiv e
  invFun := placeOfEquiv e.symm
  left_inv P := Place.ext fun x => by simp [placeOfEquiv]
  right_inv P := Place.ext fun x => by simp [placeOfEquiv]

@[simp] lemma placeEquiv_ord (P : Place K G) (x : F) :
    (placeEquiv e P).ord x = P.ord (e x) := rfl

lemma placeEquiv_symm : (placeEquiv e).symm = placeEquiv e.symm := rfl

@[simp] lemma placeEquiv_reg (P : Place K G) (x : F) :
    (placeEquiv e P).Reg x ↔ P.Reg (e x) := .rfl

@[simp] lemma placeEquiv_van (P : Place K G) (x : F) :
    (placeEquiv e P).Van x ↔ P.Van (e x) := by simp [Place.Van]

@[simp] lemma placeEquiv_res (P : Place K G) (x : F) :
    (placeEquiv e P).res x = P.res (e x) := by simp [Place.res]

def divisorEquiv : Divisor K F ≃+ Divisor K G :=
  Finsupp.domCongr (placeEquiv e).symm

variable (D : Divisor K F)

@[simp] lemma divisorEquiv_apply (P : Place K G) :
    divisorEquiv e D P = D (placeEquiv e P) := rfl

@[simp] lemma deg_divisorEquiv :
    deg (divisorEquiv e D) = deg D :=
  Finsupp.sum_equivMapDomain (placeEquiv e).symm D (fun _ x => x)

@[simp] lemma mem_space_divisorEquiv (x : F) :
    e x ∈ space (divisorEquiv e D) ↔ x ∈ space D := by
  change (e x = 0 ∨ ∀ P, -D (placeEquiv e P) ≤ P.ord (e x)) ↔
    (x = 0 ∨ ∀ P, -D P ≤ P.ord x)
  rw [← (placeEquiv e).forall_congr_right]
  simp

@[simp] lemma ell_divisorEquiv :
    ell (divisorEquiv e D) = ell D := by
  refine (e.toLinearEquiv.ofSubmodules _ _ ?_).finrank_eq.symm
  rw [Submodule.map_equiv_eq_comap_symm]
  exact Submodule.ext fun y => by
    change e.symm y ∈ space D ↔ _
    rw [← mem_space_divisorEquiv e, e.apply_symm_apply]

include e in
lemma genus_eq_of_equiv : genus K F = genus K G := by
  have h : (⨆ D, (deg (divisorEquiv e D) + 1 - (ell (divisorEquiv e D) : ℤ)).toNat)
      = genus K G :=
    (divisorEquiv e).toEquiv.iSup_comp (g := fun D => (deg D + 1 - (ell D : ℤ)).toNat)
  simpa only [genus, deg_divisorEquiv, ell_divisorEquiv] using h

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/OrderTheory.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Function field API

Grouped API. For central interfaces and how to use them, see
`Four.FunctionField.DivisorBounds`.
-/
end
