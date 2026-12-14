import Conjectures.Goldbach.PolynomialTripleCollisions.BLFourBase
import Conjectures.Goldbach.PolynomialTripleCollisions.BLFourTheory
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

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
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/LowGenus/FirstOrderTest.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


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

namespace BLFour.LowGenus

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
  if g = 0 then x^j else if Nat.mod j 2 = 0 then x^(j/2) else x^((j-3)/2)*y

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

end BLFour.LowGenus
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/LowGenus/ClassificationStatement.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Low genus classification: interface

Used both in the necessity proof for C and in proving correctness of the curve test.
-/

section

namespace BLFour.LowGenus


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

/-- Weierstrass coordinates for a chosen origin. -/
structure CubicChart (O : Place K F) where
  a : K
  b : K
  smooth : 4 * a^3 + 27 * b^2 ≠ 0
  x : F
  y : F
  equation : y^2 = x^3 + algebraMap K F a * x + algebraMap K F b
  poles_x : poles K x = Finsupp.single O 2
  poles_y : poles K y = Finsupp.single O 3

/-- Additional data and properties: generation, lifting affine points, and
the involution (opposite) and its relation to fibers of the x-coordinate. -/
structure CubicData (O : Place K F) extends CubicChart O where
  generate : K⟮x, y⟯ = ⊤
  lift (u v : K) (h : v^2 = u^3 + a*u + b) :
    ∃ P : Place K F, P ≠ O ∧ P.res x = u ∧ P.res y = v
  σ : F ≃ₐ[K] F
  σx : σ x = x
  σy : σ y = -y
  σ_involutive : Function.Involutive σ
  div_x (P P' : Place K F) (h : P ≠ O) (h' : ∀ z, P'.ord z = P.ord (σ z)) :
    divs K (x - algebraMap K F (P.res x)) =
      Finsupp.single P 1 + Finsupp.single P' 1 - Finsupp.single O 2

variable (K)

/-- Classification, output statement for use by other components. -/
class Classification : Prop where
  line {F : Type} [Field F] [Algebra K F] [IsCurve K F] (h : genus K F = 0) (O : Place K F) :
    ∃ x : F, poles K x = Finsupp.single O 1
  cubic {F : Type} [Field F] [Algebra K F] [IsCurve K F] (h : genus K F = 1) (O : Place K F) :
    Nonempty (CubicData O)

end BLFour.LowGenus
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/LowGenus/PoleFiltration.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Functions filtered by pole order at a single place

The cancellation lemma is very close to the proof in the independent
`FunctionField.RiemannSpace` (inside `step`, there used for the one-step dimension bound).
-/

section
noncomputable section
namespace BLFour.LowGenus


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

variable {F : Type} [Field F] [Algebra K F]


/-- Regular off `O`, with at most a pole of order `n` there. -/
structure Below (O : Place K F) (n : ℕ) (x : F) : Prop where
  bound : -(n:ℤ) ≤ O.ord x
  reg {P} : P ≠ O → P.Reg x

/-- Regular off `O`, with **exact** order `-n` there. -/
structure Leading (O : Place K F) (n : ℕ) (x : F) : Prop extends Below O n x where
  ne : x ≠ 0
  ord : O.ord x = -(n:ℤ)

variable {O : Place K F} {x y : F} {m n : ℕ}

lemma Below.zero : Below O n 0 := ⟨by simp, fun _ => Place.reg_zero _⟩

lemma below_iff : Below O n x ↔ x ∈ space (Finsupp.single O (n:ℤ)) := by
  classical
  constructor
  · intro h
    refine .inr fun P => ?_
    by_cases e : P = O
    · simpa only [e, Finsupp.single_eq_same] using h.bound
    · simpa only [Finsupp.single_eq_of_ne e, neg_zero] using h.reg e
  · rintro (rfl | h)
    · exact .zero
    exact ⟨by simpa using h O, fun {P} e => by simpa [Finsupp.single_eq_of_ne e] using h P⟩

lemma Below.mono (h : Below O m x) (le : m ≤ n) : Below O n x :=
  ⟨le_trans (neg_le_neg (Int.ofNat_le.mpr le)) h.bound, h.reg⟩

lemma Below.const (c : K) : Below O n ((algebraMap K F) c) := ⟨by simp, fun _ => Place.reg_algebraMap ..⟩

lemma Below.add (hx : Below O n x) (hy : Below O n y) : Below O n (x + y) :=
  below_iff.mpr (Submodule.add_mem _ (below_iff.mp hx) (below_iff.mp hy))

lemma Below.sub (hx : Below O n x) (hy : Below O n y) : Below O n (x - y) :=
  below_iff.mpr (Submodule.sub_mem _ (below_iff.mp hx) (below_iff.mp hy))

lemma Below.cmul (h : Below O n x) (c : K) : Below O n ((algebraMap K F) c * x) := by
  rw [← Algebra.smul_def, below_iff]
  exact Submodule.smul_mem _ c (below_iff.mp h)

lemma Below.mul (hx : Below O m x) (hy : Below O n y) : Below O (m+n) (x*y) := by
  by_cases e : x*y = 0
  · rw [e]; exact .zero
  obtain ⟨x0, y0⟩ := mul_ne_zero_iff.mp e
  refine ⟨?_, fun ne => Place.reg_mul _ (hx.reg ne) (hy.reg ne)⟩
  rw [O.ord_mul x0 y0, Nat.cast_add, neg_add]
  exact add_le_add hx.bound hy.bound

lemma Below.reg_all (h : Below O 0 x) (P : Place K F) : P.Reg x := by
  by_cases e : P = O
  · rw [e]; simpa using h.bound
  · exact h.reg e

lemma Leading.mk' (ne : x ≠ 0) (e : O.ord x = -(n:ℤ))
    (reg : ∀ {P}, P ≠ O → P.Reg x) : Leading O n x :=
  ⟨⟨e.ge, reg⟩, ne, e⟩

lemma Leading.of_pos (e : O.ord x = -(n:ℤ)) (reg : ∀ {P}, P ≠ O → P.Reg x)
    (hn : 0 < n) : Leading O n x :=
  .mk' (O.ne_zero_of_ord_ne (by omega)) e reg

lemma Leading.one : Leading O 0 1 :=
  .mk' one_ne_zero (by simp) (fun _ => Place.reg_one _)

lemma Leading.mul (hx : Leading O m x) (hy : Leading O n y) : Leading O (m+n) (x*y) :=
  ⟨hx.toBelow.mul hy.toBelow, mul_ne_zero hx.ne hy.ne,
    by rw [O.ord_mul hx.ne hy.ne, Nat.cast_add, neg_add, hx.ord, hy.ord]⟩

lemma Leading.cmul (h : Leading O n x) {c : K} (hc : c ≠ 0) : Leading O n ((algebraMap K F) c * x) :=
  ⟨h.toBelow.cmul c, mul_ne_zero ((map_ne_zero (algebraMap K F)).mpr hc) h.ne,
    (O.ord_C_mul hc x).trans h.ord⟩

lemma Leading.pow (h : Leading O n x) (d : ℕ) : Leading O (d * n) (x ^ d) := by
  induction d with
  | zero => rw [zero_mul, pow_zero]; exact .one
  | succ d ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul h

lemma Leading.sub (hx : Leading O n x) (hy : Below O m y) (lt : m < n) :
    Leading O n (x - y) := by
  refine .of_pos ?_ (fun ne => Place.reg_sub _ (hx.reg ne) (hy.reg ne)) (by omega)
  have l : O.ord x < O.ord y := by have := hx.ord; have := hy.bound; omega
  exact (O.ord_sub_of_lt hx.ne l).trans hx.ord

lemma Leading.shift (hx : Leading O n x) (c : K) (hn : 0 < n) :
    Leading O n (x - (algebraMap K F) c) :=
  hx.sub (.const _) hn

lemma Leading.nonconstant (hx : Leading O n x) (hn : 0 < n) : Nonconstant K x :=
  O.nonconstant_of_ord_ne (by rw [hx.ord]; omega)

lemma Leading.not_below (hx : Leading O (n+1) x) : ¬ Below O n x := by
  intro h
  have := hx.ord; have := h.bound; omega

lemma Below.drop (hx : Below O (n+1) x) (h : ¬ Leading O (n+1) x) : Below O n x := by
  refine ⟨?_, hx.reg⟩
  by_contra! lt
  exact h (.of_pos (by have := hx.bound; omega) hx.reg (by omega))

section
variable [PlaceTheory K] [IsCurve K F]

/-- Cancel a pole by subtracting a suitable multiple of a function of exact pole order. -/
lemma Below.cancel (hx : Below O (n+1) x) (hy : Leading O (n+1) y) :
    ∃ c : K, Below O n (x - (algebraMap K F) c * y) := by
  have r : O.Reg (x/y) := by
    by_cases x0 : x = 0
    · simp [x0]
    rw [O.reg_div_iff x0 hy.ne, hy.ord]
    exact hx.bound
  obtain ⟨c, hc⟩ := PlaceTheory.residue O r
  refine ⟨c, (hx.sub (hy.toBelow.cmul c)).drop ?_⟩
  intro e
  rw [show x/y - (algebraMap K F) c = (x - (algebraMap K F) c * y)/y by rw [sub_div, mul_div_cancel_right₀ _ hy.ne],
    O.van_iff (div_ne_zero e.ne hy.ne), O.ord_div e.ne hy.ne, e.ord, hy.ord, sub_self] at hc
  exact lt_irrefl _ hc

lemma Leading.cancel (hx : Leading O (n+1) x) (hy : Leading O (n+1) y) :
    ∃ c : K, c ≠ 0 ∧ Below O n (x - (algebraMap K F) c * y) := by
  obtain ⟨c, hc⟩ := hx.toBelow.cancel hy
  exact ⟨c, fun e => hx.not_below (by simpa [e] using hc), hc⟩

end

namespace Leading

variable [DivisorTheory K] [IsCurve K F]
open scoped IntermediateField

lemma poles_eq (h : Leading O n x) : poles K x = Finsupp.single O (n:ℤ) :=
  poles_single_of_ord (Int.natCast_nonneg _) (below_iff.mp h.toBelow) h.ord

lemma of_poles (h : poles K x = Finsupp.single O (n:ℤ)) (hn : 0 < n) :
    Leading O n x := by
  refine .of_pos ?_ ?_ hn
  · have e := poles_apply x O
    rw [h, Finsupp.single_eq_same] at e
    omega
  · intro P ne
    rw [← poles_apply_eq_zero, h, Finsupp.single_eq_of_ne ne]

lemma degree (h : Leading O n x) : fdeg K x = n := by
  rw [fdeg, h.poles_eq, deg_single, Int.toNat_natCast]

lemma rank (h : Leading O n x) (hn : 0 < n) : Module.finrank K⟮x⟯ F = n := by
  rw [← (h.nonconstant hn).fdeg_eq, h.degree]

lemma of_degree (h : O.ord x ≤ -(n:ℤ)) (h' : fdeg K x ≤ n) (hn : 0 < n) :
    Leading O n x := by
  have le : Finsupp.single O (n:ℤ) ≤ poles K x := by
    rw [single_le_divisor (poles_nonneg x), poles_apply]
    omega
  refine of_poles (eq_of_le_of_deg_eq le (le_antisymm (deg_mono le) ?_)).symm hn
  rw [deg_poles, deg_single]
  exact_mod_cast h'

lemma exists_res (h : Leading O n x) (hn : 0 < n) (c : K) :
    ∃ P : Place K F, P ≠ O ∧ P.res x = c := by
  obtain ⟨P, hp⟩ := (h.nonconstant hn).exists_value (some c)
  obtain ⟨reg, e⟩ := P.value_eq_some_iff.mp hp
  exact ⟨P, by rintro rfl; rw [Place.Reg, h.ord] at reg; omega, e⟩

lemma pos_of_res (h : Leading O n x) (hn : 0 < n)
    {P : Place K F} (ne : P ≠ O) {c : K} (e : P.res x = c) :
    0 < P.ord (x - (algebraMap K F) c) :=
  (P.van_iff (h.shift c hn).ne).mp ((P.res_eq_iff (h.reg ne)).mp e)

lemma exhaust (h : Leading O n x) (hn : 0 < n) {P : Place K F}
    (hp : n ≤ P.ord x) : Leading P n x⁻¹ :=
  of_degree (by rw [P.ord_inv]; exact neg_le_neg hp) (by rw [fdeg_inv, h.degree]) hn

omit [DivisorTheory K] [IsCurve K F] in
lemma unique_pole (h : Leading O n x) {P : Place K F} (hp : P.ord x < 0) : P = O :=
  of_not_not fun ne => hp.not_ge (h.reg ne)

lemma injective_one (h : Leading O 1 x) {P Q : Place K F}
    (p : P ≠ O) (q : Q ≠ O) (e : P.res x = Q.res x) : P = Q := by
  have t := h.shift (Q.res x) (by decide)
  have lp := h.pos_of_res (by decide) p e
  have lq := h.pos_of_res (by decide) q rfl
  exact (t.exhaust (by decide) (P := Q) (by omega)).unique_pole (by simpa)

end Leading

end BLFour.LowGenus
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/LowGenus/SourceFields.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-! # Field lemmas for the two source types -/

namespace BLFour.LowGenus

open IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F]

lemma generates_of_coprime {x y : F}
    (h : Nat.Coprime (finrank k⟮x⟯ F) (finrank k⟮y⟯ F)) :
    k⟮x,y⟯ = ⊤ := by
  apply finrank_eq_one_iff_eq_top.mp
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd
    (finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr (mem_adjoin_pair_left k x y)))
    (finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr (mem_adjoin_pair_right k x y))))

lemma fixed_of_adjoin {s : Set F} (gen : adjoin k s = ⊤)
    (σ : F ≃ₐ[k] F) (fix : ∀ x ∈ s, σ x = x) (z : F) :
    σ z = z := by
  have : σ.toAlgHom.comp (⊤ : IntermediateField k F).val = (⊤ : IntermediateField k F).val :=
    algHom_ext_of_eq_adjoin k gen.symm (fun x hx => fix x hx)
  exact AlgHom.congr_fun this ⟨z, trivial⟩

lemma exists_nontrivial_aut [CharZero k] (x : F) (h : finrank k⟮x⟯ F = 2) :
    ∃ σ : F ≃ₐ[k] F, σ x = x ∧ ¬ ∀ z, σ z = z := by
  have : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : Algebra.IsQuadraticExtension k⟮x⟯ F := ⟨h⟩
  have : Nontrivial (F ≃ₐ[k⟮x⟯] F) := by
    rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank, h]
    decide
  obtain ⟨σ, ne⟩ := exists_ne (1 : F ≃ₐ[k⟮x⟯] F)
  refine ⟨σ.restrictScalars k, σ.commutes ⟨x, mem_adjoin_simple_self k x⟩, ?_⟩
  intro e
  exact ne (AlgEquiv.ext e)

open Polynomial in
private lemma rank_le_two (y : F) (gen : k⟮y⟯ = ⊤)
    (t : k) (e : y ^ 2 = algebraMap k F t) :
    1 ≤ finrank k F ∧ finrank k F ≤ 2 := by
  have mon : (X^2 - C t).Monic := monic_X_pow_sub_C _ (by decide)
  have root : aeval y (X^2 - C t) = 0 := by simp [e]
  have int : IsIntegral k y := ⟨_, mon, root⟩
  rw [← finrank_top', ← gen, adjoin.finrank int]
  exact ⟨minpoly.natDegree_pos int, natDegree_le_of_degree_le
    ((minpoly.min k y mon root).trans_eq (degree_X_pow_sub_C (by decide) _))⟩

private lemma pair_rank_le_two (x y : F) (gen : k⟮x, y⟯ = ⊤) (a b : k)
    (e : y^2 = x^3 + algebraMap k F a * x + algebraMap k F b) :
    1 ≤ finrank k⟮x⟯ F ∧ finrank k⟮x⟯ F ≤ 2 := by
  let x' : k⟮x⟯ := ⟨x, mem_adjoin_simple_self k x⟩
  refine rank_le_two y ?_ (x'^3 + algebraMap k _ a * x' + algebraMap k _ b) ?_
  · apply restrictScalars_injective k
    rw [restrictScalars_top, adjoin_simple_adjoin_simple, gen]
  · rw [map_add, map_add, map_pow, map_mul]; exact e

lemma exists_line_field (k : Type) [Field k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (x : F),
    (¬ ∃ c : k, algebraMap k F c = x) ∧ finrank k⟮x⟯ F = 1 := by
  refine ⟨RatFunc k, inferInstance, inferInstance, RatFunc.X, ?_,
    finrank_eq_one_iff_eq_top.mpr RatFunc.adjoin_X⟩
  rintro ⟨c, hc⟩
  exact RatFunc.transcendental_X (hc ▸ (isIntegral_algebraMap).isAlgebraic)

private lemma ac_large (k : Type) [Field k] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : IsAlgClosed E) (x : E),
    ¬ ∃ c : k, algebraMap k E c = x := by
  obtain ⟨F, _, _, x, hx, -⟩ := exists_line_field k
  refine ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, algebraMap F _ x, ?_⟩
  rintro ⟨c, hc⟩
  rw [IsScalarTower.algebraMap_apply k F] at hc
  exact hx ⟨c, (algebraMap F _).injective hc⟩

lemma exists_cubic_field (a b : k) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (x y : F),
      (¬ ∃ c : k, algebraMap k F c = x) ∧
      y ^ 2 = x ^ 3 + algebraMap k F a * x + algebraMap k F b ∧
      1 ≤ finrank k⟮x⟯ F ∧ finrank k⟮x⟯ F ≤ 2 := by
  obtain ⟨E, _, _, _, x, hx⟩ := ac_large k
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (n := 2)
    (x^3 + algebraMap k E a * x + algebraMap k E b) (by decide)
  let x' : k⟮x, y⟯ := ⟨x, mem_adjoin_pair_left k x y⟩
  let y' : k⟮x, y⟯ := ⟨y, mem_adjoin_pair_right k x y⟩
  have e' : y'^2 = x'^3 + algebraMap k _ a * x' + algebraMap k _ b := Subtype.ext hy
  refine ⟨k⟮x, y⟯, inferInstance, inferInstance, x', y', ?_, e', pair_rank_le_two _ _ ?_ a b e'⟩
  · rintro ⟨c, hc⟩
    exact hx ⟨c, congrArg Subtype.val hc⟩
  · apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_insert_eq, Set.image_singleton]

end BLFour.LowGenus
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/LowGenus/CubicChart.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Facts about a cubic chart

From just the equation and pole conditions:

* upgrade to cubic data (including generation, the involution, and lifting of affine points);
* affine coordinates separate points;
* no function has a single simple pole at the origin.

Thus one can work with the affine equation and a single place at infinity.
-/

noncomputable section
namespace BLFour.LowGenus


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

variable {F : Type} [Field F] [Algebra K F]


namespace CubicChart

open scoped IntermediateField
variable [DivisorTheory K] [IsCurve K F] {O P Q : Place K F} (s : CubicChart O)

lemma leading_x : Leading O 2 s.x := .of_poles s.poles_x (by decide)

lemma leading_y : Leading O 3 s.y := .of_poles s.poles_y (by decide)

private lemma gen : K⟮s.x, s.y⟯ = ⊤ := by
  apply generates_of_coprime
  rw [s.leading_x.rank (by decide), s.leading_y.rank (by decide)]
  decide

private lemma fix_pair (σ : F ≃ₐ[K] F) (x : σ s.x = s.x) (y : σ s.y = s.y) :
    ∀ z, σ z = z :=
  fixed_of_adjoin s.gen σ (by simpa using And.intro x y)

private def swap : F ≃ₐ[K] F :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose

private lemma swap_x : s.swap s.x = s.x :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose_spec.1

private lemma swap_ne : ¬ ∀ z, s.swap z = z :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose_spec.2

private lemma swap_y : s.swap s.y = -s.y := by
  have e : (s.swap s.y)^2 = s.y^2 := by
    rw [← map_pow, s.equation]
    simp [s.swap_x]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
    (fun h => s.swap_ne (s.fix_pair _ s.swap_x h))

private lemma invol : Function.Involutive s.swap :=
  s.fix_pair (s.swap.trans s.swap)
    (by rw [AlgEquiv.trans_apply, swap_x, swap_x])
    (by rw [AlgEquiv.trans_apply, swap_y, map_neg, swap_y, neg_neg])

private abbrev opp : Place K F ≃ Place K F := placeEquiv s.swap

private lemma opp_O : s.opp O = O := by
  apply s.leading_x.unique_pole
  unfold opp
  rw [placeEquiv_ord, swap_x, s.leading_x.ord]
  decide

private lemma opp_aff (p : P ≠ O) : s.opp P ≠ O :=
  fun e => p (s.opp.injective (e.trans s.opp_O.symm))

private lemma res_opp_x : (s.opp P).res s.x = P.res s.x := by
  rw [opp, placeEquiv_res, swap_x]

private lemma res_opp_y : (s.opp P).res s.y = -P.res s.y := by
  rw [opp, placeEquiv_res, swap_y, P.res_neg]

lemma res_equation (p : P ≠ O) :
    (P.res s.y)^2 = (P.res s.x)^3 + s.a * P.res s.x + s.b := by
  have hx := s.leading_x.reg p
  have hx3 := P.reg_pow hx 3
  have ha := P.reg_algebraMap s.a
  have hax := P.reg_mul ha hx
  rw [← P.res_pow, s.equation, P.res_add (P.reg_add hx3 hax) (P.reg_algebraMap _),
    P.res_add hx3 hax, P.res_pow, P.res_mul ha hx, P.res_algebraMap, P.res_algebraMap]

lemma exists_res (u v : K) (h : v^2 = u^3 + s.a*u + s.b) :
    ∃ P : Place K F, P ≠ O ∧ P.res s.x = u ∧ P.res s.y = v := by
  obtain ⟨P, p, rfl⟩ := s.leading_x.exists_res (by decide) u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (s.res_equation p).symm) with rfl | rfl
  · exact ⟨P, p, rfl, rfl⟩
  · exact ⟨_, s.opp_aff p, s.res_opp_x, s.res_opp_y⟩

lemma simple_root (p : P ≠ O) (hy : P.res s.y = 0) :
    3*(P.res s.x)^2 + s.a ≠ 0 := by
  intro e
  apply s.smooth
  have eq := s.res_equation p
  rw [hy] at eq
  have a : s.a = -3*(P.res s.x)^2 := by linear_combination e
  rw [a] at eq
  have b : s.b = 2*(P.res s.x)^3 := by linear_combination -eq
  rw [a, b]
  ring

private lemma ram_order (p : P ≠ O) (hy : P.res s.y = 0) :
    P.ord (s.x - (algebraMap K F) (P.res s.x)) = 2 * P.ord s.y := by
  let u := P.res s.x
  have root : 0 = u^3 + s.a*u + s.b := by
    simpa [hy] using s.res_equation p
  let f := s.x^2 + (algebraMap K F) u * s.x + (algebraMap K F) (u^2 + s.a)
  have factor : s.y^2 = (s.x - (algebraMap K F) u)*f := by
    have r := congrArg (algebraMap K F) root
    unfold f
    rw [s.equation]
    simp only [map_zero, map_add, map_pow, map_mul] at r ⊢
    linear_combination -r
  have hx := s.leading_x.reg p
  have hx2 := P.reg_pow hx 2
  have hu := P.reg_algebraMap u
  have hux := P.reg_mul hu hx
  have val : P.res f = 3*(P.res s.x)^2 + s.a := by
    unfold f
    rw [P.res_add (P.reg_add hx2 hux) (P.reg_algebraMap _), P.res_add hx2 hux,
      P.res_pow, P.res_mul hu hx, P.res_algebraMap, P.res_algebraMap]
    unfold u
    ring
  obtain ⟨f0, of0⟩ := P.res_ne_zero_iff.mp (val.symm ▸ s.simple_root p hy : P.res f ≠ 0)
  have ord := congrArg P.ord factor
  rw [P.ord_pow, P.ord_mul (s.leading_x.shift u (by decide)).ne f0, of0, add_zero] at ord
  exact ord.symm

private lemma ram_lower (p : P ≠ O) (hy : P.res s.y = 0) :
    2 ≤ P.ord (s.x - (algebraMap K F) (P.res s.x)) := by
  have pos := s.leading_x.pos_of_res (by decide) p rfl
  have eq := s.ram_order p hy
  omega

private lemma opp_fixed (p : P ≠ O) (hy : P.res s.y = 0) :
    s.opp P = P ∧ P.ord s.y = 1 := by
  have t := s.leading_x.shift (P.res s.x) (by decide)
  have sat := t.exhaust (by decide) (s.ram_lower p hy)
  constructor
  · exact sat.unique_pole (by
      rw [Place.ord_inv, neg_neg_iff_pos]
      exact s.leading_x.pos_of_res (by decide) (s.opp_aff p) s.res_opp_x)
  · have ord := sat.ord
    rw [P.ord_inv, s.ram_order p hy] at ord
    omega

private lemma y_zero (hy : (s.opp P).res s.y = P.res s.y) : P.res s.y = 0 := by
  rw [s.res_opp_y] at hy
  linear_combination -hy/2

open Finsupp (single)

private lemma zeros (p : P ≠ O) :
    poles K (s.x - (algebraMap K F) (P.res s.x))⁻¹ = single P 1 + single (s.opp P) 1 := by
  classical
  symm
  apply eq_of_le_of_deg_eq
  · intro R
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, poles_apply,
      Place.ord_inv, neg_neg]
    split_ifs with h1 h2 h2
    · subst R
      exact (s.ram_lower p (s.y_zero (by rw [h2]))).trans (le_max_left _ _)
    · subst R
      have := s.leading_x.pos_of_res (by decide) p rfl
      omega
    · subst R
      have := s.leading_x.pos_of_res (by decide) (s.opp_aff p) s.res_opp_x
      omega
    · rw [add_zero]
      exact le_max_right _ _
  · rw [map_add, deg_single, deg_single, deg_poles, fdeg_inv,
      (s.leading_x.shift _ (by decide)).degree]
    decide

lemma res_injective (p : P ≠ O) (q : Q ≠ O)
    (x : P.res s.x = Q.res s.x) (y : P.res s.y = Q.res s.y) : P = Q := by
  by_cases ne : P = Q
  · exact ne
  by_cases e : P = s.opp Q
  · subst P
    exact (s.opp_fixed q (s.y_zero y)).1
  have val : 0 < poles K (s.x - (algebraMap K F) (Q.res s.x))⁻¹ P := by
    rw [poles_apply_pos, Place.ord_inv, neg_neg_iff_pos]
    exact s.leading_x.pos_of_res (by decide) p x
  rw [s.zeros q, Finsupp.add_apply, Finsupp.single_eq_of_ne ne,
    Finsupp.single_eq_of_ne e, add_zero] at val
  exact absurd val (lt_irrefl _)

/-- Upgrade to full data as needed for the necessity proof. -/
def upgrade : CubicData O where
  toCubicChart := s
  generate := s.gen
  lift := s.exists_res
  σ := s.swap
  σx := s.swap_x
  σy := s.swap_y
  σ_involutive := s.invol
  div_x P Q p e := by
    rw [show Q = s.opp P from Place.ext e, ← s.zeros p, poles_inv, poles_sub_C,
      s.poles_x, add_sub_cancel_left]

include s in
/-- There is no function with a single simple pole at O.

If t were such, all zeros of y (which are simple) would also be zeros of
σ(t)−t, yet the latter has at worst a simple pole at O rather than triple.
-/
lemma no_simple {t : F} : ¬ Leading O 1 t := by
  intro ht
  have gen : K⟮t⟯ = ⊤ :=
    (fdeg_eq_one_iff (ht.nonconstant (by decide))).mp ht.degree
  have sf : Below O 1 (s.swap t) := by
    refine ⟨?_, fun p => ht.reg (s.opp_aff p)⟩
    change _ ≤ (s.opp O).ord t
    rw [s.opp_O, ht.ord]
  have sub := sf.sub ht.toBelow
  have ne : s.swap t - t ≠ 0 :=
    sub_ne_zero.mpr fun e => s.swap_ne (fixed_of_adjoin gen s.swap (by simpa))
  have lt : O.ord s.y < O.ord (s.swap t - t) := by
    rw [s.leading_y.ord]
    exact lt_of_lt_of_le (by decide) sub.bound
  have le : divs K s.y ≤ divs K (s.swap t - t) := by
    intro P
    rw [divs_apply, divs_apply]
    by_cases p : P = O
    · rw [p]; exact lt.le
    by_cases y : P.res s.y = 0
    · obtain ⟨e, ord⟩ := s.opp_fixed p y
      have z : P.res (s.swap t - t) = 0 := by
        rw [P.res_sub (sf.reg p) (ht.reg p), sub_eq_zero, ← placeEquiv_res]
        change (s.opp P).res _ = _
        rw [e]
      rw [P.res_eq_zero_iff (sub.reg p), P.van_iff ne] at z
      omega
    · rw [(P.res_ne_zero_iff.mp y).2]
      exact sub.reg p
  have eq := eq_of_le_of_deg_eq le (by simp)
  rw [← divs_apply, eq, divs_apply] at lt
  exact lt_irrefl _ lt

end CubicChart

end BLFour.LowGenus
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/LowGenus/CubicEquation.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Obtaining the short cubic equation

Starting with functions x, y with a double and triple pole at O (and no others),
cancel leading poles K in y²−x³ by successive changes of coordinates, using that
the only functions with poles K at most O are the constants. We also check smoothness,
since in the singular case we'd get a function with a single simple pole.
-/

noncomputable section
namespace BLFour.LowGenus


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

variable {F : Type} [Field F] [Algebra K F]


variable {O : Place K F} {x y : F}

section
variable [PlaceTheory K] [IsCurve K F]

private theorem reduce6 (hx : Leading O 2 x) (hy : Leading O 3 y) :
    ∃ x', Leading O 2 x' ∧ Below O 5 (y^2 - x'^3) := by
  obtain ⟨c, hc, h⟩ := Leading.cancel (n := 5) (hy.pow 2) (hx.pow 3)
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 3 by decide)
  refine ⟨(algebraMap K F) t * x, hx.cmul (fun e => hc (by rw [e]; norm_num)), ?_⟩
  rwa [mul_pow, ← map_pow]

private theorem reduce5 (hx : Leading O 2 x) (hy : Leading O 3 y)
    (h : Below O 5 (y^2 - x^3)) :
    ∃ y', Leading O 3 y' ∧ Below O 4 (y'^2 - x^3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.mul hy)
  obtain ⟨t, rfl⟩ : ∃ t, c = 2*t := ⟨c/2, by field_simp⟩
  refine ⟨y - (algebraMap K F) t * x, hy.sub (hx.toBelow.cmul t) (by decide), ?_⟩
  rw [show (y - (algebraMap K F) t * x)^2 - x^3 =
    (y^2 - x^3 - (algebraMap K F) (2*t) * (x*y)) + (algebraMap K F) (t^2) * x^2 by simp [map_ofNat]; ring]
  exact hc.add ((hx.pow 2).toBelow.cmul _)

private theorem reduce4 (hx : Leading O 2 x) (h : Below O 4 (y^2 - x^3)) :
    ∃ x', Leading O 2 x' ∧ Below O 3 (y^2 - x'^3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.pow 2)
  obtain ⟨t, rfl⟩ : ∃ t, c = -3*t := ⟨-(c/3), by field_simp⟩
  refine ⟨x - (algebraMap K F) t, hx.shift t (by decide), ?_⟩
  rw [show y^2 - (x - (algebraMap K F) t)^3 =
    (y^2 - x^3 - (algebraMap K F) (-3*t) * x^2) - (algebraMap K F) (3*t^2)*x + (algebraMap K F) (t^3) by simp [map_ofNat]; ring]
  exact (hc.sub ((hx.toBelow.cmul _).mono (by decide))).add (.const _)

private theorem reduce3 (hy : Leading O 3 y) (h : Below O 3 (y^2 - x^3)) :
    ∃ y', Leading O 3 y' ∧ Below O 2 (y'^2 - x^3) := by
  obtain ⟨c, hc⟩ := h.cancel hy
  obtain ⟨t, rfl⟩ : ∃ t, c = 2*t := ⟨c/2, by field_simp⟩
  refine ⟨y - (algebraMap K F) t, hy.shift t (by decide), ?_⟩
  rw [show (y - (algebraMap K F) t)^2 - x^3 =
    (y^2 - x^3 - (algebraMap K F) (2*t) * y) + (algebraMap K F) (t^2) by simp [map_ofNat]; ring]
  exact hc.add (.const _)

end

private theorem of_singular {a b : K} (h : 4*a^3 + 27*b^2 = 0) :
    ∃ r, a = -3*r^2 ∧ b = 2*r^3 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-a/3) (show 0 < 2 by decide)
  obtain rfl : a = -3*r^2 := by rw [hr]; field_simp
  have e : b^2 = (2*r^3)^2 := by linear_combination h/27
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp e) with eq | eq
  · exact ⟨r, rfl, eq⟩
  · exact ⟨-r, by ring, by rw [eq]; ring⟩

private theorem simple_of_sq {t : F} (h : Leading O 2 (t^2)) : Leading O 1 t := by
  refine .of_pos ?_ ?_ (by decide)
  · have := h.ord
    rw [O.ord_pow] at this
    norm_num at this
    omega
  · intro P ne
    have := h.reg ne
    rw [Place.Reg, P.ord_pow] at this
    norm_num at this
    unfold Place.Reg
    omega

private theorem smooth (hx : Leading O 2 x) {a b : K}
    (e : y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b)
    (h1 : ∀ t, Below O 1 t → ∃ c, t = (algebraMap K F) c) :
    4*a^3 + 27*b^2 ≠ 0 := by
  intro h
  obtain ⟨r, rfl, rfl⟩ := of_singular h
  let t := y / (x - (algebraMap K F) r)
  have eq : t^2 = x - (algebraMap K F) (-2*r) := by
    rw [show t = _/_ by rfl, div_pow, e]
    apply (div_eq_iff (pow_ne_zero _ (hx.shift r (by decide)).ne)).mpr
    simp [map_ofNat]
    ring
  have ht : Leading O 1 t := simple_of_sq (by rw [eq]; exact hx.shift _ (by decide))
  obtain ⟨c, hc⟩ := h1 t ht.toBelow
  exact ht.nonconstant (by decide) ⟨c, hc.symm⟩

/-- Construct short Weierstrass coordinates by leading-term cancellation. -/
theorem exists_equation [PlaceTheory K] [IsCurve K F]
    (h1 : ∀ t, Below O 1 t → ∃ c, t = (algebraMap K F) c)
    (h2 : ∃ x, Leading O 2 x) (h3 : ∃ y, Leading O 3 y) :
    ∃ x y a b, Leading O 2 x ∧ Leading O 3 y ∧
      y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b ∧ 4*a^3 + 27*b^2 ≠ 0 := by
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hy⟩ := h3
  obtain ⟨x, hx, h⟩ := reduce6 hx hy
  obtain ⟨y, hy, h⟩ := reduce5 hx hy h
  obtain ⟨x, hx, h⟩ := reduce4 hx h
  obtain ⟨y, hy, h⟩ := reduce3 hy h
  obtain ⟨a, ha⟩ := h.cancel hx
  obtain ⟨b, hb⟩ := h1 _ ha
  have e : y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b := by rw [← hb]; ring
  exact ⟨x, y, a, b, hx, hy, e, smooth hx e h1⟩

end BLFour.LowGenus
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/LowGenus/Classification.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Classification in genus zero and one

Use weak RR and the pole filtration to characterize genus via possible
pole orders at a point. In genus zero we just need a function with a
simple pole. In genus one, this gives functions with double and triple
poles; we invoke `exists_equation` for the construction of a cubic chart.
Also prove the converses: such coordinates determine the genus.
-/

noncomputable section
namespace BLFour.LowGenus


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

variable {F : Type} [Field F] [Algebra K F]


variable [RiemannRochBounds K] [IsCurve K F] {O : Place K F}

open Finsupp (single)

private theorem lead_iff (n : ℕ) :
    (∃ x, Leading O (n+1) x) ↔
      ell (single O (n:ℤ)) < ell (single O (↑(n+1 : ℕ) : ℤ)) := by
  have eq : single O (n:ℤ) = single O (↑(n+1 : ℕ) : ℤ) - single O 1 := by
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add, add_sub_cancel_right]
  rw [eq, ell_jump_iff, Finsupp.single_eq_same]
  exact exists_congr fun x => ⟨fun h => ⟨below_iff.mp h.toBelow, h.ne, h.ord⟩,
    fun ⟨b, ne, ord⟩ => ⟨below_iff.mpr b, ne, ord⟩⟩

private theorem genus_le (g : ℕ) (h : ∀ n ≥ g, ∃ x, Leading O (n+1) x) : genus K F ≤ g := by
  have low (n : ℕ) (hn : g ≤ n) : n + 1 ≤ ell (single O (n:ℤ)) + g := by
    induction n, hn using Nat.le_induction with
    | base =>
      have pos : 0 < ell (single O (g:ℤ)) :=
        ell_pos_iff.mpr ⟨1, one_mem_space.mpr
          (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _)), one_ne_zero⟩
      omega
    | succ n hn ih =>
      have := (lead_iff n).mp (h n hn)
      omega
  obtain ⟨m, hm⟩ := rr_high (K := K) F
  specialize hm (single O (↑(g + m.toNat) : ℤ)) (by rw [deg_single]; omega)
  rw [deg_single] at hm
  have := low (g + m.toNat) (Nat.le_add_right ..)
  omega

theorem Leading.genus_zero {x : F} (h : Leading O 1 x) : genus K F = 0 := by
  refine Nat.eq_zero_of_le_zero (genus_le (O := O) 0 ?_)
  exact fun n _ => ⟨x^(n+1), by simpa using h.pow (n+1)⟩

theorem exists_line (hg : genus K F = 0) (O : Place K F) : ∃ x, Leading O 1 x := by
  rw [lead_iff]
  have := ell_genus_zero (D := single O 1) hg (by simp)
  simp at this ⊢
  omega

theorem CubicChart.leading_term (s : CubicChart O) {n : ℕ} (hn : n ≠ 1) :
    Leading O n (term 1 n s.x s.y) := by
  rw [term, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  have hdiv : 2 * (n / 2) + Nat.mod n 2 = n := Nat.div_add_mod n 2
  have hrem : Nat.mod n 2 < 2 := Nat.mod_lt n (by decide)
  split
  · simpa only [show n/2*2 = n by omega] using s.leading_x.pow (n/2)
  · simpa only [show (n-3)/2*2 + 3 = n by omega] using
      (s.leading_x.pow ((n-3)/2)).mul s.leading_y

theorem CubicChart.genus_one (s : CubicChart O) : genus K F = 1 := by
  have le : genus K F ≤ 1 := genus_le (O := O) 1 fun n hn => ⟨_, s.leading_term (by omega)⟩
  by_contra ne
  obtain ⟨x, hx⟩ := exists_line (by omega) O
  exact s.no_simple hx

private theorem no_simple_of_genus_one (hg : genus K F = 1) : ¬ ∃ x, Leading O 1 x := by
  rintro ⟨x, hx⟩
  have := hx.genus_zero; omega

private theorem lead_of_genus_one (hg : genus K F = 1) (n : ℕ) (hn : 0 < n) :
    ∃ x, Leading O (n+1) x := by
  have one : ell (single O 1) ≤ 1 := by
    have := no_simple_of_genus_one (O := O) hg
    rw [lead_iff] at this
    simpa using this
  have up := deficiency_mono (show single O 1 ≤ single O (n:ℤ) from
    (single_le_divisor (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _))).mpr
      (by rw [Finsupp.single_eq_same]; omega))
  have lo := rr_lower (single O (↑(n+1 : ℕ) : ℤ))
  simp only [deg_single] at up lo
  rw [lead_iff]
  omega

theorem exists_chart (hg : genus K F = 1) (O : Place K F) : Nonempty (CubicChart O) := by
  have h1 : ∀ t, Below O 1 t → ∃ c, t = (algebraMap K F) c := by
    intro t ht
    have drop := ht.drop (fun e => no_simple_of_genus_one hg ⟨t, e⟩)
    obtain ⟨c, rfl⟩ := constant_of_reg drop.reg_all
    exact ⟨c, rfl⟩
  obtain ⟨x, y, a, b, hx, hy, eq, sm⟩ := exists_equation h1
    (lead_of_genus_one hg 1 (by decide)) (lead_of_genus_one hg 2 (by decide))
  exact ⟨⟨a, b, sm, x, y, eq, hx.poles_eq, hy.poles_eq⟩⟩

/-- Provide the low-genus classification interface. -/
theorem classification : Classification K where
  line h O := by
    obtain ⟨x, hx⟩ := exists_line h O
    exact ⟨x, hx.poles_eq⟩
  cubic h O := by
    obtain ⟨s⟩ := exists_chart h O
    exact ⟨s.upgrade⟩

end BLFour.LowGenus
end
end

section
/- SPDX-License-Identifier: Apache-2.0 -/


/-! Explicit low-genus models without any extra place or Riemann-Roch axioms. -/

namespace BLFour
open scoped IntermediateField

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurve K F]

theorem rational_model (hg : genus K F = 0) :
    ∃ x : F, Transcendental K x ∧ K⟮x⟯ = ⊤ := by
  let : FunctionFieldTheory K := functionFieldTheory K
  obtain ⟨P⟩ := nonempty_place (K := K) F
  obtain ⟨x, hx⟩ := LowGenus.exists_line hg P
  have hn := hx.nonconstant (by decide)
  exact ⟨x, hn.transcendental, (fdeg_eq_one_iff hn).mp hx.degree⟩

theorem cubic_model (hg : genus K F = 1) :
    ∃ (x y : F) (a b : K), Transcendental K x ∧ Transcendental K y ∧
      4 * a^3 + 27 * b^2 ≠ 0 ∧
      y^2 = x^3 + algebraMap K F a * x + algebraMap K F b ∧
      K⟮x, y⟯ = ⊤ ∧ Module.finrank K⟮x⟯ F = 2 ∧ Module.finrank K⟮y⟯ F = 3 := by
  let : FunctionFieldTheory K := functionFieldTheory K
  obtain ⟨P⟩ := nonempty_place (K := K) F
  let : LowGenus.Classification K := LowGenus.classification
  obtain ⟨d⟩ := LowGenus.Classification.cubic hg P
  let s := d.toCubicChart
  exact ⟨s.x, s.y, s.a, s.b, (s.leading_x.nonconstant (by decide)).transcendental,
    (s.leading_y.nonconstant (by decide)).transcendental, s.smooth, s.equation,
    d.generate, s.leading_x.rank (by decide), s.leading_y.rank (by decide)⟩

end BLFour
end
