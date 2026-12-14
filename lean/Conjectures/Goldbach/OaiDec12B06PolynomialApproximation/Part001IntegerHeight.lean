import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Padics.PadicNumbers
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part006Energy
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Local
section

/-! # Subspace property and local test systems

Definitions for the Diophantine side of paper 6.

* `IntegerProduct`: formulation of a subspace property on integer vectors.
* `Tests`: weighted finite family of local rows.
* `Tests.Pulls`: filtered maps.
* `Tests.cost`: maximum total weight of a test basis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

/-- A subspace property on integer vectors. At each of ∞ and the finitely
many primes in S, take an independent system (a square matrix with linearly
independent rows). Then all nonzero integer vectors with small product of
values lie in a finite union of proper rational linear subspaces. To allow
coefficient fields of different types this definition is parametric in the
local normed fields A (at ∞), P p (at p) and subfields of allowable
coefficients E and D p respectively. -/
def IntegerProduct (S : Finset Nat.Primes) {A : Type} [NormedField A] [CharZero A]
    (E : IntermediateField ℚ A)
    {P : S → Type} [∀ p, NormedField (P p)] [∀ p, CharZero (P p)]
    (D : ∀ p, IntermediateField ℚ (P p)) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ (a : Matrix d d A) (b : ∀ p, Matrix d d (P p)),
  LinearIndependent A a.row → (∀ p, LinearIndependent (P p) (b p).row) →
  (∀ i j, a i j ∈ E) → (∀ p i j, b p i j ∈ D p) →
  ∀ ε : ℝ, 0 < ε →
    ∃ W : Finset (Submodule ℚ (d → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
      (∏ i, ‖a.mulVec (fun j => x j) i‖) *
        (∏ p : S, ∏ i, ‖(b p).mulVec (fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
      ∃ w ∈ W, (fun j => (x j : ℚ)) ∈ w

/-- A finite family of weighted rows over an extension L of K, evaluated
on the K-space V. A row means a K-linear map V → L; equivalently a
linear form on V after scalar extension to L. -/
structure Tests (K L V : Type) [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] where
  ι : Type
  [finite : Finite ι]
  row : ι → V →ₗ[K] L
  wt : ι → ℝ

instance fieldbpi6p0 : OAI.piProjectionType (@Tests.finite) := @Tests.finite

namespace Tests

open Module

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The rows span the space of L-valued linear forms. -/
def Spans (A : Tests K L V) : Prop :=
  Submodule.span L (Set.range A.row) = ⊤

/-- This agrees with asking that all coefficients of all rows (in any
K-basis of V) belong to E. -/
def DefinedOver (A : Tests K L V) (E : IntermediateField K L) : Prop :=
  ∀ j x, A.row j x ∈ E

abbrev comp (B : Tests K L W) (f : V →ₗ[K] W) : Tests K L V where
  ι := B.ι
  row j := (B.row j).comp f
  wt := B.wt

abbrev restrict (A : Tests K L V) (U : Submodule K V) : Tests K L U :=
  A.comp U.subtype

abbrev sub (A : Tests K L V) {J : Type} [Finite J] (f : J → A.ι) : Tests K L V where
  ι := J
  row j := A.row (f j)
  wt j := A.wt (f j)

abbrev append (A B : Tests K L V) : Tests K L V where
  ι := A.ι ⊕ B.ι
  row := Sum.elim A.row B.row
  wt := Sum.elim A.wt B.wt

def flag (A : Tests K L V) (s : ℝ) : Submodule L (V →ₗ[K] L) :=
  Submodule.span L {φ | ∃ i, s ≤ A.wt i ∧ A.row i = φ}

/-- A filtered map: every row of B pulls back to a linear combination of
rows of A of at least the same weight. -/
def Pulls (A : Tests K L V) (B : Tests K L W) (f : V →ₗ[K] W) : Prop :=
  ∀ j, (B.row j).comp f ∈ A.flag (B.wt j)

/-- That rows selected from the list form a basis. -/
def IsBasis (A : Tests K L V) {J : Type} [Finite J] (r : J → A.ι) : Prop :=
  (A.sub r).Spans ∧ LinearIndependent L (A.row ∘ r)

/-- Local determinant weight: maximum total weight of a basis. -/
def cost (A : Tests K L V) : ℝ :=
  sSup {b | ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r ∧ ∑ i, A.wt (r i) = b}

/-- Local maximum at time t. We scale via exp rather than exp₂;
correspondingly our height costs will also use natural logs.
Including 0 ensures the correct result in case there are no rows. -/
def mag [Norm L] (A : Tests K L V) (t : ℝ) (x : V) : ℝ :=
  sSup (insert 0 (Set.range fun j => Real.exp (A.wt j * t) * ‖A.row j x‖))

/-! ## Matrix input -/

variable {J d : Type} [Finite J]

/-- A family on coordinate space given by a matrix and a list of weights
on its rows. -/
abbrev ofMatrix (K : Type) [Field K] [Algebra K L] [Finite d]
    (M : Matrix J d L) (a : J → ℝ) : Tests K L (d → K) where
  ι := J
  row j := (Pi.basisFun K d).constr L (M j)
  wt := a

/-- The matrix of coefficients. -/
def matrix [Finite d] (A : Tests K L (d → K)) : Matrix A.ι d L :=
  Matrix.of fun j => ((Pi.basisFun K d).constr L).symm (A.row j)

lemma ofMatrix_apply [Fintype d] (M : Matrix J d L) (a : J → ℝ) (j : J)
    (x : d → K) :
    (ofMatrix K M a).row j x = M.mulVec (fun i => algebraMap K L (x i)) j := by
  change ((Pi.basisFun K d).constr L (M j)) x = ∑ i, _
  simp [Basis.constr_apply_fintype, Algebra.smul_def, mul_comm]

lemma matrix_mulVec [Fintype d] (A : Tests K L (d → K)) (j : A.ι)
    (x : d → K) :
    A.matrix.mulVec (fun i => algebraMap K L (x i)) j = A.row j x := by
  rw [← ofMatrix_apply A.matrix A.wt j x]
  exact DFunLike.congr_fun (((Pi.basisFun K d).constr L).apply_symm_apply (A.row j)) x

variable (K)

lemma ofMatrix_li_iff [Finite d] (M : Matrix J d L) (a : J → ℝ) :
    LinearIndependent L (ofMatrix K M a).row ↔ LinearIndependent L M.row := by
  let e := (Pi.basisFun K d).constr (M' := L) L
  exact ⟨LinearIndependent.of_comp e.toLinearMap, fun h => h.map' e.toLinearMap e.ker⟩

lemma ofMatrix_spans [Finite d] {M : Matrix d d L}
    (h : LinearIndependent L M.row) (a : d → ℝ) :
    (ofMatrix K M a).Spans := by
  let := Fintype.ofFinite d
  let e := (Pi.basisFun K d).constr (M' := L) L
  change Submodule.span L (Set.range (e.toLinearMap ∘ M.row)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, h.span_eq_top_of_card_eq_finrank'
    (finrank_fintype_fun_eq_card L).symm, Submodule.map_top]
  exact e.range

/-- The standard coordinate rows (weight zero). -/
abbrev coords (L d : Type) [Field L] [Algebra K L] [Finite d] :
    Tests K L (d → K) where
  ι := d
  row i := (Algebra.linearMap K L).comp (LinearMap.proj i)
  wt _ := 0

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Marks
section

/-! # Marked places

Finite sets of marked places containing all infinite places, for paper 6.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open OAI.NumberTheory.Transcendence.Arith NumberField

/-- A finite set of places containing all infinite ones. -/
structure Marks (K : Type) [Field K] [NumberField K] where
  finite : Finset (FinPlace K)

namespace Marks

variable {K : Type} [Field K] [NumberField K]
variable (S : Marks K)

instance : Membership (Place K) (Marks K) :=
  ⟨fun S v => match v with
   | .inf _ => True
   | .fin p => p ∈ S.finite⟩

@[simp] lemma mem_inf (v : InfinitePlace K) : Place.inf v ∈ S := trivial
@[simp] lemma mem_fin (p : FinPlace K) : Place.fin p ∈ S ↔ p ∈ S.finite := Iff.rfl

lemma mem_of_isInf {v : Place K} (h : v.IsInf) : v ∈ S := by
  cases v
  · simp
  · simp at h

instance : CoeSort (Marks K) (Type 0) := ⟨fun S => {v : Place K // v ∈ S}⟩

abbrev inf (v : InfinitePlace K) : S := ⟨Place.inf v, trivial⟩
abbrev fin (p : S.finite) : S := ⟨Place.fin p.val, p.prop⟩

@[simp] lemma inf_val (v : InfinitePlace K) : (S.inf v).val = Place.inf v := rfl
@[simp] lemma fin_val (p : S.finite) : (S.fin p).val = Place.fin p.val := rfl

/-- Define a dependent or ordinary function on marked places by
giving its infinite and finite components. -/
def elim {motive : S → Sort*}
    (arch : ∀ v, motive (S.inf v)) (nonarch : ∀ p, motive (S.fin p)) :
    (x : S) → motive x
  | ⟨.inf v, _⟩ => arch v
  | ⟨.fin p, hp⟩ => nonarch ⟨p,hp⟩

@[simp] lemma elim_inf {motive : S → Sort*}
    (a : ∀ v, motive (S.inf v)) (b : ∀ p, motive (S.fin p)) (v) :
    S.elim (motive := motive) a b (S.inf v) = a v := rfl

@[simp] lemma elim_fin {motive : S → Sort*}
    (a : ∀ v, motive (S.inf v)) (b : ∀ p, motive (S.fin p)) (p) :
    S.elim (motive := motive) a b (S.fin p) = b p := rfl

def equiv : InfinitePlace K ⊕ S.finite ≃ S where
  toFun := Sum.elim S.inf S.fin
  invFun := S.elim Sum.inl Sum.inr
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_|_, _⟩ <;> rfl

instance : Fintype S := Fintype.ofEquiv _ S.equiv

lemma sum {A : Type*} [AddCommMonoid A] (f : S → A) :
    (∑ v : S, f v) =
      (∑ v, f (S.inf v)) + ∑ p, f (S.fin p) := by
  rw [← Equiv.sum_comp S.equiv f, Fintype.sum_sum_type]
  rfl

lemma prod {A : Type*} [CommMonoid A] (f : S → A) :
    (∏ v : S, f v) =
      (∏ v, f (S.inf v)) * ∏ p, f (S.fin p) := by
  rw [← Equiv.prod_comp S.equiv f, Fintype.prod_sum_type]
  rfl

lemma finite_set : Set.Finite {v : Place K | v ∈ S} := by
  exact Set.finite_coe_iff.mp (inferInstanceAs (Finite S))

end Marks

/-! ## Ordinary height and joint property -/

variable {K : Type} [Field K] [NumberField K]

def supNormAt {d : Type} (v : Place K) (x : d → K) : ℝ :=
  ⨆ i, v.abv (x i)

/-- Absolute logarithmic projective height. The uses here are with
finite d. Natural logs throughout; divide by log 2 for heights in bits. -/
def projHt {d : Type} (x : d → K) : ℝ :=
  ∑ᶠ v : Place K, v.weight * Real.log (supNormAt v x)

/-- The coefficient fields at the marked places. -/
abbrev LocalCoeff (S : Marks K) :=
  ∀ v : S, IntermediateField K v.val.Completion

/-- Normalized product tested by the subspace property. -/
def testProduct {S : Marks K} {d : Type} [Fintype d]
    (M : ∀ v : S, Matrix d d v.val.Completion) (x : d → K) : ℝ :=
  ∏ v : S, ∏ i, (‖(M v).mulVec (fun j => algebraMap K _ (x j)) i‖ /
    supNormAt v.val x) ^ v.val.weight

/-- Joint subspace property (paper 6 def:joint). -/
def JointSubspace (S : Marks K) (E : LocalCoeff S) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ (M : ∀ v : S, Matrix d d v.val.Completion),
  (∀ v : S, LinearIndependent v.val.Completion (M v).row) → (∀ v i j, M v i j ∈ E v) →
  ∀ ε : ℝ, 0 < ε →
    ∃ U : Finset (Submodule K (d → K)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → K, x ≠ 0 →
        testProduct M x < Real.exp ((-(Fintype.card d + ε)) * projHt x) →
        ∃ W ∈ U, x ∈ W

/-- Escape from proper subspaces along a given filter. The nonzero
condition is kept separate. -/
def Escapes (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    {X : Type} (x : X → V) (l : Filter X) : Prop :=
  ∀ W : Submodule K V, W ≠ ⊤ → ∀ᶠ i in l, x i ∉ W

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Box
section

/-! # Determinant polygons and integral boxes

Shared definitions and proof-independent statements for paper 6
(cor:boxes and cor:critical). The two main claims in this file are
`IntegralBoxTheorem` and `CriticalBoxTheorem`.

We phrase power-exponent conclusions with arbitrary real losses, and
perturbations with inclusions (all bounds tightened or loosened by the
common power); in particular, the formulation handles factor-by-factor
`H^{o(1)}` perturbations.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open Filter Module

/-! ## Determinant polygon conventions

Rather than specifying a polygon as a subset of the plane we specify
its slopes. We give the characterization of lower convex envelope
by nondecreasing slopes, domination by the data points, and attainment
at vertices. We will also prove this implies maximality of the polygon
among all nondecreasing slopes satisfying the domination property.

Quantities indexed by slope index are numbered from 0. -/

def IsVertex (n : ℕ) (γ : ℕ → ℝ) (g : ℕ) : Prop :=
  g ≤ n ∧ (g = 0 ∨ g = n ∨ γ (g - 1) < γ g)

def numSlopesLE (n : ℕ) (γ : ℕ → ℝ) (s : ℝ) : ℕ :=
  ((Finset.range n).filter (γ · ≤ s)).card

section
variable {K d : Type} [Field K] [Fintype d]

def ordinate (γ : ℕ → ℝ) (g : ℕ) : ℝ := ∑ i ∈ Finset.range g, γ i

structure IsLowerPolygon (c : Submodule K (d → K) → ℝ) (γ : ℕ → ℝ) : Prop where
  mono : MonotoneOn γ (Set.Iio (Fintype.card d))
  le (W : Submodule K (d → K)) : ordinate γ (finrank K W) ≤ c W
  attains {g : ℕ} : IsVertex (Fintype.card d) γ g →
    ∃ W : Submodule K (d → K), finrank K W = g ∧ c W = ordinate γ g

def score (c : Submodule K (d → K) → ℝ) (s : ℝ) (W : Submodule K (d → K)) : ℝ :=
  s * finrank K W - c W

/-- Assertion that W is the largest maximizing space. -/
structure IsLargest (c : Submodule K (d → K) → ℝ) (s : ℝ)
    (W : Submodule K (d → K)) : Prop where
  le (U) : score c s U ≤ score c s W
  greatest {U} : score c s U = score c s W → U ≤ W

/-- Result about maximizing spaces. -/
structure HasFace (c : Submodule K (d → K) → ℝ) (γ : ℕ → ℝ)
    (s : ℝ) (W : Submodule K (d → K)) : Prop extends IsLargest c s W where
  score_eq : score c s W = ∑ i ∈ Finset.range (Fintype.card d), max (s - γ i) 0
  dim_eq : finrank K W = numSlopesLE (Fintype.card d) γ s
end

/-! ## Box conclusions -/

section

variable {X : Type}

/-- A robust count exponent: the lower and upper estimates with each
loss ε hold still with an arbitrary set sandwiched between tightening
and loosening all marked bounds by a certain power δ. -/
def HasCount (box : ℝ → ℝ → Set X) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ H : ℝ in atTop, ∀ T : Set X, box H (-δ) ⊆ T → T ⊆ box H δ →
      T.Finite ∧ H ^ (a - ε) ≤ (T.ncard : ℝ) ∧ (T.ncard : ℝ) ≤ H ^ (a + ε)

variable {K d : Type} [Field K] [Fintype d]

/-- Box results for a given s. Here `box H s e` is a set of lattice
points, with dilation parameter (at infinity) s and relaxation e at
all marked places, i.e. multiplying all marked bounds by `H^e`. -/
structure HasBoxFace (ι : X → d → K) (box : ℝ → ℝ → ℝ → Set X)
    (D : ℝ) (c : Submodule K (d → K) → ℝ) (γ : ℕ → ℝ)
    (s : ℝ) (W : Submodule K (d → K)) : Prop extends HasFace c γ s W where
  count : HasCount (fun H => box H s) (D * score c s W)
  upper : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
    Submodule.span K (ι '' box H s δ) ≤ W
  lower (r : ℝ) (h : ∀ i < Fintype.card d, γ i ≤ s → γ i < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      W ≤ Submodule.span K (ι '' box H r (-δ))

/-- Box minima have the specified exponents. We state this directly
in terms of rank (the defining condition on a successive minimum):
at target exponent ± ε we have passed the threshold in the
respective directions, even allowing independent row-bound
perturbations by an appropriately small power.

Explicitly, when measured from a baseline dilation parameter s, to
dilate the infinity bounds by `H^{γ i - s + ε}` means changing
the parameter to γ i + ε. By `past`, the resulting lattice points
include i+1 independent ones, and with −ε in place of +ε they include
no such list. Thus the (i+1)st successive minimum (infimum of dilation
factors giving that rank) is `H^{γ i - s + o(1)}`. -/
structure HasBoxMinima (ι : X → d → K) (box : ℝ → ℝ → ℝ → Set X)
    (γ : ℕ → ℝ) : Prop where
  past (i : ℕ) (hi : i < Fintype.card d) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      i < finrank K (Submodule.span K (ι '' box H (γ i + ε) (-δ))) ∧
      finrank K (Submodule.span K (ι '' box H (γ i - ε) δ)) ≤ i

end

/-! ## Integral boxes (cor:boxes) -/

scoped instance boxFactPrime (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

/-- Integral weighted-box data at the given primes and infinity. -/
structure BoxData (S : Finset Nat.Primes) (d : Type) where
  real : Tests ℚ ℝ (d → ℚ)
  padic : ∀ p : S, Tests ℚ ℚ_[p.1] (d → ℚ)

namespace BoxData

variable {S : Finset Nat.Primes} {d : Type}

def cast (x : d → ℤ) : d → ℚ := fun i => x i

variable [Fintype d]

/-- Integral vectors in the weighted box, using dilation parameter s at
infinity in place of s=1, and relaxation e at all places. -/
def box (B : BoxData S d) (H s e : ℝ) : Set (d → ℤ) :=
  {x | ‖x‖ ≤ H ^ (s + e) ∧
    (∀ j, ‖B.real.row j (cast x)‖ ≤ H ^ (s - B.real.wt j + e)) ∧
    ∀ p j, ‖(B.padic p).row j (cast x)‖ ≤ H ^ (-(B.padic p).wt j + e)}

/-- Unperturbed. -/
def points (B : BoxData S d) (H s : ℝ) : Set (d → ℤ) := B.box H s 0

def cost (B : BoxData S d) (W : Submodule ℚ (d → ℚ)) : ℝ :=
  ((B.real.append (Tests.coords ℚ ℝ d)).restrict W).cost +
    ∑ p : S, (((B.padic p).append (Tests.coords ℚ _ d)).restrict W).cost

def DefinedOver (B : BoxData S d) (E : IntermediateField ℚ ℝ)
    (D : ∀ p : S, IntermediateField ℚ ℚ_[p.1]) : Prop :=
  B.real.DefinedOver E ∧ ∀ p, (B.padic p).DefinedOver (D p)

structure Conclusions (B : BoxData S d) : Prop where
  polygon : ∃ γ, IsLowerPolygon B.cost γ ∧
    (∀ s, ∃ W, HasBoxFace cast B.box 1 B.cost γ s W) ∧
    HasBoxMinima cast B.box γ
  only_zero (s : ℝ) : (∀ W : Submodule ℚ (d → ℚ), W ≠ ⊥ → s * finrank ℚ W < B.cost W) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, B.box H s δ = {0}

end BoxData

/-- Weighted integral boxes. Use s=1 for cor:boxes. Rank here is stated
over ℚ (equivalently real rank for rational vectors). No sign condition
on weights is necessary. As hypothesis we use the equivalent integer
form of the joint subspace property over ℚ. -/
def IntegralBoxTheorem : Prop :=
  ∀ {S : Finset Nat.Primes} {E : IntermediateField ℚ ℝ}
    {D : ∀ p : S, IntermediateField ℚ ℚ_[p.1]},
    IntegerProduct S E D →
    ∀ {d : Type} [Fintype d] {B : BoxData S d}, B.DefinedOver E D → B.Conclusions

/-! ## Common-rate version (cor:critical) -/

def Tests.rank {K L V : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] (A : Tests K L V) : ℕ :=
  finrank L (Submodule.span L (Set.range A.row))

namespace BoxData

variable {S : Finset Nat.Primes} {d : Type} [Fintype d]

def Uniform (B : BoxData S d) (u : ℝ) : Prop :=
  (∀ j, B.real.wt j = u) ∧ ∀ p j, (B.padic p).wt j = u

def rank (B : BoxData S d) (W : Submodule ℚ (d → ℚ)) : ℕ :=
  (B.real.restrict W).rank + ∑ p : S, ((B.padic p).restrict W).rank

structure Critical (B : BoxData S d) (u : ℝ) : Prop where
  count : ∃ W : Submodule ℚ (d → ℚ),
    IsLargest (fun U => u * B.rank U) 1 W ∧
    HasCount (fun H => B.box H 1) (finrank ℚ W - u * B.rank W)
  below : (∃ W, u * B.rank W < finrank ℚ W) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, ∃ x ∈ B.box H 1 (-δ), x ≠ 0
  above : (∀ W : Submodule ℚ (d → ℚ), W ≠ ⊥ → (finrank ℚ W : ℝ) < u * B.rank W) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, B.box H 1 δ = {0}

end BoxData

/-- The common-rate box law (cor:critical). The two sides of the
threshold are given here directly by comparing dimension to cost,
rather than taking a maximum of ratios: as ranks are finite-valued,
these are exactly the strict inequalities on u in the paper, including
its infinity convention when a denominator vanishes. -/
def CriticalBoxTheorem : Prop :=
  ∀ {S : Finset Nat.Primes} {E : IntermediateField ℚ ℝ}
    {D : ∀ p : S, IntermediateField ℚ ℚ_[p.1]},
    IntegerProduct S E D →
    ∀ {d : Type} [Fintype d] {B : BoxData S d}, B.DefinedOver E D →
    ∀ {u : ℝ}, 0 < u → B.Uniform u → B.Critical u

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Global
section

/-! # Adelic systems of tests and the polygon theorem

Shared definitions and proof-independent statements for paper 6
(thm:polygon and prop:adelic-count). For the polygon and counting
conventions see `Geometry.Box`. In particular, all minima and slope
indices start at **zero**.

We use natural logs and scale weights via exp. Dividing our logarithmic
heights, logarithmic minima **and time t** by log 2 gives the paper's
symbol exactly; slopes and limits are unaffected.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Module
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K]

/-- A system of local weighted tests, spanning at each marked place. -/
structure TestSystem (S : Marks K) (d : Type) where
  test : ∀ v : S, Tests K v.val.Completion (d → K)
  spans : ∀ v, (test v).Spans

namespace TestSystem

variable {S : Marks K} {d : Type} (A : TestSystem S d)

def DefinedOver (E : LocalCoeff S) : Prop :=
  ∀ v, (A.test v).DefinedOver (E v)

/-- Determinant cost of an arbitrary K-subspace. -/
def cost (W : Submodule K (d → K)) : ℝ :=
  ∑ v : S, v.val.weight * ((A.test v).restrict W).cost

/-- Local norm: the moving max on S, ordinary max elsewhere. -/
def mag (t : ℝ) (v : Place K) (x : d → K) : ℝ :=
  if h : v ∈ S then (A.test ⟨v,h⟩).mag t x else supNormAt v x

/-- Cost (moving height) of a line. -/
def ht (t : ℝ) (x : d → K) : ℝ :=
  ∑ᶠ v : Place K, v.weight * Real.log (A.mag t v x)

/-- Space spanned by vectors of line cost ≤ r. -/
def low (t r : ℝ) : Submodule K (d → K) :=
  Submodule.span K {x | A.ht t x ≤ r}

/-- (i+1)st log minimum. -/
def minimum (t : ℝ) (i : ℕ) : ℝ :=
  sInf {r | i < finrank K (A.low t r)}

variable [Fintype d]

/-- Basis realizing the minima, in order. -/
def Realizes (t : ℝ) (b : Basis (Fin (Fintype.card d)) K (d → K)) : Prop :=
  ∀ i, A.ht t (b i) = A.minimum t i.val

def HasLimits (γ : ℕ → ℝ) : Prop :=
  ∀ i < Fintype.card d,
    Tendsto (fun t => A.minimum t i / t) atTop (𝓝 (γ i))

def Converges : Prop := ∃ γ, A.HasLimits γ

/-- Generic bound for escaping sequences. The liminf conclusion
is given by the equivalent eventual inequalities. -/
def Generic : Prop :=
  ∀ (t : ℕ → ℝ), Tendsto t atTop atTop →
    ∀ x : ℕ → d → K, (∀ᶠ n in atTop, x n ≠ 0) → Escapes K x atTop →
      ∀ s < A.cost ⊤ / Fintype.card d,
        ∀ᶠ n in atTop, s ≤ A.ht (t n) (x n) / t n

/-- Polygon and vertex conclusions for a system. -/
structure PolygonConclusions (γ : ℕ → ℝ) : Prop extends IsLowerPolygon A.cost γ where
  vertex {g} : IsVertex (Fintype.card d) γ g →
    ∃ W : Submodule K (d → K), finrank K W = g ∧ A.cost W = ordinate γ g ∧
      (∀ U : Submodule K (d → K), finrank K U = g →
        A.cost U = ordinate γ g → U = W) ∧
      ∀ᶠ t in atTop, ∀ b, A.Realizes t b →
        Submodule.span K (b '' {i | i.val < g}) = W

/-- The set of lattice points in the box. Here H = exp t.
In terms of the paper's symbol, `box H s 0` =
Λ ∩ exp(st) B, and `box H s e` adds a factor exp(et)
in all marked row bounds. -/
def box (H s e : ℝ) : Set (d → K) :=
  {x | ∀ v, A.mag (Real.log H) v x ≤
    if v.IsInf then H ^ (s + e) else if v ∈ S then H ^ e else 1}

/-- Stable low span (indeed independent of time once in the
interior of the gap). -/
structure StableHull (s : ℝ) (W : Submodule K (d → K)) : Prop where
  upper : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop, A.low t ((s + ε) * t) ≤ W
  lower (s' : ℝ) : s < s' → ∀ᶠ t in atTop, W ≤ A.low t (s' * t)

/-- Face conclusions. `StableHull.upper` in particular gives containment
for lines of cost up to st+o(t). The linear margin here handles rowwise
`H^{o(1)}` perturbations since even relaxing all row bounds by `H^c`
can only reduce costs by `c*t` times the fixed sum of marked local weights
(place weights v.weight). -/
structure FaceConclusions (γ : ℕ → ℝ) (s : ℝ)
    (W : Submodule K (d → K)) : Prop where
  boxFace : HasBoxFace id A.box (finrank ℚ K) A.cost γ s W
  stable : A.StableHull s W

end TestSystem

def AllGeneric {S : Marks K} (E : LocalCoeff S) : Prop :=
  ∀ (d : Type) [Fintype d] (A : TestSystem S d), A.DefinedOver E → A.Generic

def AllConverge {S : Marks K} (E : LocalCoeff S) : Prop :=
  ∀ (d : Type) [Fintype d] (A : TestSystem S d), A.DefinedOver E → A.Converges

/-- thm:polygon. Includes that minima are actually attained in order,
for clarity. -/
structure PolygonTheorem : Prop where
  equivs {K : Type} [Field K] [NumberField K] {S : Marks K} (E : LocalCoeff S) :
    (JointSubspace S E ↔ AllGeneric E) ∧ (AllGeneric E ↔ AllConverge E)
  individual {K : Type} [Field K] [NumberField K] {S : Marks K}
    {d : Type} [Fintype d] (A : TestSystem S d) (γ) :
    A.HasLimits γ → A.PolygonConclusions γ
  realizes {K : Type} [Field K] [NumberField K] {S : Marks K}
    {d : Type} [Fintype d] (A : TestSystem S d) (t : ℝ) :
    ∃ b, A.Realizes t b
  attained {K : Type} [Field K] [NumberField K] {S : Marks K}
    {d : Type} [Fintype d] (A : TestSystem S d) (t : ℝ) (i : ℕ) (hi : i < Fintype.card d) :
    IsLeast {r | i < finrank K (A.low t r)} (A.minimum t i)

/-- prop:adelic-count. -/
def AdelicBoxTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {S : Marks K} {E : LocalCoeff S},
  JointSubspace S E →
  ∀ {d : Type} [Fintype d] (A : TestSystem S d), A.DefinedOver E →
    ∃ γ, A.HasLimits γ ∧ A.PolygonConclusions γ ∧
      (∀ s, ∃ W, A.FaceConclusions γ s W) ∧
      HasBoxMinima id A.box γ

/-! ## Square systems for the proof -/

/-- Special case where at every marked place the family of rows is a basis,
indexed by the same type as the coordinates. -/
structure BasisSystem (S : Marks K) (d : Type) where
  matrix : ∀ v : S, Matrix d d v.val.Completion
  wt : S → d → ℝ
  li : ∀ v : S, LinearIndependent v.val.Completion (matrix v).row

abbrev BasisSystem.toTest {S : Marks K} {d : Type} [Finite d]
    (B : BasisSystem S d) : TestSystem S d where
  test v := Tests.ofMatrix K (B.matrix v) (B.wt v)
  spans v := Tests.ofMatrix_spans K (B.li v) _

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
section

/-! # Geometry assembly interface

Assembly interface for results needed upstream in the proof of the
curve-period subspace theorem (e.g. for the reduction to hyperplanes).
Along with this go the local and height APIs (direct imports).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Module
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type}

namespace TestSystem

def Pulls {e : Type} (A : TestSystem S d) (B : TestSystem S e)
    (f : (d → K) →ₗ[K] (e → K)) : Prop :=
  ∀ v, (A.test v).Pulls (B.test v) f

variable [Fintype d]

/-- Minimizing basis, sorted by the equivalence e. -/
def Minimizes (A : TestSystem S d) (t : ℝ) (e : d ≃ Fin (Fintype.card d))
    (b : Basis d K (d → K)) : Prop :=
  ∀ i, A.ht t (b i) = A.minimum t (e i).val

/-- Attainment of a limiting vector along a sequence t tending to infinity. -/
structure Profile (A : TestSystem S d) (t : ℕ → ℝ) (α : ℕ → ℝ) : Prop where
  times : Tendsto t atTop atTop
  tendsto (i : ℕ) : i < Fintype.card d →
    Tendsto (fun n => A.minimum (t n) i / t n) atTop (𝓝 (α i))
  mono : MonotoneOn α (Set.Iio (Fintype.card d))
  sum : ordinate α (Fintype.card d) = A.cost ⊤

end TestSystem

/-! ## Exterior powers -/

section
variable {L : Type} [Field L]

def basisMat (b : Basis d L (d → L)) : Matrix d d L :=
  Matrix.of (fun i j => b j i)

lemma basisMat_col (b : Basis d L (d → L)) : (basisMat b).col = b := rfl

variable [Fintype d]

lemma basisMat_unit [DecidableEq d] (b : Basis d L (d → L)) : IsUnit (basisMat b) :=
  Matrix.linearIndependent_cols_iff_isUnit.mp b.linearIndependent

lemma compound_basisMat_li (k : ℕ) (b : Basis d L (d → L)) :
    LinearIndependent L ((basisMat b).compound k).col := by
  classical
  exact Matrix.linearIndependent_cols_iff_isUnit.mpr
    (Matrix.compound_isUnit k (basisMat_unit b))

def compoundBasis (k : ℕ) (b : Basis d L (d → L)) :
    Basis (Set.powersetCard d k) L (Set.powersetCard d k → L) :=
  Basis.mk (compound_basisMat_li k b)
    ((compound_basisMat_li k b).span_eq_top_of_card_eq_finrank'
      (finrank_fintype_fun_eq_card L).symm).ge

lemma compoundBasis_apply (k : ℕ) (b : Basis d L (d → L)) (I : Set.powersetCard d k) :
    compoundBasis k b I = ((basisMat b).compound k).col I := by
  simp [compoundBasis]

lemma basisMat_compoundBasis (k : ℕ) (b : Basis d L (d → L)) :
    basisMat (compoundBasis k b) = (basisMat b).compound k := by
  ext i j
  exact congrFun (compoundBasis_apply k b j) i
end

namespace BasisSystem
variable [Fintype d]

lemma unit [DecidableEq d] (B : BasisSystem S d) (v) : IsUnit (B.matrix v) :=
  Matrix.linearIndependent_rows_iff_isUnit.mp (B.li v)

def compound (B : BasisSystem S d) (k : ℕ) : BasisSystem S (Set.powersetCard d k) where
  matrix v := (B.matrix v).compound k
  wt v I := ∑ i ∈ I.val, B.wt v i
  li v := by
    classical
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr
      (Matrix.compound_isUnit k (B.unit v))

lemma matrix_compound (B : BasisSystem S d) (k : ℕ) (v) :
    (B.compound k).matrix v = (B.matrix v).compound k := rfl

lemma wt_compound (B : BasisSystem S d) (k : ℕ) (v) (I) :
    (B.compound k).wt v I = ∑ i ∈ I.val, B.wt v i := rfl

/-- Height estimates for compound coordinates with respect to a
minimizing basis. The constant C can be chosen independent of the time
parameter and basis. -/
structure WedgeBounds (B : BasisSystem S d) (k : ℕ) (C : ℝ) (t : ℝ)
    (e : d ≃ Fin (Fintype.card d)) (b : Basis d K (d → K)) : Prop where
  upper (I : Set.powersetCard d k) :
    (B.compound k).toTest.ht t (compoundBasis k b I) ≤
      (∑ i ∈ I.val, B.toTest.minimum t (e i).val) + C
  lower (I : Set.powersetCard d k) (x) (hx : (compoundBasis k b).repr x I ≠ 0) :
    (∑ i ∈ I.val, B.toTest.minimum t (e i).val) - C ≤
       (B.compound k).toTest.ht t x

end BasisSystem

/-! ## Assembly interface -/

class GeometryResults : Prop where
  polygon : PolygonTheorem
  stableHull {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      (h : A.Converges) (s : ℝ) :
    ∃ U, IsLargest A.cost s U ∧ A.StableHull s U
  retract {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] {e : Type} [Fintype e] {A : TestSystem S d} {B : TestSystem S e}
      (h : B.Converges)
      (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
      (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.Converges
  semistable {K : Type} [Field K] [NumberField K] {S : Marks K} (E : LocalCoeff S) (h : ¬ JointSubspace S E) :
    ∃ (d : Type) (_ : Fintype d) (B : BasisSystem S d)
      (t : ℕ → ℝ) (x : ℕ → d → K) (s₀ s : ℝ),
      B.toTest.DefinedOver E ∧ s₀ < s ∧
      (∀ U : Submodule K (d → K), s * (finrank K U : ℝ) ≤ B.toTest.cost U) ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n, x n ≠ 0) ∧ (∀ n, B.toTest.ht (t n) (x n) ≤ s₀ * t n)
  minimum_mono {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d) (t : ℝ) :
    MonotoneOn (A.minimum t) (Set.Iio (Fintype.card d))
  shortest {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      (t : ℝ) {x} (hx : x ≠ 0) :
    A.minimum t 0 ≤ A.ht t x
  minimizing {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      (t : ℝ) (e : d ≃ Fin (Fintype.card d)) :
    ∃ b, A.Minimizes t e b
  minsum {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |ordinate (A.minimum t) (Fintype.card d) - A.cost ⊤ * t| ≤ C
  representative {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d) :
    ∃ C : ℝ, ∀ (t : ℝ) (x : d → K), x ≠ 0 →
      ∃ c : K, c ≠ 0 ∧
        (∀ v : Place K, v.IsInf → A.mag t v (c • x) ≤ Real.exp (A.ht t x + C)) ∧
        (∀ v : Place K, ¬ v.IsInf → A.mag t v (c • x) ≤ 1)
  profile {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α, A.Profile (t ∘ φ) α
  divergence {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      (h : ¬ A.Converges) :
    ∃ (t u : ℕ → ℝ) (α β : ℕ → ℝ) (k : ℕ),
      A.Profile t α ∧ A.Profile u β ∧
      0 < k ∧ k < Fintype.card d ∧ α (k - 1) < α k ∧ ordinate α k < ordinate β k
  wedge {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (B : BasisSystem S d)
      (k : ℕ) :
    ∃ C, ∀ t : ℝ, 0 ≤ t → ∀ e b, B.toTest.Minimizes t e b → B.WedgeBounds k C t e b
  wedge_min {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (B : BasisSystem S d)
      (k : ℕ) (hk : k ≤ Fintype.card d) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |(B.compound k).toTest.minimum t 0 - ordinate (B.toTest.minimum t) k| ≤ C

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.IntegerHeight
section

/-!
# The ordinary projective height

Dictionary between Sharp, Mathlib height, and normalized-place API.
Also precise estimates for integer vectors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Real

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} (v : Place K)

lemma supNormAt_eq (x : d → K) : supNormAt v x = v.abvMax x := rfl

lemma supNormAt_nonneg (x : d → K) : 0 ≤ supNormAt v x := v.abvMax_nonneg x

@[simp] lemma supNormAt_zero : supNormAt v (0 : d → K) = 0 := v.abvMax_zero

lemma supNormAt_smul (a : K) (x : d → K) :
    supNormAt v (a • x) = v.abv a * supNormAt v x := by
  unfold supNormAt
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [Real.mul_iSup_of_nonneg (v.abv.nonneg a)]

lemma supNormAt_map (i : K →+* F) (w : Place F) (x : d → K) :
    supNormAt w (fun j => i (x j)) = supNormAt (w.comap i) x := by simp [supNormAt]

section Finite
variable [Finite d]

lemma supNormAt_pos {x : d → K} (hx : x ≠ 0) : 0 < supNormAt v x :=
  v.abvMax_pos (Set.finite_range x) hx

lemma le_supNormAt (x : d → K) (j : d) : v.abv (x j) ≤ supNormAt v x :=
  v.le_abvMax (Set.finite_range x) j

lemma eventually_supNormAt {x : d → K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, supNormAt v x = 1 :=
  Place.eventually_abvMax (Set.finite_range x) hx

lemma hasFiniteSupport_log_supNormAt (x : d → K) :
    Function.HasFiniteSupport (fun v : Place K => log (supNormAt v x)) :=
  Place.hasFiniteSupport_log_abvMax (Set.finite_range x)

lemma projHt_eq_height (x : d → K) :
    projHt x = Height.logHeight x / Module.finrank ℚ K :=
  (Place.logHeight_eq x (Set.finite_range x)).symm

lemma projHt_nonneg (x : d → K) : 0 ≤ projHt x := by
  rw [projHt_eq_height]
  exact div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

lemma projHt_smul {a : K} (ha : a ≠ 0) (x : d → K) : projHt (a • x) = projHt x := by
  rw [projHt_eq_height, projHt_eq_height, Height.logHeight_smul_eq_logHeight x ha]

lemma projHt_map (i : K →+* F) (x : d → K) : projHt (fun j => i (x j)) = projHt x := by
  rw [projHt_eq_height, projHt_eq_height]
  exact Place.normalized_logHeight_comp i (Set.finite_range x)

end Finite

@[simp] lemma projHt_zero : projHt (0 : d → K) = 0 := by simp [projHt]

/-! ## Primitive representatives -/

lemma castVec_ne_zero {x : d → ℤ} (hx : x ≠ 0) : (fun i => (x i : ℚ)) ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨j, Int.cast_ne_zero.mpr hj⟩

open Finset
variable [Fintype d]

lemma exists_primitive_repr {x : d → ℚ} (hx : x ≠ 0) :
    ∃ (a : ℚ) (y : d → ℤ), x = a • (fun i => (y i : ℚ)) ∧ univ.gcd y = 1 := by
  have : Nonempty d := (Function.ne_iff.mp hx).nonempty
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose m hm using hb
  obtain ⟨y, hy, hy'⟩ := Finset.extract_gcd m univ_nonempty
  refine ⟨(univ.gcd m : ℤ) / (b.val : ℚ), y, ?_, hy'⟩
  funext i
  have hne : (b.val : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
  specialize hm i
  rw [hy i (mem_univ _)] at hm
  simpa [zsmul_eq_mul] using hm.symm

lemma supNormAt_inf_intCast (w : NumberField.InfinitePlace K) (x : d → ℤ) :
    supNormAt (.inf w) (fun i => (x i : K)) = ‖x‖ := by
  have e (i) : (Place.inf w).abv (x i) = ‖x i‖ := w.map_intCast _
  apply le_antisymm
  · exact Real.iSup_le (fun i => (e i).le.trans (norm_le_pi_norm x i)) (norm_nonneg _)
  · rw [pi_norm_le_iff_of_nonneg (supNormAt_nonneg _ _)]
    exact fun i => (e i).ge.trans (le_supNormAt _ (fun i => (x i : K)) i)

omit [Fintype d] in
lemma supNormAt_intCast_le_one (hv : ¬v.IsInf) (x : d → ℤ) :
    supNormAt v (fun i => (x i : K)) ≤ 1 :=
  Real.iSup_le
    (fun _ => (v.isNonarchimedean hv).apply_intCast_le_one (by simp) (map_one _) v.abv.map_neg)
    zero_le_one

lemma supNormAt_finite_gcd (v : FinPlace ℚ) {x : d → ℤ} (hg : univ.gcd x = 1) :
    supNormAt (.fin v) (fun i => (x i : ℚ)) = 1 := by
  have : Nonempty d := (Finset.gcd_ne_zero_iff.mp (hg ▸ one_ne_zero)).nonempty
  have he := Place.abvMax_fin_pow v (Set.finite_range (fun i => (x i : ℚ)))
  have : v.deg = 1 := (Place.fin v).rat_deg
  rw [this, pow_one, Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one _ hg] at he
  exact he

lemma projHt_gcd {x : d → ℤ} (hg : univ.gcd x = 1) :
    projHt (fun i => (x i : ℚ)) = log ‖x‖ := by
  simp only [projHt, Place.rat_weight, one_mul]
  rw [Place.finsum_split (hasFiniteSupport_log_supNormAt _)]
  simp [supNormAt_inf_intCast, supNormAt_finite_gcd _ hg]

lemma Marks.finsum_le_sum (S : Marks K) {f : Place K → ℝ}
    (hf : Function.HasFiniteSupport f) (hout : ∀ v ∉ S, f v ≤ 0) :
    ∑ᶠ v, f v ≤ ∑ v : S, f v.val := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  refine le_trans ?_ (finsum_mem_def {v | v ∈ S} f).ge
  refine finsum_le_finsum hf (S.finite_set.subset (Set.support_indicator_subset ..)) ?_
  intro v
  by_cases hv : v ∈ {v | v ∈ S}
  · rw [Set.indicator_of_mem hv]
  · rw [Set.indicator_of_notMem hv]
    exact hout v hv

lemma exp_projHt_le_prod (S : Marks ℚ) {x : d → ℤ} (hx : x ≠ 0) :
    exp (projHt (fun i => (x i : ℚ))) ≤
      ∏ v : S, supNormAt v.val (fun i => (x i : ℚ)) := by
  simp only [projHt, Place.rat_weight, one_mul]
  refine le_trans (exp_le_exp.mpr (S.finsum_le_sum (hasFiniteSupport_log_supNormAt _) ?_)) ?_
  · intro v hv
    exact log_nonpos (supNormAt_nonneg _ _)
      (supNormAt_intCast_le_one v (fun h => hv (S.mem_of_isInf h)) _)
  · rw [exp_sum]
    exact (prod_congr rfl (fun _ _ => exp_log (supNormAt_pos _ (castVec_ne_zero hx)))).le

lemma prod_supNormAt_le_norm (S : Marks ℚ) (x : d → ℤ) :
    (∏ v : S, supNormAt v.val (fun i => (x i : ℚ))) ≤ ‖x‖ := by
  rw [S.prod, Fintype.prod_unique, Marks.inf_val, supNormAt_inf_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => supNormAt_nonneg _ _) (fun p _ =>
      supNormAt_intCast_le_one _ (Place.not_isInf_fin p.val) _))

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end
