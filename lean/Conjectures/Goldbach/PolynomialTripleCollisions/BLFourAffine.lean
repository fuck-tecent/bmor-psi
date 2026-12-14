import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Trace.Basic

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
/- Apache-2.0. Generated from OpenAI's openai/math by port.py.
Each original module and its changes are identified below. -/


section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/Filtration.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# An affine Hurwitz lower bound

Algebraic statement used for the projection step of Theorem C.
-/

section
noncomputable section

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

/-- Cotangent spaces require ≤ 1 generator. -/
def HasCyclicCotangentSpaces (A : Type*) [CommRing A] : Prop :=
  ∀ m : Ideal A, m.IsMaximal → ∃ z ∈ m, m = Ideal.span {z} ⊔ m ^ 2

section Definitions

variable (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]

/-- The image of `X`. -/
def parameter : A := algebraMap k[X] A X

variable {k}

/-- The set of points over `a`. -/
def fiber (a : k) : Set (A →ₐ[k] k) := {f | f (parameter k A) = a}

variable (k)

/-- Fibers have size bounded by the degree, with equality generically. -/
structure FiberSizes (N : ℕ) : Prop where
  finite (a : k) : (fiber A a).Finite
  bound (a : k) : (fiber A a).ncard ≤ N
  generic : ∀ᶠ a : k in cofinite, (fiber A a).ncard = N

variable {k A}

/-- The hypotheses on the degree filtration, for degree N and genus g. -/
structure DegreeFiltration (V : ℕ → Submodule k A) (N g : ℕ) : Prop where
  positive : 0 < N
  mono : Monotone V
  finite (d) : Module.Finite k (V d)
  exhaustive (x : A) : ∃ d, x ∈ V d
  one : 1 ∈ V 0
  mul {x y : A} {i j} : x ∈ V i → y ∈ V j → x * y ∈ V (i + j)
  variable_mem : parameter k A ∈ V 1
  hilbert : ∀ᶠ d in atTop, finrank k (V d) + g = N * d + 1
  generation : ∀ᶠ d in atTop, ∀ x ∈ V (d + 1), ∃ y ∈ V d, ∃ z ∈ V d, x = y + parameter k A * z

/-- Reduced top: leading terms in high degrees stay nonzero upon powering. -/
def ReducedTop (V : ℕ → Submodule k A) (N : ℕ) : Prop :=
  ∀ᶠ d in atTop, ∀ x ∈ V (d + 1), x ^ N ∈ V ((d + 1) * N - 1) → x ∈ V d

end Definitions

/-- Hurwitz lower bound with a good fiber at infinity. -/
def AffineHurwitzBound : Prop :=
  ∀ {k A : Type} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
    {V : ℕ → Submodule k A} {N g : ℕ},
    HasCyclicCotangentSpaces A → DegreeFiltration V N g →
      FiberSizes k A N ∧
      (ReducedTop V N →
        ∃ s : Finset k, 2 * N + 2 * g - 2 ≤ ∑ a ∈ s, (N - (fiber A a).ncard))

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz

end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/TraceBounds.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Local and global bounds for the cokernel of the trace pairing

Compute the dimension of the cokernel of the trace pairing. On the
one hand each exceptional fiber contributes at most its defect to the
dimension. On the other hand, the filtration and reduced-top hypothesis
force the dimension to be at least `2 * N + 2 * g - 2`.
-/

section
noncomputable section
namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module

/-- Cokernel of trace pairing over `k[X]`. -/
abbrev Coker (k A : Type*) [Field k] [CommRing A] [Algebra k[X] A] :=
  Dual k[X] A ⧸ LinearMap.range (Algebra.traceForm k[X] A)

/-- Local bound and fiber sizes. -/
def FiberDefectBound : Prop :=
  ∀ {k A : Type} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Module.Free k[X] A] [Module.Finite k[X] A] {N : ℕ},
    HasCyclicCotangentSpaces A → finrank k[X] A = N →
      FiberSizes k A N ∧ Module.Finite k (Coker k A) ∧
      ∃ s : Finset k, finrank k (Coker k A) ≤ ∑ a ∈ s, (N - (fiber A a).ncard)

/-- Global bound. -/
def HurwitzFromFiberDefects : Prop :=
  FiberDefectBound → AffineHurwitzBound

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz

end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/PolynomialModule.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Finiteness and freeness
-/

section
namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

namespace DegreeFiltration

variable (h : DegreeFiltration V N g)
include h

lemma eventually_mem (x : A) : ∀ᶠ i in atTop, x ∈ V i := by
  obtain ⟨j, hj⟩ := h.exhaustive x
  exact eventually_atTop.mpr ⟨j, fun _ hi ↦ h.mono hi hj⟩

lemma pow_mem {i : ℕ} {x : A} (hx : x ∈ V i) (m : ℕ) :
    x ^ m ∈ V (i * m) := by
  induction m with
  | zero => simpa using h.one
  | succ m ih => simpa only [pow_succ, Nat.mul_succ] using h.mul ih hx

variable [IsScalarTower k k[X] A]

lemma of_degree {d} {p : k[X]} (hp : p.natDegree ≤ d) : algebraMap k[X] A p ∈ V d := by
  classical
  suffices H : degreeLE k d ≤
      (V d).comap (IsScalarTower.toAlgHom k k[X] A).toLinearMap from
    H (mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp))
  rw [degreeLE_eq_span_X_pow, Submodule.span_le]
  rintro _ hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  have hi' := Finset.mem_range.mp hi
  change algebraMap k[X] A (X ^ i) ∈ V d
  rw [map_pow]
  exact h.mono (show 1 * i ≤ d by omega) (h.pow_mem h.variable_mem i)

lemma of_smul {i d} {p : k[X]} {x : A} (hp : p.natDegree ≤ d) (hx : x ∈ V i) :
    p • x ∈ V (d + i) := by
  rw [Algebra.smul_def]
  exact h.mul (h.of_degree hp) hx

lemma moduleFinite : Module.Finite k[X] A := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp h.generation
  let M := Submodule.span k[X] (V s : Set A)
  have hgen : M = ⊤ := by
    refine eq_top_iff.mpr fun x hx ↦ ?_
    clear hx
    obtain ⟨i, hi, hx⟩ := ((eventually_ge_atTop s).and (h.eventually_mem x)).exists
    induction i, hi using Nat.le_induction generalizing x with
    | base => exact Submodule.subset_span hx
    | succ i hi ih =>
      obtain ⟨y, hy, z, hz, rfl⟩ := hs i hi x hx
      rw [parameter, ← Algebra.smul_def]
      exact M.add_mem (ih y hy) (M.smul_mem _ (ih z hz))
  constructor
  rw [← hgen]
  exact (Module.Finite.iff_fg.mp (h.finite s)).span

omit [IsScalarTower k k[X] A] in
lemma transcendental [IsDomain A] [IsAlgClosed k] : Transcendental k (parameter k A) := by
  rintro ⟨p, hp, he⟩
  obtain ⟨c, hc⟩ : parameter k A ∈ (algebraMap k A).range :=
    (IsAlgClosed.splits p).mem_range_of_isRoot hp (by simpa only [IsRoot, eval_map_algebraMap] using he)
  -- Scalar parameter would force V to stabilize.
  obtain ⟨i, hi⟩ := eventually_atTop.mp (h.generation.and h.hilbert)
  obtain ⟨gen, hilb⟩ := hi i le_rfl
  have H : V (i + 1) = V i := by
    refine le_antisymm (fun x hx ↦ ?_) (h.mono (Nat.le_succ _))
    obtain ⟨y, hy, z, hz, rfl⟩ := gen x hx
    rw [← hc, ← Algebra.smul_def]
    exact (V i).add_mem hy ((V i).smul_mem c hz)
  have hilb' := (hi (i + 1) (Nat.le_succ i)).2
  rw [H, Nat.mul_succ] at hilb'
  have := h.positive
  omega

lemma moduleFree [IsDomain A] [IsAlgClosed k] : Module.Free k[X] A := by
  have := h.moduleFinite
  rw [free_iff_isTorsionFree, isTorsionFree_iff_algebraMap_injective]
  change Function.Injective (IsScalarTower.toAlgHom k k[X] A)
  rw [show IsScalarTower.toAlgHom k k[X] A = aeval (parameter k A) by ext; simp [parameter]]
  exact transcendental_iff_injective.mp h.transcendental

end DegreeFiltration
end BLFour.External.NumberTheory.ABC.Curve.Hurwitz

end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/Growth.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# The growth filtration on the dual

Degree here means growth relative to the original filtration, regardless
of any choice of basis.
-/

section
namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

/-- Dual form of degree ≤ d. -/
def Growth (V : ℕ → Submodule k A) (f : Dual k[X] A) (d : ℕ) : Prop :=
  ∀ i, ∀ x ∈ V i, (f x).natDegree ≤ i + d

variable [IsScalarTower k k[X] A]

/-- A single high enough step of the filtration detects growth. -/
lemma DegreeFiltration.growth_test (h : DegreeFiltration V N g) :
    ∀ᶠ s in atTop, ∀ (f : Dual k[X] A) (d : ℕ),
      (∀ x ∈ V s, (f x).natDegree ≤ s + d) → Growth V f d := by
  filter_upwards [eventually_forall_ge_atTop.mpr h.generation] with s hs
  intro f d hf i
  rcases le_total s i with hi | hi
  · induction i, hi using Nat.le_induction with
    | base => exact hf
    | succ i hi ih =>
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hs i hi x hx
      rw [parameter, ← Algebra.smul_def, map_add, map_smul, smul_eq_mul]
      refine natDegree_add_le_of_degree_le ((ih y hy).trans (by omega)) ?_
      exact (natDegree_mul_le_of_le natDegree_X_le (ih z hz)).trans (by omega)
  · intro x hx
    by_cases H : f x = 0
    · simp [H]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have E := hf _ (h.of_smul (natDegree_X_pow_le n) hx)
    rw [map_smul, smul_eq_mul, natDegree_X_pow_mul _ H] at E
    omega

/-- Every dual form has bounded growth. -/
lemma DegreeFiltration.growth (h : DegreeFiltration V N g) (f : Dual k[X] A) :
    ∀ᶠ d in atTop, Growth V f d := by
  obtain ⟨s, hs⟩ := h.growth_test.exists
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.mp (h.finite s)
  have hev : ∀ᶠ d in atTop, ∀ x ∈ S, (f x).natDegree ≤ d :=
    (eventually_all_finite S.finite_toSet).mpr fun _ _ ↦ eventually_ge_atTop _
  filter_upwards [hev] with d hd
  suffices H : V s ≤ (degreeLE k d).comap (f.restrictScalars k) by
    refine hs f d fun x hx ↦ le_trans ?_ (Nat.le_add_left d s)
    exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (H hx))
  rw [← hS, Submodule.span_le]
  exact fun x hx ↦ mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (hd x hx))

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz

end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/Rank.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Rank equals degree

Compare the filtration to the standard blocks in any basis. Since
individual coordinates have bounded growth, we get a sandwich up to
constant shifts, hence the leading coefficients of the dimension formulas
must agree.
-/

noncomputable section
section

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Filter
open Module hiding Finite

variable {k I : Type*} [Field k]

section Block

variable {M : Type*} [AddCommGroup M] [Module k M] (e : M ≃ₗ[k] I → k[X])

/-- All coordinates in a degree interval starting at zero. -/
def block (d : ℕ) : Submodule k M :=
  (Submodule.pi Set.univ fun _ ↦ degreeLT k (d + 1)).comap e.toLinearMap

lemma mem_block {d} {x : M} :
    x ∈ block e d ↔ ∀ i, (e x i).natDegree ≤ d := by
  simp [block, Submodule.mem_pi, degreeLT_succ_eq_degreeLE,
    mem_degreeLE, natDegree_le_iff_degree_le]

private def blockEquiv (d : ℕ) :
    block e d ≃ₗ[k] (I → Fin (d + 1) → k) := by
  let S := degreeLT k (d + 1)
  let f : (Submodule.pi Set.univ fun _ : I ↦ S) ≃ₗ[k] (I → S) := {
    toEquiv := Equiv.Set.univPi (fun _ ↦ (S : Set k[X]))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact ((e.ofSubmodule' _).trans f).trans (.piCongrRight fun _ ↦ degreeLTEquiv ..)

instance [Finite I] (d : ℕ) : Module.Finite k (block e d) :=
  Module.Finite.equiv (blockEquiv e d).symm

lemma finrank_block [Fintype I] (d : ℕ) :
    finrank k (block e d) = Fintype.card I * (d + 1) := by
  rw [(blockEquiv e d).finrank_eq, finrank_pi_fintype]
  simp

end Block

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

lemma DegreeFiltration.bounded (h : DegreeFiltration V N g) [Finite I] (b : Basis I k[X] A) :
    ∀ᶠ s in atTop, (∀ i, b i ∈ V s) ∧ (∀ i, Growth V (b.coord i) s) :=
  (eventually_all.mpr fun _ ↦ h.eventually_mem _).and
    (eventually_all.mpr fun _ ↦ h.growth _)

private lemma slope {a b : ℕ} (c : ℕ) (h : ∀ᶠ d in atTop, a * d ≤ b * d + c) :
    a ≤ b := by
  obtain ⟨d, hd, hc⟩ := (h.and (eventually_gt_atTop c)).exists
  by_contra! hba
  have := Nat.mul_le_mul_right d (show b + 1 ≤ a by omega)
  rw [Nat.succ_mul] at this
  omega

lemma DegreeFiltration.card_basis (h : DegreeFiltration V N g) [Fintype I] (b : Basis I k[X] A) :
    Fintype.card I = N := by
  let e := b.equivFun.restrictScalars k
  obtain ⟨s, hb, hc⟩ := (h.bounded b).exists
  have low (d) : block e d ≤ V (d + s) := by
    intro x hx
    rw [← b.sum_equivFun x]
    exact Submodule.sum_mem _ fun i _ ↦ h.of_smul ((mem_block e).mp hx i) (hb i)
  have high (d) : V d ≤ block e (d + s) := by
    intro x hx
    refine (mem_block e).mpr fun i ↦ ?_
    unfold e
    rw [LinearEquiv.restrictScalars_apply, Basis.equivFun_apply]
    exact hc i d x hx
  apply le_antisymm
  · apply slope (N * s + 1)
    filter_upwards [eventually_forall_ge_atTop.mpr h.hilbert] with d hd
    specialize hd (d + s) (Nat.le_add_right ..)
    have := h.finite (d + s)
    have hle := Submodule.finrank_mono (low d)
    rw [finrank_block, Nat.mul_succ] at hle
    rw [Nat.mul_add] at hd
    omega
  · apply slope (Fintype.card I * (s + 1) + g)
    filter_upwards [h.hilbert] with d hd
    have hle := Submodule.finrank_mono (high d)
    rw [finrank_block, Nat.add_assoc, Nat.mul_add] at hle
    omega

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz

end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/AdaptedBasis.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# A coefficient detects dual growth

For large `d`, take `L = 2d + 1` and consider linear forms whose
values on a fixed basis have degree at most `L`. Such a form has
growth at most `d` if its coefficient of degree `L` vanishes on
the degree-`d` part of the filtration.
-/

section
namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}
variable [IsScalarTower k k[X] A]

-- Shift up to the test coefficient.
private lemma improve (h : DegreeFiltration V N g) {d s : ℕ} {f : Dual k[X] A}
    (hz : ∀ x ∈ V d, (f x).coeff (2 * d + 1) = 0)
    {x : A} (hx : x ∈ V s) (hx' : (f x).natDegree ≤ 2 * d + 1) :
    (f x).natDegree ≤ s + d := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hx'
  have hle : n + s ≤ d := by omega
  have H := hz _ (h.mono hle (h.of_smul (natDegree_X_pow_le n) hx))
  rw [map_smul, smul_eq_mul, hn, coeff_X_pow_mul] at H
  rw [leadingCoeff_eq_zero.mp H, natDegree_zero] at hlt
  omega

lemma DegreeFiltration.exists_block (h : DegreeFiltration V N g)
    {I : Type*} [Fintype I] (b : Basis I k[X] A) :
    ∀ᶠ d in atTop, ∃ F : Submodule k (Dual k[X] A),
      Module.Finite k F ∧
      finrank k F = N * (2 * d + 2) ∧
      ∀ f ∈ F, (∀ x ∈ V d, (f x).coeff (2 * d + 1) = 0) → Growth V f d := by
  obtain ⟨s, hs, hb, hc⟩ := (h.growth_test.and (h.bounded b)).exists
  let e : Dual k[X] A ≃ₗ[k] (I → k[X]) := (b.constr k).symm
  filter_upwards [eventually_ge_atTop (3 * s)] with d hd
  refine ⟨block e (2 * d + 1), inferInstance, ?_, fun f hf hz ↦ ?_⟩
  · rw [finrank_block, h.card_basis b]
  -- Improve first on basis elements...
  have hfb (i) : (f (b i)).natDegree ≤ s + d :=
    improve h hz (hb i) ((mem_block e).mp hf i)
  -- ...then on the whole s-th step. Here the improved bound on basis
  -- elements implies degree ≤ (s + s) + (s + d) ≤ L.
  refine hs f d fun x hx ↦ improve h hz hx ?_
  rw [← b.sum_repr x, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  exact (natDegree_mul_le_of_le (hc i s x hx) (hfb i)).trans (by omega)

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz

end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/LinearAlgebra/Determinant/Jacobi.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Jacobi's formula for a derivation
-/

namespace BLFour.External.LinearAlgebra.Determinant

variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
variable [Algebra S R] (D : Derivation S R R)

private lemma derive_prod {J : Type*} [DecidableEq J] (s : Finset J) (x : J → R) :
    D (∏ i ∈ s, x i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert hi, Finset.prod_insert hi, ite_eq_left rfl, add_comm, Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (ite_eq_right (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi, ite_eq_right (by rintro rfl; contradiction)]

/-- A derivation applied to the determinant is the trace of the adjugate times
the entrywise derivative. -/
lemma jacobi (A : Matrix I I R) :
    D A.det = (A.adjugate * A.map D).trace := by
  change _ = ∑ i, A.adjugate.mulVec (fun j => D (A j i)) i
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply,
    Matrix.updateCol_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derive_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp_all

end BLFour.External.LinearAlgebra.Determinant

end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/LinearAlgebra/Determinant/NewtonIdentities.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-! # Newton identities from Jacobi's determinant formula -/

section

namespace BLFour.External.LinearAlgebra.Determinant

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

open PowerSeries

lemma derivative_charpolyRev (A : Matrix I I R) :
    derivative (R := R) (A.charpolyRev : PowerSeries R) =
      - (A.charpolyRev : PowerSeries R) * mk (fun n => (A ^ (n + 1)).trace) := by
  let B := A.map (C : R →+* PowerSeries R)
  let M := 1 - (X : PowerSeries R) • B
  let L := Matrix.of (fun i j : I => mk (fun n => (A ^ (n + 1)) i j))
  have h : M * L = B := by
    rw [show M = _ from rfl, sub_mul, one_mul, smul_mul_assoc]
    ext i j n
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub]
    cases n with
    | zero => simp [L, B]
    | succ n =>
      rw [coeff_succ_X_mul, Matrix.mul_apply, map_sum]
      simp [L, B, coeff_C_mul, pow_succ', Matrix.mul_apply]
  have lc : L.trace = mk (fun n => (A ^ (n + 1)).trace) := by
    ext; simp [L, Matrix.trace]
  have d : M.map (derivative (R := R)) = -B := by
    ext i j : 2
    simp [M, B, Matrix.one_apply, apply_ite (derivative (R := R))]
  have det : (A.charpolyRev : PowerSeries R) = M.det := by
    change Polynomial.coeToPowerSeries.ringHom A.charpolyRev = _
    unfold M
    rw [Matrix.charpolyRev, RingHom.map_det, map_sub, map_one]
    congr 2
    ext i j : 2
    simp [B]
    exact mul_comm ..
  rw [det, jacobi, d, ← h, mul_neg, ← mul_assoc, Matrix.adjugate_mul,
    smul_mul_assoc, one_mul, Matrix.trace_neg, Matrix.trace_smul, lc, neg_mul, smul_eq_mul]

lemma newton (A : Matrix I I R) (n : ℕ) :
    A.charpolyRev.coeff (n + 1) * ((n + 1 : ℕ) : R) =
      - ∑ ij ∈ Finset.antidiagonal n,
        A.charpolyRev.coeff ij.1 * (A ^ (ij.2 + 1)).trace := by
  simpa [coeff_derivative, neg_mul, coeff_mul] using
    congrArg (coeff n) (derivative_charpolyRev A)

end BLFour.External.LinearAlgebra.Determinant

end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/PowerSums.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


section
namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}
variable [CharZero k] [IsScalarTower k k[X] A] {I : Type*} [Fintype I]

-- Transfer the degree bound to coefficients of the characteristic polynomial.
private lemma transfer [DecidableEq I] {e : ℕ} (M : Matrix I I k[X])
    (ht : ∀ n : ℕ, (M ^ (n + 1)).trace.natDegree ≤ e * (n + 1) - 1)
    {i : ℕ} (hi : i ≤ Fintype.card I) :
    (M.charpoly.coeff i).natDegree ≤ e * (Fintype.card I - i) - 1 := by
  suffices H : ∀ m, (M.charpolyRev.coeff m).natDegree ≤ e * m - 1 by
    simpa [← M.reverse_charpoly, coeff_reverse, M.charpoly_natDegree_eq_dim,
      Nat.sub_sub_self hi] using H (Fintype.card I - i)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [← M.reverse_charpoly, M.charpoly_monic]
    | succ n =>
      have hn : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
      rw [← natDegree_mul_C hn, map_natCast, BLFour.External.LinearAlgebra.Determinant.newton, natDegree_neg]
      apply natDegree_sum_le_of_forall_le
      rintro ⟨j, l⟩ hjl
      obtain rfl : j + l = n := Finset.mem_antidiagonal.mp hjl
      refine (natDegree_mul_le_of_le (ih j (by omega)) (ht l)).trans ?_
      rw [Nat.add_assoc, Nat.mul_add e j]
      omega

private lemma DegreeFiltration.power_drop (h : DegreeFiltration V N g)
    (b : Basis I k[X] A) (hb : Fintype.card I = N)
    {d e : ℕ} (hd : d < e) {x : A} (hx : x ∈ V e)
    (hf : Growth V (Algebra.traceForm k[X] A x) d) :
    x ^ N ∈ V (e * N - 1) := by
  classical
  subst N
  let M := Algebra.leftMulMatrix b x
  have ht (n : ℕ) : (M ^ (n + 1)).trace.natDegree ≤ e * (n + 1) - 1 := by
    unfold M
    rw [← map_pow, ← Algebra.trace_eq_matrix_trace, pow_succ', ← Algebra.traceForm_apply]
    exact (hf _ _ (h.pow_mem hx n)).trans (by rw [Nat.mul_succ]; omega)
  have ch : aeval x M.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← AlgHom.comp_apply, ← aeval_algHom]
    exact M.aeval_self_charpoly
  rw [aeval_eq_sum_range, Finset.sum_range_succ, M.charpoly_monic.coeff_natDegree,
    one_smul, M.charpoly_natDegree_eq_dim] at ch
  rw [eq_neg_of_add_eq_zero_right ch]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  refine h.mono ?_ (h.of_smul (transfer M ht hi.le) (h.pow_mem hx i))
  rw [Nat.mul_sub]
  have := Nat.mul_lt_mul_of_pos_left hi (show 0 < e by omega)
  omega

lemma DegreeFiltration.detect (h : DegreeFiltration V N g) (hr : ReducedTop V N)
    (b : Basis I k[X] A) (hb : Fintype.card I = N) :
    ∀ᶠ d in atTop, ∀ x : A, Growth V (Algebra.traceForm k[X] A x) d → x ∈ V d := by
  obtain ⟨d₀, hr'⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop d₀] with d hd
  intro x hf
  obtain ⟨e, he, hx⟩ := ((eventually_ge_atTop d).and (h.eventually_mem x)).exists
  induction e, he using Nat.le_induction with
  | base => exact hx
  | succ e he ih =>
    exact ih (hr' _ (hd.trans he) x hx (h.power_drop b hb (by omega) hx hf))

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz

end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/DiscriminantDegree.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Finish the global bound

Combine the coefficient test and trace detection to recognize the kernel
in a rank-nullity inequality.
-/

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

private lemma count {D T S : Type*}
    [AddCommGroup D] [Module k D] [AddCommGroup T] [Module k T] [AddCommGroup S] [Module k S]
    (F : Submodule k D) [Module.Finite k F] [Module.Finite k T] [Module.Finite k S]
    (p : D →ₗ[k] T) (i : S →ₗ[k] D) (h : ∀ f ∈ F, p f = 0 → f ∈ i.range) :
    finrank k F ≤ finrank k T + finrank k S := by
  let q := p.comp F.subtype
  have incl : q.ker.map F.subtype ≤ i.range := by
    rintro _ ⟨x, hx, rfl⟩
    exact h _ x.property hx
  rw [← q.finrank_range_add_finrank_ker, ← F.finrank_map_subtype_eq]
  exact Nat.add_le_add q.range.finrank_le
    ((Submodule.finrank_mono incl).trans i.finrank_range_le)

variable [IsScalarTower k k[X] A] [CharZero k] [Module.Finite k (Coker k A)]

private lemma DegreeFiltration.lower_bound (h : DegreeFiltration V N g) (hr : ReducedTop V N)
    {I : Type*} [Fintype I] (b : Basis I k[X] A) :
    2 * N + 2 * g - 2 ≤ finrank k (Coker k A) := by
  obtain ⟨d, hilb, detect, F, hF, dim, test⟩ :=
    (h.hilbert.and ((h.detect hr b (h.card_basis b)).and (h.exists_block b))).exists
  have := h.finite d
  let tr := Algebra.traceForm k[X] A
  let cl : Dual k[X] A →ₗ[k] Coker k A :=
    (LinearMap.range tr).mkQ.restrictScalars k
  let coef : Dual k[X] A →ₗ[k] Dual k (V d) :=
    (V d).subtype.lcomp k k ∘ₗ (lcoeff k (2 * d + 1)).compRight k ∘ₗ
      LinearMap.restrictScalarsₗ k k[X] A k[X] k
  let i := (LinearMap.restrictScalars k tr).comp (V d).subtype
  have incl : ∀ f ∈ F, (cl.prod coef) f = 0 → f ∈ i.range := by
    intro f hf hz
    have hz₁ : f ∈ LinearMap.range tr :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hz)
    obtain ⟨x, rfl⟩ := hz₁
    have hz₂ : coef (tr x) = 0 := congrArg Prod.snd hz
    have hx : x ∈ V d :=
      detect _ (test _ hf fun y hy ↦ LinearMap.congr_fun hz₂ ⟨y, hy⟩)
    exact ⟨⟨x, hx⟩, rfl⟩
  have H := count F (cl.prod coef) i incl
  rw [finrank_prod, Subspace.dual_finrank_eq, dim, Nat.mul_add, Nat.mul_left_comm N 2] at H
  omega

theorem hurwitz_of_fiberDefects : HurwitzFromFiberDefects := by
  intro local_result k A _ _ _ _ _ _ _ _ V N g slim h
  have := h.moduleFinite
  have := h.moduleFree
  let b := Module.finBasis k[X] A
  have rk : finrank k[X] A = N := (finrank_eq_card_basis b).trans (h.card_basis b)
  obtain ⟨sizes, fin, s, hs⟩ := local_result slim rk
  exact ⟨sizes, fun hr ↦ ⟨s, (h.lower_bound hr b).trans hs⟩⟩

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz

end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/Reduction.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Finite free modules modulo X-a

Divisibility can be tested in basis coordinates. Reducing those coordinates
modulo `X - a` gives coordinates on the special fiber.
-/

noncomputable section

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable {ι : Type*} [Finite ι]

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma exists_smul_iff (b : Basis ι R M) (d : R) (x : M) :
    (∃ y, x = d • y) ↔ (∀ i, d ∣ b.repr x i) := by
  constructor
  · rintro ⟨y, rfl⟩ i
    simp
  · intro h
    choose y hy using h
    refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, Basis.equivFun_apply]
    exact funext hy

lemma exists_smul_dual (b : Basis ι R M) (d : R) (l : Dual R M)
    (hl : ∀ x, d ∣ l x) :
    ∃ l', l = d • l' := by
  classical
  rw [exists_smul_iff b.dualBasis]
  exact fun i => (b.dualBasis_repr l i).symm ▸ hl (b i)

end General

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [Module k[X] M]
  [IsScalarTower k k[X] M]

/-- Reduction of coordinates modulo X-a. -/
def red (b : Basis ι k[X] M) (a : k) : M →ₗ[k] (ι → k) :=
  LinearMap.pi fun i => (aeval a).toLinearMap ∘ₗ (b.coord i).restrictScalars k

omit [Finite ι] in
lemma red_apply (b : Basis ι k[X] M) (a : k) (x : M) (i : ι) :
    red b a x i = (b.repr x i).eval a := by
  change (aeval a) (b.repr x i) = _
  simp

lemma red_surjective (b : Basis ι k[X] M) (a : k) :
    Function.Surjective (red b a) := by
  intro v
  obtain ⟨x, hx⟩ := b.equivFun.surjective (fun i => C (v i))
  rw [Basis.equivFun_apply] at hx
  refine ⟨x, funext fun i => ?_⟩
  rw [red_apply, congrFun hx i, eval_C]

lemma red_eq_zero (b : Basis ι k[X] M) (a : k) (x : M) :
    red b a x = 0 ↔ ∃ y, x = (X - C a) • y := by
  simp only [exists_smul_iff b, dvd_iff_isRoot, IsRoot.def,
    funext_iff, red_apply, Pi.zero_apply]

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Transcendence/Shared/SpecCycle.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-! # Spectral cycles

Finite formal ℤ-linear combinations of scalars, with their natural partially
ordered ring structure. These are convenient for recording eigenvalues,
e.g. in point-count arguments. Convenient features:

* power sums (`moment`) detect equality in char 0
* over alg closed, `specCycle` converts any endomorphism into a nonnegative cycle,
  encoding the characteristic polynomial, with moments the traces of powers
* in consequence e.g. tensor products multiply the cycles

Open namespace `BLFour.External.NumberTheory.Transcendence.SpecCycle` to enable the order instances.
-/

section
noncomputable section

open Function (Injective Surjective Exact)

namespace BLFour.External.NumberTheory.Transcendence

/-- Spectral cycles, with pointwise order after `open SpecCycle`. -/
abbrev SpecCycle (K : Type*) := MonoidAlgebra ℤ K

namespace SpecCycle

variable {K L : Type*}

section Order

scoped instance : PartialOrder (SpecCycle K) :=
  { PartialOrder.lift (fun x : SpecCycle K => (x.coeff : K → ℤ))
      (fun _ _ h => by ext; exact congrFun h _) with
    le := fun x y => ∀ a, x.coeff a ≤ y.coeff a }

theorem le_coeff {x y : SpecCycle K} : x ≤ y ↔ ∀ a, x.coeff a ≤ y.coeff a := Iff.rfl

scoped instance : IsOrderedAddMonoid (SpecCycle K) :=
  ⟨fun x y h z => by
    intro a
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_le_add_left (h a) _,
   fun x y h z => by
    intro a
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_le_add_right (h a) _⟩

variable [Monoid K]

/-- Single point class. -/
def eAtom : K →* SpecCycle K := MonoidAlgebra.of ℤ K

theorem coeff_eAtom (a b : K) [Decidable (a = b)] :
    (eAtom a).coeff b = if a = b then 1 else 0 :=
  Finsupp.single_apply (a := a) (b := (1 : ℤ))

@[simp] theorem eAtom_nonneg (a : K) : 0 ≤ eAtom a := by
  classical
  intro b
  change 0 ≤ (eAtom a).coeff b
  rw [coeff_eAtom]
  split <;> simp

/-- Reading support via comparison with a point. -/
theorem eAtom_le {x : SpecCycle K} (hx : 0 ≤ x) {a : K} :
    eAtom a ≤ x ↔ x.coeff a ≠ 0 := by
  classical
  constructor
  · intro h
    have := h a
    rw [coeff_eAtom, ite_eq_left rfl] at this
    omega
  · intro h b
    have h₀ : 0 ≤ x.coeff b := hx b
    rw [coeff_eAtom]
    split
    · subst b; omega
    · exact h₀

scoped instance : IsOrderedRing (SpecCycle K) :=
  letI : ZeroLEOneClass (SpecCycle K) := ⟨by simpa using eAtom_nonneg (1 : K)⟩
  IsOrderedRing.of_mul_nonneg fun x y hx hy a => by
    classical
    change 0 ≤ (x * y).coeff a
    rw [MonoidAlgebra.coeff_mul]
    refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
    dsimp only
    split
    · exact mul_nonneg (hx b) (hy c)
    · exact le_rfl

end Order

section Push

variable [Monoid K] [Monoid L] {F : Type*} [FunLike F K L] [MonoidHomClass F K L]

/-- Induction principle with `eAtom`. -/
theorem atom_induction {p : SpecCycle K → Prop} (x : SpecCycle K)
    (atom : ∀ a, p (eAtom a))
    (add : ∀ x y, p x → p y → p (x + y))
    (zsmul : ∀ (n : ℤ) x, p x → p (n • x)) : p x :=
  MonoidAlgebra.induction_on x atom add zsmul

/-- Push points through a monoid homomorphism. -/
def mapAtoms (f : F) : SpecCycle K →+* SpecCycle L :=
  MonoidAlgebra.mapDomainRingHom ℤ (f : K →* L)

@[simp] theorem mapAtoms_eAtom (f : F) (a : K) :
    mapAtoms f (eAtom a) = eAtom (f a) :=
  MonoidAlgebra.mapDomain_single (f := f) (r := (1 : ℤ)) (a := a)

theorem coeff_mapAtoms {f : F} (hf : Injective f) (x : SpecCycle K) (a : K) :
    (mapAtoms f x).coeff (f a) = x.coeff a :=
  Finsupp.mapDomain_apply_of_injective hf x.coeff a

theorem mapAtoms_nonneg (f : F) {x : SpecCycle K} (h : 0 ≤ x) :
    0 ≤ mapAtoms f x :=
  Finsupp.mapDomain_nonneg (f := ⇑f) (g := x.coeff) h

theorem mapAtoms_mono (f : F) : Monotone (mapAtoms f) := fun _ _ h => by
  rw [← sub_nonneg, ← map_sub]
  exact mapAtoms_nonneg _ (sub_nonneg.mpr h)

end Push

section Moments

variable [Field K]

/-- Power sum character. -/
def moment (n : ℕ) : SpecCycle K →+* K :=
  (MonoidAlgebra.lift ℤ K K (powMonoidHom n)).toRingHom

@[simp] theorem moment_eAtom (n : ℕ) (a : K) : moment n (eAtom a) = a ^ n :=
  MonoidAlgebra.lift_of _ _

theorem moment_eq_sum (n : ℕ) (x : SpecCycle K) :
    moment n x = ∑ a ∈ x.coeff.support, (x.coeff a : K) * a ^ n := by
  simpa only [Finsupp.sum, zsmul_eq_mul, powMonoidHom_apply] using!
    MonoidAlgebra.lift_apply (powMonoidHom n) x

/-- Adams operation: raise atoms to a power. -/
def powAtoms (m : ℕ) : SpecCycle K →+* SpecCycle K :=
  mapAtoms (powMonoidHom m)

theorem powAtoms_mono (m : ℕ) : Monotone (powAtoms (K := K) m) := mapAtoms_mono _

@[simp] theorem powAtoms_eAtom (m : ℕ) (a : K) :
    powAtoms m (eAtom a) = eAtom (a ^ m) :=
  mapAtoms_eAtom _ _

@[simp] theorem moment_powAtoms (n m : ℕ) (x : SpecCycle K) :
    moment n (powAtoms m x) = moment (m * n) x := by
  induction x using atom_induction with
  | atom => rw [powAtoms_eAtom, moment_eAtom, moment_eAtom, pow_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | zsmul z x hx => rw [map_zsmul, map_zsmul, map_zsmul, hx]

theorem moment_mapAtoms [Field L]
    {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (n : ℕ) (x : SpecCycle K) :
    moment n (mapAtoms f x) = f (moment n x) := by
  induction x using atom_induction with
  | atom => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | zsmul z x hx => simp only [map_zsmul, hx]

variable [CharZero K]

theorem eq_zero_of_initial_moments {x : SpecCycle K}
    (h : ∀ n < x.coeff.support.card, moment n x = 0) : x = 0 := by
  let s := x.coeff.support
  let e := s.equivFin.symm
  have he : (fun j => (x.coeff (e j) : K)) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun j => (e j : K)) (Subtype.val_injective.comp e.injective) ?_
    intro n
    rw [e.sum_comp (fun a : s => (x.coeff a : K) * (a : K) ^ n.val),
      Finset.sum_coe_sort _ (fun a => (x.coeff a : K) * a ^ n.val),
      ← moment_eq_sum, h _ n.isLt]
  ext a
  change x.coeff a = 0
  by_contra hne
  have := congrFun he (e.symm ⟨a, Finsupp.mem_support_iff.mpr hne⟩)
  simp [hne] at this

theorem moment_ext {x y : SpecCycle K} (h : ∀ n, moment n x = moment n y) :
    x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_initial_moments
  intro n _
  rw [map_sub, h, sub_self]

end Moments

section Spectrum

open Polynomial

variable [Field K]

/-- Cycle of all roots of a polynomial, with multiplicity. -/
def rootCycle (p : K[X]) : SpecCycle K := (p.roots.map eAtom).sum

theorem coeff_rootCycle (p : K[X]) (a : K) :
    (rootCycle p).coeff a = p.rootMultiplicity a := by
  classical
  rw [← count_roots, rootCycle]
  induction p.roots using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih, coeff_eAtom, Multiset.count_cons]
    by_cases h : b = a
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

@[simp] theorem rootCycle_nonneg (p : K[X]) : 0 ≤ rootCycle p := by
  intro a
  rw [coeff_rootCycle]
  exact Int.natCast_nonneg _

theorem rootCycle_inj {p q : K[X]} (hp : p.Splits) (hmp : p.Monic)
    (hq : q.Splits) (hmq : q.Monic) (h : rootCycle p = rootCycle q) : p = q := by
  classical
  have hr : p.roots = q.roots := by
    refine Multiset.ext.mpr fun a => ?_
    rw [count_roots, count_roots, ← Int.natCast_inj, ← coeff_rootCycle, h, coeff_rootCycle]
  exact (hp.eq_prod_roots_of_monic hmp).trans (by rw [hr]; exact (hq.eq_prod_roots_of_monic hmq).symm)

theorem rootCycle_map [Field L] {p : K[X]} (hp : p.Splits) (σ : K →+* L) :
    rootCycle (p.map σ) = mapAtoms σ (rootCycle p) := by
  simp [rootCycle, hp.roots_map σ, map_multiset_sum]

theorem eAtom_le_rootCycle {a : K} {p : K[X]} (hp : p ≠ 0) :
    eAtom a ≤ rootCycle p ↔ p.IsRoot a := by
  rw [eAtom_le (rootCycle_nonneg _), coeff_rootCycle, Int.natCast_ne_zero,
    ← Nat.pos_iff_ne_zero, rootMultiplicity_pos', and_iff_right hp]

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
  [Module.Finite K V] [Module.Finite K W]

/-- Eigenvalue cycle. -/
def specCycle (f : Module.End K V) : SpecCycle K := rootCycle f.charpoly

@[simp] theorem specCycle_nonneg (f : Module.End K V) : 0 ≤ specCycle f :=
  rootCycle_nonneg _

theorem coeff_specCycle (f : Module.End K V) (a : K) :
    (specCycle f).coeff a = f.charpoly.rootMultiplicity a :=
  coeff_rootCycle _ _

theorem eAtom_le_specCycle (f : Module.End K V) (a : K) :
    eAtom a ≤ specCycle f ↔ f.HasEigenvalue a :=
  (eAtom_le_rootCycle f.charpoly_monic.ne_zero).trans
    (f.hasEigenvalue_iff_isRoot_charpoly a).symm

theorem specCycle_inj [IsAlgClosed K] {f : Module.End K V} {g : Module.End K W} :
    specCycle f = specCycle g ↔ f.charpoly = g.charpoly :=
  ⟨rootCycle_inj (IsAlgClosed.splits _) f.charpoly_monic
    (IsAlgClosed.splits _) g.charpoly_monic, fun h => congrArg rootCycle h⟩

-- Compare the use of `trace_eq_sum_trace_restrict'` in
-- Mathlib.Algebra.DirectSum.LinearMap, which inspired this proof.
open LinearMap in
theorem moment_specCycle [IsAlgClosed K] (n : ℕ) (f : Module.End K V) :
    moment n (specCycle f) = trace K V (f ^ n) := by
  classical
  have hm (n : ℕ) (a : K) := f.mapsTo_maxGenEigenspace_of_comm
    ((Commute.refl f).pow_right n) a
  have hi := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  have hf : {a | f.maxGenEigenspace a ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have he : (specCycle f).coeff.support = hf.toFinset := by
    ext a
    rw [Finsupp.mem_support_iff, coeff_specCycle,
      ← finrank_maxGenEigenspace_eq]
    simp [Submodule.finrank_eq_zero]
  rw [moment_eq_sum, he, trace_eq_sum_trace_restrict' hi hf (hm n)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_specCycle, ← finrank_maxGenEigenspace_eq, Int.cast_natCast]
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact (trace_one _ _).symm
  | succ n ih =>
    let g := (f ^ n).restrict (hm n a)
    let h := f.restrict (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) a)
    have hc : Commute g h := restrict_commute ((Commute.refl f).pow_left n) _ _
    change _ = trace K _ (g ∘ₗ h)
    rw [trace_comp_eq_mul_of_commute_of_isNilpotent a hc
      (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap a),
      pow_succ, ← mul_assoc, ih, mul_comm]

variable [IsAlgClosed K] [CharZero K]

theorem specCycle_pow (f : Module.End K V) (n : ℕ) :
    specCycle (f ^ n) = powAtoms n (specCycle f) := by
  apply moment_ext
  intro m
  rw [moment_specCycle, moment_powAtoms, moment_specCycle, pow_mul]

theorem specCycle_smul (f : Module.End K V) (a : K) :
    specCycle (a • f) = eAtom a * specCycle f := by
  apply moment_ext
  intro m
  rw [moment_specCycle, map_mul, moment_eAtom, moment_specCycle, smul_pow,
    map_smul, smul_eq_mul]

theorem specCycle_one :
    specCycle (1 : Module.End K V) = Module.finrank K V := by
  apply moment_ext
  intro m
  rw [moment_specCycle, one_pow, LinearMap.trace_one, map_natCast]

theorem specCycle_subsingleton (f : Module.End K V) [Subsingleton V] :
    specCycle f = 0 := by
  rw [Subsingleton.elim f 1, specCycle_one]
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

theorem specCycle_tensor (f : Module.End K V) (g : Module.End K W) :
    specCycle (TensorProduct.map f g) = specCycle f * specCycle g := by
  apply moment_ext
  intro m
  rw [moment_specCycle, map_mul, moment_specCycle, moment_specCycle, TensorProduct.map_pow,
    LinearMap.trace_tensorProduct']

end Spectrum

section Exact

open LinearMap

variable [Field K] {U V W : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module K U] [Module K V] [Module K W]
  {f : Module.End K U} {g : Module.End K V} {h : Module.End K W}

theorem pow_intertwine {i : U →ₗ[K] V} (he : i ∘ₗ f = g ∘ₗ i) (n : ℕ) :
    i ∘ₗ (f ^ n) = (g ^ n) ∘ₗ i := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← comp_assoc, ih, comp_assoc, he, comp_assoc]

variable [Module.Finite K U] [Module.Finite K V] [Module.Finite K W]

theorem trace_exact {i : U →ₗ[K] V} {p : V →ₗ[K] W}
    (hi : Injective i) (hp : Surjective p) (ex : Exact i p)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) :
    trace K V g = trace K U f + trace K W h := by
  obtain ⟨r₀, hr₀⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  let r := r₀ ∘ₗ (LinearMap.id - s ∘ₗ p)
  have hr : r ∘ₗ i = LinearMap.id := by
    ext x
    change r₀ (i x - s (p (i x))) = x
    rw [ex.apply_apply_eq_zero, map_zero, sub_zero]
    exact DFunLike.congr_fun hr₀ x
  have eq : i ∘ₗ r + s ∘ₗ p = LinearMap.id := by
    ext x
    change i (r₀ (x - s (p x))) + s (p x) = x
    have eq : p (x - s (p x)) = 0 :=
      (map_sub p ..).trans <| sub_eq_zero.mpr (DFunLike.congr_fun hs (p x)).symm
    obtain ⟨u, hu⟩ := (ex _).mp eq
    have hu₀ : r₀ (i u) = u := DFunLike.congr_fun hr₀ u
    rw [← hu, hu₀, hu, sub_add_cancel]
  rw [← id_comp g, ← eq, add_comp, map_add]
  congr 1
  · rw [comp_assoc, trace_comp_comm', comp_assoc, ← ei, ← comp_assoc, hr, id_comp]
  · rw [comp_assoc, ep, trace_comp_comm', comp_assoc, hs, comp_id]

variable [IsAlgClosed K] [CharZero K]

theorem specCycle_exact {i : U →ₗ[K] V} {p : V →ₗ[K] W}
    (hi : Injective i) (hp : Surjective p) (ex : Exact i p)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) :
    specCycle g = specCycle f + specCycle h := by
  apply moment_ext
  intro n
  rw [moment_specCycle, map_add, moment_specCycle, moment_specCycle]
  exact trace_exact hi hp ex (pow_intertwine ei n) (pow_intertwine ep n)

omit [Module.Finite K U] [Module.Finite K V] [IsAlgClosed K] [CharZero K] in
private theorem into_image {i : U →ₗ[K] V} (ei : i ∘ₗ f = g ∘ₗ i) :
    ∀ ⦃x⦄, x ∈ range i → g x ∈ range i := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, DFunLike.congr_fun ei x⟩

theorem specCycle_le_of_injective {i : U →ₗ[K] V} (hi : Injective i)
    (ei : i ∘ₗ f = g ∘ₗ i) : specCycle f ≤ specCycle g := by
  let h := (range i).mapQ (range i) g (into_image ei)
  rw [specCycle_exact (h := h) hi (range i).mkQ_surjective i.exact_map_mkQ_range ei rfl]
  exact le_add_of_nonneg_right (specCycle_nonneg _)

theorem specCycle_le_of_surjective {p : V →ₗ[K] W} (hp : Surjective p)
    (ep : p ∘ₗ g = h ∘ₗ p) : specCycle h ≤ specCycle g := by
  let f : Module.End K (ker p) := g.restrict fun x (hx : p x = 0) =>
    show p (g x) = 0 from (DFunLike.congr_fun ep x).trans (by simp [hx])
  rw [specCycle_exact (f := f) (ker p).subtype_injective hp p.exact_subtype_ker_map rfl ep]
  exact le_add_of_nonneg_left (specCycle_nonneg _)

theorem specCycle_of_bijective {i : U →ₗ[K] V} (hi : Function.Bijective i)
    (ei : i ∘ₗ f = g ∘ₗ i) : specCycle f = specCycle g :=
  le_antisymm (specCycle_le_of_injective hi.1 ei) (specCycle_le_of_surjective hi.2 ei)

omit [Module.Finite K W] in
private theorem image_computation {i : U →ₗ[K] V} {p : V →ₗ[K] W}
    (hi : Injective i) (ex : Exact i p)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) :
    specCycle g = specCycle f + specCycle (h.restrict (into_image ep)) := by
  refine specCycle_exact hi p.surjective_rangeRestrict
    (fun x => ?_) ei (by ext x; exact DFunLike.congr_fun ep x)
  rw [← ex]
  exact Subtype.ext_iff

/-- Bound from left-exact sequence. -/
theorem specCycle_exact_le {i : U →ₗ[K] V} {p : V →ₗ[K] W}
    (hi : Injective i) (ex : Exact i p)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) :
    specCycle g - specCycle f ≤ specCycle h := by
  rw [image_computation hi ex ei ep, add_sub_cancel_left]
  exact specCycle_le_of_injective (range p).subtype_injective rfl

/-- Bound from four-term left-exact sequence. -/
theorem specCycle_exact₄_le {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    {k : Module.End K M}
    {i : U →ₗ[K] V} {p : V →ₗ[K] W} {q : W →ₗ[K] M}
    (hi : Injective i) (ex : Exact i p) (ex' : Exact p q)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) (eq : q ∘ₗ h = k ∘ₗ q) :
    specCycle h - (specCycle g - specCycle f) ≤ specCycle k := by
  rw [image_computation hi ex ei ep, add_sub_cancel_left]
  refine specCycle_exact_le (range p).subtype_injective (fun x => ?_) rfl eq
  rw [ex']
  change x ∈ range p ↔ _
  exact Subtype.range_val.symm ▸ Iff.rfl

theorem specCycle_prod (f : Module.End K U) (g : Module.End K V) :
    specCycle (prodMap f g) = specCycle f + specCycle g := by
  apply moment_ext
  intro n
  rw [moment_specCycle, map_add, moment_specCycle, moment_specCycle, ← trace_prodMap']
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rfl

variable {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module K (M i)] [∀ i, Module.Finite K (M i)]

/-- Direct sum using explicit structure maps. -/
theorem specCycle_sum (s : Finset ι) (k : ∀ i, Module.End K (M i))
    (a : ∀ i, M i →ₗ[K] V) (b : ∀ i, V →ₗ[K] M i)
    (hs : ∑ i ∈ s, a i ∘ₗ b i = LinearMap.id)
    (hb : ∀ i ∈ s, b i ∘ₗ a i = LinearMap.id)
    (ha : ∀ i ∈ s, a i ∘ₗ k i = g ∘ₗ a i) :
    specCycle g = ∑ i ∈ s, specCycle (k i) := by
  apply moment_ext
  intro n
  rw [moment_specCycle, map_sum]
  have he : ∑ i ∈ s, (g ^ n) ∘ₗ (a i ∘ₗ b i) = g ^ n := by
    apply LinearMap.ext
    intro x
    have ht := DFunLike.congr_fun hs x
    rw [LinearMap.sum_apply, id_apply] at ht
    rw [LinearMap.sum_apply]
    simp only [comp_apply, ← map_sum]
    exact congrArg (g ^ n) ht
  rw [← he, map_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [moment_specCycle, ← comp_assoc, ← pow_intertwine (ha i hi),
    trace_comp_comm', ← comp_assoc, hb i hi, id_comp]

theorem specCycle_pi [Fintype ι] (k : ∀ i, Module.End K (M i)) :
    specCycle (piMap k) = ∑ i, specCycle (k i) := by
  classical
  apply specCycle_sum _ _ (single K M) proj
  · apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact sum_single_apply M x
  · intro i _
    apply LinearMap.ext
    intro x
    simp
  · intro i _
    apply LinearMap.ext
    intro x
    funext j
    change Pi.single i (k i x) j = k j (Pi.single i x j)
    by_cases e : j = i
    · subst j; simp
    · simp [e]

end Exact

section Arbitrary

open LinearMap

variable [Field K] [CharZero K] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] [Module.Finite K V] [Module.Finite K W]

theorem charpoly_eq_iff_trace_pow (f : Module.End K V) (g : Module.End K W) :
    f.charpoly = g.charpoly ↔ ∀ n : ℕ, trace K V (f ^ n) = trace K W (g ^ n) := by
  let L := AlgebraicClosure K
  rw [← (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective).eq_iff,
    ← charpoly_baseChange, ← charpoly_baseChange, ← specCycle_inj]
  constructor
  · intro h n
    apply (algebraMap K L).injective
    rw [← trace_baseChange, ← trace_baseChange, baseChange_pow, baseChange_pow,
      ← moment_specCycle, ← moment_specCycle, h]
  · intro h
    apply moment_ext
    intro n
    rw [moment_specCycle, moment_specCycle, ← baseChange_pow, ← baseChange_pow,
      trace_baseChange, trace_baseChange, h]

theorem nilpotent_iff_trace_pow (f : Module.End K V) :
    IsNilpotent f ↔ ∀ n : ℕ, trace K V (f ^ (n + 1)) = 0 := by
  have h0 : IsNilpotent (0 : Module.End K V) := ⟨1, pow_one _⟩
  rw [isNilpotent_iff_charpoly, ← (isNilpotent_iff_charpoly _).mp h0,
    charpoly_eq_iff_trace_pow]
  constructor
  · intro h n
    rw [h, pow_succ, mul_zero, map_zero]
  · rintro h (_ | n)
    · simp
    · rw [h, pow_succ, mul_zero, map_zero]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem matrix_charpoly_eq_iff_trace_pow (A : Matrix m m K) (B : Matrix n n K) :
    A.charpoly = B.charpoly ↔ ∀ i : ℕ, (A ^ i).trace = (B ^ i).trace := by
  rw [← Matrix.charpoly_toLin', ← Matrix.charpoly_toLin', charpoly_eq_iff_trace_pow]
  simp only [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]

theorem matrix_nilpotent_iff_trace_pow (A : Matrix m m K) :
    IsNilpotent A ↔ ∀ i : ℕ, (A ^ (i + 1)).trace = 0 := by
  rw [← IsNilpotent.map_iff Matrix.toLinAlgEquiv'.injective]
  change IsNilpotent (Matrix.toLin' A) ↔ _
  rw [nilpotent_iff_trace_pow]
  simp only [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]

end Arbitrary

end SpecCycle

end BLFour.External.NumberTheory.Transcendence

end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/TracePairing.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Trace test for vanishing on a fiber

For the affine algebra `A` finite free over `k[X]`, pair elements
by taking the trace of the product.

By compatibility of trace with reduction, the elements pairing
into `(X-a)` with everything are exactly those nilpotent modulo
`(X-a)`. We spell out a short proof, using char zero so that
traces of powers detect nilpotence of a matrix. Here
`BLFour.External.NumberTheory.Transcendence.SpecCycle.matrix_nilpotent_iff_trace_pow` already
gives this criterion.
-/

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable {k A : Type*} [Field k] [CommRing A] [Algebra k[X] A]

/-- Reduction mod X-a of a multiplication matrix. It vanishes iff the
corresponding element does, as one sees by applying to 1. -/
lemma eval_leftMul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k[X] A) (a : k) (x : A) :
    (evalRingHom a).mapMatrix (Algebra.leftMulMatrix b x) = 0 ↔
      algebraMap k[X] A (X - C a) ∣ x := by
  rw [RingHom.mapMatrix_apply]
  constructor
  · intro h
    change ∃ y, x = _ * y
    simp_rw [← Algebra.smul_def]
    rw [exists_smul_iff b]
    intro i
    rw [dvd_iff_isRoot]
    change (evalRingHom a) _ = 0
    rw [← mul_one x, ← congrFun (Algebra.leftMulMatrix_mulVec_repr b x 1) i,
      RingHom.map_mulVec, h, Matrix.zero_mulVec, Pi.zero_apply]
  · rintro ⟨y, rfl⟩
    rw [← Algebra.smul_def, map_smul]
    ext i j
    simp

variable [CharZero k] [Module.Free k[X] A] [Module.Finite k[X] A]

lemma trace_pow_test (a : k) (x : A) :
    (∀ i : ℕ, X - C a ∣ Algebra.trace k[X] A (x ^ (i + 1))) ↔
    ∃ n : ℕ, algebraMap k[X] A (X - C a) ∣ x ^ n := by
  classical
  let b := Module.Free.chooseBasis k[X] A
  simp_rw [← eval_leftMul_eq_zero b, map_pow]
  rw [← IsNilpotent, BLFour.External.NumberTheory.Transcendence.SpecCycle.matrix_nilpotent_iff_trace_pow]
  simp_rw [Algebra.trace_eq_matrix_trace b, dvd_iff_isRoot]
  change (∀ i, (evalRingHom a) _ = 0) ↔ _
  simp_rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow]

theorem trace_test (a : k) (x : A) :
    (∀ y : A, X - C a ∣ Algebra.traceForm k[X] A x y) ↔
    ∃ n : ℕ, algebraMap k[X] A (X - C a) ∣ x ^ n := by
  constructor
  · intro h
    exact (trace_pow_test a x).mp fun i => by
      rw [pow_succ']
      exact h (x ^ i)
  · rintro ⟨n, hn⟩ y
    have h : algebraMap k[X] A (X - C a) ∣ (x * y) ^ n := by
      rw [mul_pow]
      exact dvd_mul_of_dvd_left hn _
    rw [Algebra.traceForm_apply]
    simpa using (trace_pow_test a (x * y)).mpr ⟨n, h⟩ 0

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Transcendence/Groups/Affine/Null.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


noncomputable section

namespace BLFour.External.NumberTheory.Transcendence.Groups

/-! ## Algebraic Nullstellensatz -/

section

variable (k K : Type*) [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- Maximal ideals are realized as kernels over an algebraically closed field. -/
theorem exists_algHom_ker {m : Ideal A} (hm : m.IsMaximal) :
    ∃ φ : A →ₐ[k] K, RingHom.ker φ = m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let i : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨i.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun x => ?_⟩
  exact (map_eq_zero_iff _ i.injective).trans Ideal.Quotient.eq_zero_iff_mem

/-- Nullstellensatz: membership in the radical can be tested on points. -/
theorem mem_radical_iff_forall_algHom {I : Ideal A} {a : A} :
    a ∈ I.radical ↔ ∀ φ : A →ₐ[k] K, I ≤ RingHom.ker φ → φ a = 0 := by
  constructor
  · intro ha φ hφ
    change a ∈ RingHom.ker φ
    rw [← (RingHom.ker_isPrime φ).radical]
    exact Ideal.radical_mono hφ ha
  · intro h
    have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨hle, hm⟩
    obtain ⟨φ, rfl⟩ := exists_algHom_ker k K hm
    exact h φ hle

theorem eq_zero_of_forall_algHom [IsReduced A] {a : A}
    (h : ∀ φ : A →ₐ[k] K, φ a = 0) : a = 0 := by
  have ha : a ∈ (⊥ : Ideal A).radical :=
    (mem_radical_iff_forall_algHom k K).mpr fun φ _ => h φ
  rw [Ideal.isRadical_bot.radical] at ha
  exact ha

end

end BLFour.External.NumberTheory.Transcendence.Groups

end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/FiberDimension.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Functions vanishing on one fiber

Fix a finite free affine algebra over `k[X]` and one of its fibers
`X=a`. Consider the ideal of functions vanishing at all points of
that fiber, or equivalently (by Nullstellensatz and the trace test),
the ideal of elements pairing into `(X-a)` with everything. Its
image in the reduction of the algebra has dimension the fiber deficit.

Here we use the algebraic Nullstellensatz in `Groups.Affine.Null`
and Mathlib's linear independence of characters.
-/

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable {k A : Type*} [Field k] [CommRing A]
  [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]

lemma map_parameter (a : k) (f : A →ₐ[k] k) :
    f (algebraMap k[X] A (X - C a)) = 0 ↔ f ∈ fiber A a := by
  rw [map_sub, map_sub, show C a = algebraMap k k[X] a from rfl,
    ← IsScalarTower.algebraMap_apply, f.commutes, sub_eq_zero]
  rfl

variable [CharZero k] [IsAlgClosed k]
  [Module.Free k[X] A] [Module.Finite k[X] A]

lemma trace_mem_iff (a : k) (x : A) :
    (∀ y : A, X - C a ∣ Algebra.traceForm k[X] A x y) ↔
    ∀ f : fiber A a, f.val x = 0 := by
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  rw [trace_test]
  simp_rw [← Ideal.mem_span_singleton]
  rw [← Ideal.mem_radical_iff, BLFour.External.NumberTheory.Transcendence.Groups.mem_radical_iff_forall_algHom k k]
  simp_rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    RingHom.mem_ker, map_parameter, Subtype.forall]

theorem fiber_dimension {ι : Type*} [Fintype ι] (b : Basis ι k[X] A) (a : k) :
    (fiber A a).Finite ∧ ∃ W : Submodule k (ι → k),
      (fiber A a).ncard + finrank k W = finrank k[X] A ∧
      ∀ x, red b a x ∈ W ↔ ∀ y, X - C a ∣ Algebra.traceForm k[X] A x y := by
  classical
  -- Descend each evaluation functional f to the reduction.
  have he (f : fiber A a) : ∃ φ, (red b a).dualMap φ = f.val.toLinearMap := by
    rw [← LinearMap.mem_range, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      Submodule.mem_dualAnnihilator]
    intro x hx
    rw [LinearMap.mem_ker, red_eq_zero] at hx
    obtain ⟨y, rfl⟩ := hx
    change f.val _ = _
    rw [Algebra.smul_def, map_mul, (map_parameter a f.val).mpr f.property, zero_mul]
  choose φ hφ using he
  have hli : LinearIndependent k φ := by
    apply LinearIndependent.of_comp (red b a).dualMap
    rw [Function.comp_def, funext hφ]
    exact (linearIndependent_algHom_toLinearMap k A k).comp _ Subtype.val_injective
  have hfin := hli.finite
  let := Fintype.ofFinite (fiber A a)
  refine ⟨Set.finite_coe_iff.mp hfin,
    (Submodule.span k (Set.range φ)).dualCoannihilator, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      ← finrank_span_eq_card hli, Subspace.finrank_add_finrank_dualCoannihilator_eq]
    rw [Module.finrank_fintype_fun_eq_card, finrank_eq_card_basis b]
  · intro x
    rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span, Set.mem_ofPred_eq,
      Set.forall_mem_range, trace_mem_iff]
    change (∀ f, ((red b a).dualMap (φ f)) x = 0) ↔ _
    simp_rw [hφ]
    rfl

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/FiniteCokernel.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Finite-dimensional trace defect

The trace embedding of the affine algebra into its dual has full
rank over the polynomial ring, so the trace cokernel is a finite
torsion module and in particular finite dimensional over the
constants. This part doesn't need smoothness or algebraic closure.
-/

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable (k : Type*) [Field k]

-- Compare similar use of Smith coefficients for ideals in
-- Mathlib.LinearAlgebra.FreeModule.Norm.
lemma finite_quotient {D : Type*} [AddCommGroup D] [Module k D] [Module k[X] D]
    [IsScalarTower k k[X] D]
    {ι : Type*} [Finite ι] (b : Basis ι k[X] D)
    (M : Submodule k[X] D) (h : finrank k[X] M = finrank k[X] D) :
    Module.Finite k (D ⧸ M) := by
  have : ∀ i, Module.Finite k (k[X] ⧸ Ideal.span {Submodule.smithNormalFormCoeffs b h i}) :=
    fun i => (AdjoinRoot.powerBasis (Submodule.smithNormalFormCoeffs_ne_zero b h i)).finite
  exact Module.Finite.equiv ((M.quotientEquivPiSpan b h).symm.restrictScalars k)

variable (A : Type*) [CharZero k] [CommRing A] [IsDomain A]
variable [Algebra k[X] A] [Module.Free k[X] A] [Module.Finite k[X] A]

theorem injective_traceForm : Function.Injective (Algebra.traceForm k[X] A) := by
  refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
  by_contra hx
  obtain ⟨p, hp, y, hy⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := k[X]) x).exists_ne_zero_dvd
      (mem_nonZeroDivisors_of_ne_zero hx)
  have h' := DFunLike.congr_fun h y
  rw [Algebra.traceForm_apply, ← hy, Algebra.trace_algebraMap, nsmul_eq_mul] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') hp h'

theorem finite_coker : Module.Finite k (Coker k A) := by
  let b := Module.Free.chooseBasis k[X] A
  apply finite_quotient k b.dualBasis
  rw [LinearMap.finrank_range_of_inj (injective_traceForm k A)]
  exact b.toDualEquiv.finrank_eq

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/Eigenspaces.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Eigenspaces on the cokernel of the trace pairing

Fix `p = X - a`. For an element `x` of the affine algebra vanishing on
the fiber, its image in the dual module is divisible by `p`.
The quotient defines a class in the `a`-eigenspace for the action of
`X` on the trace cokernel. Every class in that eigenspace arises
this way, with `x` uniquely determined modulo `p`. Thus the eigenspace
dimension is exactly the fiber deficit.
-/

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

section Snake

variable {k A D V C : Type*} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup D] [Module k D]
  [AddCommGroup V] [Module k V] [AddCommGroup C] [Module k C]

/-- Dimension count via a linear relation. Map `x:A` to `V` and
`y:D` to `C`, as `(x, y)` runs over the graph `f x = p y`. -/
lemma finrank_eq_of_relation
    (f : A →ₗ[k] D) (p : D →ₗ[k] D) (r : A →ₗ[k] V) (q : D →ₗ[k] C)
    (W : Submodule k V) (E : Submodule k C)
    (rs : Function.Surjective r) (qs : Function.Surjective q)
    (hW : ∀ x, r x ∈ W ↔ ∃ y, f x = p y)
    (hE : ∀ y, q y ∈ E ↔ ∃ x, f x = p y)
    (hker : ∀ x y, f x = p y → (r x = 0 ↔ q y = 0)) :
    finrank k W = finrank k E := by
  let G := LinearMap.eqLocus (f ∘ₗ LinearMap.fst k A D) (p ∘ₗ LinearMap.snd k A D)
  let l := r ∘ₗ LinearMap.fst k A D ∘ₗ G.subtype
  let u := q ∘ₗ LinearMap.snd k A D ∘ₗ G.subtype
  have hr : W = l.range := by
    ext v
    constructor
    · obtain ⟨x, rfl⟩ := rs v
      intro hx
      obtain ⟨y, hy⟩ := (hW x).mp hx
      exact ⟨⟨(x, y), hy⟩, rfl⟩
    · rintro ⟨⟨⟨x, y⟩, e⟩, rfl⟩
      exact (hW x).mpr ⟨y, e⟩
  have hq : E = u.range := by
    ext c
    constructor
    · obtain ⟨y, rfl⟩ := qs c
      intro hy
      obtain ⟨x, hx⟩ := (hE y).mp hy
      exact ⟨⟨(x, y), hx⟩, rfl⟩
    · rintro ⟨⟨⟨x, y⟩, e⟩, rfl⟩
      exact (hE y).mpr ⟨x, e⟩
  have hk : l.ker = u.ker := Submodule.ext fun z => hker z.val.1 z.val.2 z.property
  rw [hr, hq, ← l.quotKerEquivRange.finrank_eq, ← u.quotKerEquivRange.finrank_eq, hk]

end Snake

variable {k A : Type*} [Field k] [CommRing A] [Algebra k[X] A]

/-- `X` acting on trace cokernel. -/
noncomputable def T (k A : Type*) [Field k] [CommRing A] [Algebra k[X] A] :
    End k (Coker k A) :=
  X (R := k) • LinearMap.id

/-- `T - a` acts by `X-a`. -/
lemma T_sub_smul_one (a : k) (c : Coker k A) :
    (T k A - a • 1) c = (X - C a) • c := by
  change (X : k[X]) • c - a • c = _
  rw [sub_smul, show C a = algebraMap k k[X] a from rfl, algebraMap_smul]

lemma mem_mode (a : k) (c : Coker k A) :
    c ∈ (T k A).eigenspace a ↔ (X - C a) • c = 0 := by
  rw [End.mem_eigenspace_iff, ← T_sub_smul_one]
  exact sub_eq_zero.symm

variable (A) [CharZero k] [IsAlgClosed k] [IsDomain A] [Algebra k A]
  [IsScalarTower k k[X] A] [Module.Free k[X] A] [Module.Finite k[X] A]

/-- The fiber deficit equals the dimension of the corresponding eigenspace. -/
theorem single_mode (a : k) :
    (fiber A a).Finite ∧
      (fiber A a).ncard + finrank k ((T k A).eigenspace a) = finrank k[X] A := by
  classical
  let b := Module.Free.chooseBasis k[X] A
  obtain ⟨hfin, W, hrank, hW⟩ := fiber_dimension b a
  suffices hh : finrank k W = finrank k ((T k A).eigenspace a) from
    ⟨hfin, hh ▸ hrank⟩
  let f := Algebra.traceForm k[X] A
  let q : Dual k[X] A →ₗ[k[X]] Coker k A := f.range.mkQ
  have hq (l : Dual k[X] A) : q l = 0 ↔ ∃ x, f x = l := Submodule.Quotient.mk_eq_zero _
  refine finrank_eq_of_relation (f.restrictScalars k) ((X - C a) • LinearMap.id)
    (red b a) (q.restrictScalars k) _ _
    (red_surjective b a) (Submodule.mkQ_surjective f.range) ?_ ?_ ?_
  · intro x
    rw [hW]
    constructor
    · exact exists_smul_dual b (X - C a) (f x)
    · rintro ⟨l, hl⟩ y
      change f x = (X - C a) • l at hl
      rw [hl]
      exact dvd_mul_right _ _
  · intro l
    rw [mem_mode]
    change (X - C a) • q l = 0 ↔ _
    rw [← q.map_smul, hq]
    rfl
  · intro x l h
    change f x = (X - C a) • l at h
    change _ ↔ q l = 0
    rw [red_eq_zero, hq]
    constructor
    · rintro ⟨y, rfl⟩
      rw [f.map_smul] at h
      exact ⟨y, smul_right_injective _ (X_sub_C_ne_zero _) h⟩
    · rintro ⟨y, rfl⟩
      rw [← f.map_smul] at h
      exact ⟨y, injective_traceForm k A h⟩

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/Divisibility.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# A divisibility test on a regular curve

We isolate a small bit of ideal theory needed to bound the poles in the
dual lattice. In a noetherian domain with principal cotangent spaces
at maximal ideals, localization at each such ideal makes divisibility
total. We package this to test `p ∣ x` on a curve using its opposite
quotient ideal. It suffices that all `s` with `x ∣ s * p` vanish on `p`.

This formulation avoids globally choosing uniformizers. Locally we use
Nakayama and standard DVR theory from
`Mathlib.RingTheory.DiscreteValuationRing.TFAE`.
-/

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

open IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

lemma isValuationRing [IsLocalRing A] {z : A}
    (hz : maximalIdeal A = Ideal.span {z} ⊔ maximalIdeal A ^ 2) :
    ValuationRing A := by
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 2 5).mpr
  refine ⟨z, le_antisymm ?_ (le_sup_left.trans hz.ge)⟩
  rw [pow_two] at hz
  exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
    (by rw [← Ideal.jacobson_bot]; exact maximalIdeal_le_jacobson _) hz.le

/-- If `x ∣ s * p` only for `s` vanishing along `p`, then `p ∣ x`. -/
theorem dvd_of_colon
    (hA : ∀ m : Ideal A, m.IsMaximal → ∃ z ∈ m, m = Ideal.span {z} ⊔ m ^ 2)
    (p x : A) (h : ∀ s : A, x ∣ s * p → ∃ n : ℕ, p ∣ s ^ n) :
    p ∣ x := by
  apply Ideal.mem_span_singleton.mp
  refine Ideal.mem_of_localization_maximal fun m hm => ?_
  let B := Localization.AtPrime m
  let f := algebraMap A B
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  change f p ∣ f x
  have : ValuationRing B := by
    obtain ⟨z, -, hz⟩ := hA m hm
    apply isValuationRing (z := f z)
    simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_pow,
      IsLocalization.AtPrime.map_eq_maximalIdeal] using congrArg (Ideal.map (algebraMap A B)) hz
  rcases ValuationRing.dvd_total (f p) (f x) with d | d
  · exact d
  have hmem : f p ∈ Ideal.map f (Ideal.span {x}) := by
    rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  obtain ⟨s, hs, hs'⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl B _ p).mp hmem
  obtain ⟨n, hn⟩ := h s (Ideal.mem_span_singleton.mp hs')
  exact (map_dvd f hn).trans (IsLocalization.map_units B
    (⟨_, m.primeCompl.pow_mem hs n⟩ : m.primeCompl)).dvd

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/Semisimplicity.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Regularity and simple poles

Let `p=X-a`. We must exclude a dual element whose product with `p`
is not in the trace lattice, but whose product with `p²` is. In fact
if this latter product is given by `x ∈ A`, then `x` is divisible by
`p`. To see this by `dvd_of_colon`, just check that every element `s`
with `x` dividing `p*s` vanishes on the fiber. Indeed, `p*s` pairs
into `(p²)` with everything, so `s` pairs into `(p)` with everything,
as required.
-/

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable {k A : Type*} [Field k] [CharZero k]
  [CommRing A] [IsDomain A] [Algebra k[X] A]
  [Module.Free k[X] A] [Module.Finite k[X] A]

lemma exists_smul_of_traceForm_eq (h : HasCyclicCotangentSpaces A) (a : k) (x : A)
    (l : Dual k[X] A)
    (hx : Algebra.traceForm k[X] A x = (X - C a) • (X - C a) • l) :
    ∃ y, x = (X - C a) • y := by
  have := IsNoetherianRing.of_finite k[X] A
  simp_rw [Algebra.smul_def]
  refine dvd_of_colon h (algebraMap k[X] A (X - C a)) x ?_
  rintro s ⟨b, hb⟩
  rw [mul_comm, ← Algebra.smul_def] at hb
  refine (trace_test a s).mp fun z => ?_
  have hval := DFunLike.congr_fun hx (b * z)
  change (Algebra.trace k[X] A) (x * (b * z)) =
    (X - C a) * ((X - C a) * l (b * z)) at hval
  rw [← mul_assoc, ← hb, smul_mul_assoc, map_smul, smul_eq_mul] at hval
  exact ⟨l (b * z), mul_left_cancel₀ (X_sub_C_ne_zero _) hval⟩

lemma kill_first (h : HasCyclicCotangentSpaces A) (a : k) (c : Coker k A)
    (hc : (X - C a) • (X - C a) • c = 0) :
    (X - C a) • c = 0 := by
  let f := Algebra.traceForm k[X] A
  obtain ⟨l, rfl⟩ := f.range.mkQ_surjective c
  rw [← map_smul, ← map_smul] at hc
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hc
  obtain ⟨x, hx⟩ := hm
  obtain ⟨y, rfl⟩ := exists_smul_of_traceForm_eq h a x l hx
  rw [map_smul] at hx
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ⟨y, smul_right_injective _ (X_sub_C_ne_zero _) hx⟩

theorem gen_eq (h : HasCyclicCotangentSpaces A) (a : k) :
    (T k A).maxGenEigenspace a = (T k A).eigenspace a := by
  refine le_antisymm (fun c hc => ?_) End.eigenspace_le_maxGenEigenspace
  rcases (End.mem_maxGenEigenspace _ _ _).mp hc with ⟨n, hn⟩
  rw [End.mem_eigenspace_iff]
  suffices (T k A - a • 1) c = 0 from sub_eq_zero.mp this
  clear hc
  induction n generalizing c with
  | zero =>
    have : c = 0 := by simpa using hn
    rw [this, map_zero]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at hn
    have h2 := ih _ hn
    rw [T_sub_smul_one, T_sub_smul_one] at h2
    rw [T_sub_smul_one]
    exact kill_first h a _ h2

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/LocalBound.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Local trace count
-/

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

theorem fiber_defect_bound : FiberDefectBound := by
  intro k A _ _ _ _ _ _ _ _ _ _ N h hN
  classical
  have := finite_coker k A
  let m := (LinearMap.charpoly (T k A)).roots
  have hd (a : k) : (fiber A a).ncard + m.count a = N := by
    rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq, gen_eq h]
    exact (single_mode A a).2.trans hN
  have hc : m.card = finrank k (Coker k A) :=
    IsAlgClosed.card_roots_eq_natDegree.trans (LinearMap.charpoly_natDegree _)
  refine ⟨⟨fun a => (single_mode A a).1, fun a => Nat.le.intro (hd a), ?_⟩,
    inferInstance, m.toFinset, ?_⟩
  · exact m.toFinset.eventually_cofinite_notMem.mono fun a ha => by
      simpa [Multiset.count_eq_zero.mpr (show a ∉ m by simpa using ha)] using hd a
  · rw [← hc, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_le_sum fun a _ => Nat.le_sub_of_add_le' (hd a).le

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz.Local

end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/ABC/Curve/Hurwitz/AffineBound.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Affine Hurwitz bound
-/

namespace BLFour.External.NumberTheory.ABC.Curve.Hurwitz

theorem affine_hurwitz_bound : AffineHurwitzBound :=
  hurwitz_of_fiberDefects Local.fiber_defect_bound

end BLFour.External.NumberTheory.ABC.Curve.Hurwitz

end
end
