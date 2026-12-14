import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part073Phase
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part077Rank
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part086FormalHeight
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part090Kaehler
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part000Arcs
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part066Transport
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part077Rigidity
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Osculation.Operators
section

/-!
# Tests for rational-linear operators

Row conditions distinguish scalar operators among semilinear ones. Alternating sums over
cubes bound the differential order. Both are used in `TestFamily.finite_force`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open PowerSeries

variable {K : IntermediateField ℚ ℂ}
variable {n : Type*}

abbrev Operator (K : IntermediateField ℚ ℂ) (n : Type*) :=
  (n → PowerSeries K) →ₗ[ℚ] (n → (PowerSeries ℂ))

def lift : (PowerSeries K) →+* (PowerSeries ℂ) :=
  PowerSeries.map (algebraMap K ℂ)

def constant (v : n → (PowerSeries ℂ)) (i : n) : ℂ :=
  constantCoeff (v i)

structure TestFamily (K : IntermediateField ℚ ℂ) (n : Type*) (m : ℕ) where
  /-- Eye tests allowed (input, output-check row). -/
  eye : Set ((n → PowerSeries K) × (n → (PowerSeries ℂ)))
  smul : ∀ {v r}, (v,r) ∈ eye → ∀ a : PowerSeries K, (a • v,r) ∈ eye
  /-- Slopes for cube tests. -/
  slopes : Set (PowerSeries K)
  rich : ∀ k : K, ∃ a ∈ slopes, constantCoeff a = k
  localParameter : ∃ a ∈ slopes, constantCoeff (-1-a) = 0 ∧ coeff 1 (-1-a) = 1

variable {m : ℕ} {τ : TestFamily K n m}

inductive TestFamily.Test (τ : TestFamily K n m)
  | eye (v : n → PowerSeries K) (r : n → (PowerSeries ℂ)) (ok : (v,r) ∈ τ.eye)
  | cube (v : n → PowerSeries K) (a : Fin (m+1) → PowerSeries K) (ok : ∀ i, a i ∈ τ.slopes)

def cubeInput {q : ℕ} (v : n → (PowerSeries K)) (a : Fin q → (PowerSeries K)) (u : Fin q → Bool) : n → (PowerSeries K) :=
  (∏ i, if u i then a i else 1) • v

def cubeRow {q : ℕ} (a : Fin q → (PowerSeries K)) (u : Fin q → Bool) : (PowerSeries ℂ) :=
  ∏ i, if u i then 1 else -lift (a i)

variable [Fintype n]

def TestFamily.Test.holds (T : Operator K n) : τ.Test → Prop
  | .eye v r _ => r ⬝ᵥ T v = 0
  | .cube v a _ => ∑ u, cubeRow a u • T (cubeInput v a u) = 0

def TestFamily.Detects (τ : TestFamily K n m) : Prop :=
  ∀ T : Operator K n,
    (∀ (a : (PowerSeries K)) v, T (a • v) = lift a • T v) →
    (∀ v r, (v,r) ∈ τ.eye → r ⬝ᵥ T v = 0) →
    ∃ b : (PowerSeries ℂ), ∀ v, T v = b • (lift ∘ v)

def coord {ι : Type*} (z : ι → K) : Option ι → (PowerSeries K)
  | none => X
  | some i => C (z i)

structure Coords (K : IntermediateField ℚ ℂ) (n ι : Type*) where
  z : ι → K
  basis : IsTranscendenceBasis ℚ z
  op : Option ι → Module.End ℚ (n → PowerSeries K)
  deriv : ∀ i (a : PowerSeries K), ∃ b : PowerSeries K, ∀ v,
    op i (a • v) = a • op i v + b • v
  self : ∀ i v, op i (coord z i • v) = coord z i • op i v + v
  apart : ∀ i j, i ≠ j → ∀ v, op i (coord z j • v) = coord z j • op i v

variable {ι : Type*}

def Coords.word (c : Coords K n ι) : List (Option ι) → Module.End ℚ (n → (PowerSeries K))
  | [] => .id
  | i :: w => (c.op i).comp (c.word w)

end OAI.NumberTheory.Transcendence.Schanuel.Osculation

end
end

-- OAI.NumberTheory.Transcendence.Shared.FilterAverage
section

/-! # Averaging along a filter

Given a proper filter, construct averaging linear maps on all families
of vectors (finite-dimensional target space), commuting with all linear
maps and picking out the eventual value on eventually constant families.
This is algebraic only. Useful to solve systems of linear equations for
vectors in possibly infinitely many different finite-dimensional spaces:
if for each finite set of constraints we have some solution on those,
averaging over the finite sets gives a simultaneous solution.
-/

open Filter

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {ι : Type*} (F : Filter ι) [NeBot F] (K : Type*) [Field K]

private theorem exists_scalarAverage :
    ∃ A : (ι → K) →ₗ[K] K, ∀ (f : ι → K) (c : K), (∀ᶠ i in F, f i = c) → A f = c := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := Germ F K))
  let π : (ι → K) →ₗ[K] Germ F K := ⟨⟨fun f => ↑f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨L.comp π, fun f c h => ?_⟩
  have : π f = c • 1 := by
    exact Germ.coe_eq (g := fun _ => c • 1) |>.mpr <| by simpa [EventuallyEq] using h
  rw [LinearMap.comp_apply, this, map_smul, hL, smul_eq_mul, mul_one]

private def scalarAverage := (exists_scalarAverage F K).choose

variable {V W : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

private theorem exists_average (f : ι → V) :
    ∃ v, ∀ φ : V →ₗ[K] K, φ v = scalarAverage F K (fun i => φ (f i)) := by
  let test : Module.Dual K V →ₗ[K] (ι → K) :=
    ⟨⟨fun φ i => φ (f i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact ⟨(Module.evalEquiv K V).symm ((scalarAverage F K).comp test),
    fun φ => Module.apply_evalEquiv_symm_apply ..⟩

private theorem dual_ext {v w : V} (h : ∀ φ : V →ₗ[K] K, φ v = φ w) : v = w :=
  (Module.evalEquiv K V).injective <| LinearMap.ext h

section

/-- Algebraic averaging along a proper filter, natural in finite-dimensional vector spaces.
For an improper filter, any family would have every possible eventual value; we do not
define that case. -/
def filterAverage : (ι → V) →ₗ[K] V where
  toFun f := (exists_average F K f).choose
  map_add' f g := by
    apply dual_ext K
    intro φ
    rw [map_add, (exists_average ..).choose_spec, (exists_average ..).choose_spec,
      (exists_average ..).choose_spec, ← map_add]
    exact congrArg _ (funext fun i => map_add φ (f i) (g i))
  map_smul' c f := by
    apply dual_ext K
    intro φ
    rw [RingHom.id_apply, map_smul, (exists_average ..).choose_spec,
      (exists_average ..).choose_spec, ← map_smul]
    exact congrArg _ (funext fun i => map_smul φ c (f i))

theorem map_filterAverage (p : V →ₗ[K] W) (f : ι → V) :
    p (filterAverage F K f) = filterAverage F K (fun i => p (f i)) :=
  dual_ext K fun φ =>
    ((exists_average F K f).choose_spec (φ.comp p)).trans
      ((exists_average F K (fun i => p (f i))).choose_spec φ).symm

theorem filterAverage_eq {f : ι → V} {v : V} (h : ∀ᶠ i in F, f i = v) :
    filterAverage F K f = v :=
  dual_ext K fun φ =>
    ((exists_average F K f).choose_spec φ).trans
      ((exists_scalarAverage F K).choose_spec _ _ (h.mono fun _ => congrArg φ))

theorem filterAverage_const (c : V) : filterAverage F K (fun _ => c) = c :=
  filterAverage_eq F K (Eventually.of_forall fun _ => rfl)

theorem filterAverage_congr {f g : ι → V} (h : ∀ᶠ i in F, f i = g i) :
    filterAverage F K f = filterAverage F K g := by
  rw [← sub_eq_zero, ← map_sub]
  exact filterAverage_eq F K (h.mono fun _ => sub_eq_zero.mpr)

end

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests
section

/-!
# Path tests and logarithmic slopes

The type `PathTest` describes moving-endpoint tests and cube tests. The formal slope
`logSlope b` is the series for `log (1 + bX) / log (1 + X)`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open Matrix PowerSeries Curves.FormalHol

section
variable {K L : Type*} [Field K] [Field L]

def logLine (b : K) : K⟦X⟧ :=
  prim (C b * Ring.inverse (1 + C b * X))

lemma constant_logLine (b : K) : constantCoeff (logLine b) = 0 := constantCoeff_prim _

private lemma unitLine (b : K) : IsUnit (1 + C b * X) := by
  rw [isUnit_iff_constantCoeff]; simp

private lemma line0 (b : K) : constantCoeff (Ring.inverse (1 + C b * X)) = 1 := by
  simpa using congrArg constantCoeff (Ring.inverse_mul_cancel _ (unitLine b))

private lemma line1 (b : K) : coeff 1 (Ring.inverse (1 + C b * X)) = -b := by
  have h := congrArg (coeff 1) (Ring.inverse_mul_cancel _ (unitLine b))
  rw [coeff_one_mul,line0] at h
  simpa [eq_neg_iff_add_eq_zero] using h

lemma coeff_one_logLine (b : K) : coeff 1 (logLine b) = b := by
  rw [logLine, coeff_succ_prim _ 0]; simp [line0]

lemma coeff_two_logLine (b : K) : coeff 2 (logLine b) = b * (-b) / 2 := by
  rw [logLine, coeff_succ_prim _ 1, coeff_C_mul, line1]
  norm_num

lemma logLine_one_ne_zero : logLine (1:K) ≠ 0 := by
  intro h
  have g := coeff_one_logLine (1:K)
  rw [h,map_zero] at g
  exact zero_ne_one g

lemma map_logLine (f : K →+* L) (b : K) : PowerSeries.map f (logLine b) = logLine (f b) := by
  rw [logLine,map_prim,map_mul,map_C,logLine]
  congr 2
  apply (unitLine (f b)).mul_left_inj.mp
  rw [Ring.inverse_mul_cancel _ (unitLine _)]
  simpa using congrArg (PowerSeries.map f) (Ring.inverse_mul_cancel _ (unitLine b))

def logFactor (b : K) : K⟦X⟧ := mk fun i => coeff (i+1) (logLine b)

lemma constant_logFactor (b : K) : constantCoeff (logFactor b) = b := by
  rw [← coeff_zero_eq_constantCoeff_apply,logFactor,coeff_mk,coeff_one_logLine]

lemma coeff_one_logFactor (b : K) : coeff 1 (logFactor b) = b * (-b) / 2 := by
  rw [logFactor,coeff_mk]
  exact coeff_two_logLine _

lemma logLine_eq (b : K) : logLine b = X * logFactor b := by
  simpa [constant_logLine,logFactor] using sub_const_eq_X_mul_shift (logLine b)

lemma logFactor_one_unit : IsUnit (logFactor (1:K)) := by
  rw [isUnit_iff_constantCoeff,constant_logFactor]; exact isUnit_one

def logSlope (b : K) : K⟦X⟧ := logFactor b * Ring.inverse (logFactor 1)

lemma logSlope_mul_logFactor (b : K) : logSlope b * logFactor 1 = logFactor b := by
  rw [logSlope, mul_assoc,Ring.inverse_mul_cancel _ logFactor_one_unit,mul_one]

lemma logSlope_mul (b : K) : logSlope b * logLine 1 = logLine b := by
  rw [logLine_eq 1, mul_left_comm, logSlope_mul_logFactor, ← logLine_eq]

lemma constant_logSlope (b : K) : constantCoeff (logSlope b) = b := by
  simpa [constant_logFactor] using congrArg constantCoeff (logSlope_mul_logFactor b)

lemma coeff_one_logSlope (b : K) : coeff 1 (logSlope b) = (b - b^2) / 2 := by
  have h := congrArg (coeff 1) (logSlope_mul_logFactor b)
  rw [coeff_one_mul,constant_logFactor,mul_one,coeff_one_logFactor,constant_logSlope,coeff_one_logFactor] at h
  rw [← eq_sub_iff_add_eq] at h
  rw [h]
  ring

lemma map_logSlope (f : K →+* L) (b : K) : PowerSeries.map f (logSlope b) = logSlope (f b) := by
  apply mul_right_cancel₀ logLine_one_ne_zero
  rw [logSlope_mul]
  simpa [map_logLine] using congrArg (PowerSeries.map f) (logSlope_mul b)

lemma logSlope_zero : logSlope (0:K) = 0 := by
  apply mul_right_cancel₀ logLine_one_ne_zero
  rw [logSlope_mul,zero_mul,logLine,map_zero,zero_mul]
  ext (_|n) <;> simp [coeff_succ_prim, constantCoeff_prim]

end

/-- Either eye (`eye = some a`) or cube test (`eye = none`). -/
structure PathTest (K : IntermediateField ℚ ℂ) (I α : Type*) (m : ℕ) where
  v : I → K⟦X⟧
  b : Fin (m+1) → K
  eye : Option α

namespace PathTest

variable {K : IntermediateField ℚ ℂ} {I α : Type*} {m : ℕ}

def input (s : PathTest K I α m) (u : Fin (m+1) → Bool) : I → K⟦X⟧ :=
  cubeInput s.v (logSlope ∘ s.b) u

lemma input_false (s : PathTest K I α m) : s.input (fun _ => false) = s.v := by
  simp [input, cubeInput]

variable [Fintype I]

def good (s : PathTest K I α m) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ) : Prop :=
  ∀ a, s.eye = some a → s.b = 0 ∧ ∀ i, 0 < deg i → (H a *ᵥ s.v) i = 0

def accept (s : PathTest K I α m) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ)
    (w : (Fin (m+1) → Bool) → I → ℂ⟦X⟧) : Prop :=
  match s.eye with
  | some a => ∀ i, m < deg i → ((H a).map Osculation.lift *ᵥ w (fun _ => false)) i = 0
  | none => ∑ u, cubeRow (logSlope ∘ s.b) u • w u = 0

def pass (s : PathTest K I α m) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ)
    (T : Operator K I) : Prop :=
  s.accept H deg (T ∘ s.input)

end PathTest

/-- Finite forcing on screens. -/
def FiniteTests {K : IntermediateField ℚ ℂ} {I α : Type*} [Fintype I] (m : ℕ)
    (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ) (e : I → K⟦X⟧)
    (target : (I → ℂ) → Prop) : Prop :=
  ∃ F : Finset (PathTest K I α m), (∀ s ∈ F, s.good H deg) ∧
    ∀ T : Operator K I, (∀ s ∈ F, s.pass H deg T) → target (constant (T e))

end OAI.NumberTheory.Transcendence.Schanuel.Osculation

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Osculation.Commutators
section

/-!
# Finite tests for osculation

Following §M of the Schanuel manuscript, use iterated commutators with multiplication to
bound the differential order of a rational-linear operator. The highest commutators
satisfy the same row constraints as the operator. When the row constraints detect
scalars, subtracting a linear combination of connection words lowers the order.

Linear compactness then gives `TestFamily.finite_force`. At a fixed input, finitely many
constraints suffice to force the constant coefficient of the output into any subspace
containing the corresponding outputs of the connection words.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open PowerSeries

variable {K : IntermediateField ℚ ℂ}
variable {n : Type*}

def scalarOp (a : (PowerSeries K)) : Module.End ℚ (n → (PowerSeries K)) := a • LinearMap.id

def mulComm (a : (PowerSeries K)) : Operator K n →ₗ[(PowerSeries ℂ)] Operator K n where
  toFun T := T.comp (scalarOp a) - lift a • T
  map_add' T S := by rw [LinearMap.add_comp, smul_add, add_sub_add_comm]
  map_smul' b T := by rw [RingHom.id_apply,LinearMap.smul_comp, smul_sub, smul_comm b (lift a)]

lemma mulComm_def (a : (PowerSeries K)) (T : Operator K n) (v) : mulComm a T v = T (a • v) - lift a • T v := rfl

lemma mulComm_comm (a b : (PowerSeries K)) (T : Operator K n) :
    mulComm a (mulComm b T) = mulComm b (mulComm a T) := by
  apply LinearMap.ext; intro v
  simp only [mulComm_def, smul_sub, smul_comm b a, smul_comm (lift b) (lift a)]
  abel

def iterComm : List (PowerSeries K) → Module.End (PowerSeries ℂ) (Operator K n)
  | [] => LinearMap.id
  | a :: w => (mulComm a).comp (iterComm w)

lemma iterComm_cons (a : (PowerSeries K)) (w) (T : Operator K n) : iterComm (a :: w) T = mulComm a (iterComm w T) := rfl

lemma iterComm_append (u w : List (PowerSeries K)) (T : Operator K n) :
    iterComm (u ++ w) T = iterComm u (iterComm w T) := by
  induction u with
  | nil => rfl
  | cons => simp_all [iterComm_cons]

lemma iterComm_perm {u w : List (PowerSeries K)} (h : u.Perm w) (T : Operator K n) : iterComm u T = iterComm w T := by
  induction h with
  | nil => rfl
  | cons => rw [iterComm_cons, iterComm_cons, ‹iterComm _ T = _›]
  | swap => simp only [iterComm_cons]; rw [mulComm_comm]
  | trans _ _ i j => exact i.trans j

lemma iterComm_mulComm (u : List (PowerSeries K)) (a) (T : Operator K n) :
    iterComm u (mulComm a T) = mulComm a (iterComm u T) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [iterComm_cons, ih, mulComm_comm, iterComm_cons]

/-- Operators of order strictly less than p. -/
def orderLT (p : ℕ) : Submodule (PowerSeries ℂ) (Operator K n) := {
  carrier := {T | ∀ w : List (PowerSeries K), w.length = p → iterComm w T = 0}
  zero_mem' _ _ := map_zero _
  , add_mem' h g w len := by rw [map_add, h w len, g w len, add_zero]
  smul_mem' c T h w len := by rw [map_smul, h w len, smul_zero] }

lemma in_zero (T : Operator K n) : T ∈ orderLT 0 ↔ T = 0 :=
  ⟨fun h => h [] rfl, fun h => h ▸ Submodule.zero_mem _⟩

lemma orderLT_succ (T : Operator K n) (p : ℕ) :
    T ∈ orderLT (p+1) ↔ ∀ a : (PowerSeries K), mulComm a T ∈ orderLT p := by
  constructor
  · intro h a w l; rw [iterComm_mulComm]; exact h (a :: w) (by simp [l])
  · rintro h (_|⟨a,w⟩) l
    · simp at l
    rw [iterComm_cons, ← iterComm_mulComm]; exact h a w (by simpa using l)

lemma orderLT_one (T : Operator K n) :
    T ∈ orderLT 1 ↔ ∀ a : (PowerSeries K), mulComm a T = 0 := by
  rw [orderLT_succ]
  simp_rw [in_zero]

lemma top_mem {T : Operator K n} {w : List (PowerSeries K)} {p : ℕ} (h : T ∈ orderLT (p+1))
    (l : w.length = p) : iterComm w T ∈ orderLT 1 := by
  apply (orderLT_one _).2
  intro a; exact h (a :: w) (by simp [l])

lemma mulComm_zero (a : (PowerSeries K)) (T : Operator K n) :
    mulComm a T = 0 ↔ ∀ v, T (a • v) = lift a • T v := by
  rw [LinearMap.ext_iff]
  simp [mulComm_def, sub_eq_zero]

lemma mulComm_add (a b : (PowerSeries K)) (T : Operator K n) :
    mulComm (a+b) T = mulComm a T + mulComm b T := by
  apply LinearMap.ext; intro v
  simp [mulComm_def, add_smul, add_sub_add_comm]

lemma mulComm_mul (a b : (PowerSeries K)) (T : Operator K n) (v) :
    mulComm (a*b) T v = mulComm a T (b • v) + lift a • mulComm b T v := by
  simp only [mulComm_def, mul_smul, smul_sub, map_mul]; abel

lemma mulComm_rich {S : Set (PowerSeries K)} (hit : ∀ k : K, ∃ a ∈ S, constantCoeff a = k)
    (T : Operator K n) (h : ∀ a ∈ S, mulComm a T = 0)
    (param : ∃ a : (PowerSeries K), mulComm a T = 0 ∧ constantCoeff a = 0 ∧ coeff 1 a = 1)
    (a : (PowerSeries K)) : mulComm a T = 0 := by
  obtain ⟨t, inside, tz, tone⟩ := param
  have tdiv : t ∣ X := by
    obtain ⟨r,rfl⟩ := X_dvd_iff.mpr tz
    rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply] at tone
    have u : IsUnit r := by rw [isUnit_iff_constantCoeff, tone]; exact isUnit_one
    simpa using mul_dvd_mul_left X (u.dvd : r ∣ 1)
  apply LinearMap.ext; intro v; funext i
  suffices high : ∀ j : ℕ, X^j ∣ mulComm a T v i by
    exact (forall_coeff_eq_zero _).1 fun j =>
      (X_pow_dvd_iff.mp (high (j+1))) j (Nat.lt_succ_self _)
  intro j
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    obtain ⟨b,hb,hc⟩ := hit (constantCoeff a)
    obtain ⟨c,e⟩ := tdiv.trans (X_dvd_iff.mpr (show constantCoeff (a - b) = 0 by simp [hc]))
    rw [sub_eq_iff_eq_add] at e
    rw [e, mulComm_add, h _ hb, add_zero, mulComm_mul, inside, LinearMap.zero_apply,
      zero_add, Pi.smul_apply, smul_eq_mul, pow_succ']
    exact mul_dvd_mul (X_dvd_iff.mpr (by rw [← coeff_zero_eq_constantCoeff_apply,lift,coeff_map,coeff_zero_eq_constantCoeff_apply,tz,map_zero])) (ih _)

lemma mulComm_coord {ι : Type*} (c : Coords K n ι) (T : Operator K n)
    (d : T ∈ orderLT 2) (h : ∀ i, mulComm (coord c.z i) T = 0)
    (a : (PowerSeries K)) : mulComm a T = 0 := by
  refine mulComm_rich (S := Set.range C) ?_ T ?_ ⟨X, h none, by simp, by simp⟩ a
  · exact fun k => ⟨C k, Set.mem_range_self k, constantCoeff_C k⟩
  rintro _ ⟨b,rfl⟩
  apply LinearMap.ext; intro v
  let L : K →+ (n → (PowerSeries ℂ)) :=
    { toFun := fun x => mulComm (C x) T v
      map_zero' := by simp [mulComm_def]
      map_add' := by intros; simp [mulComm_add] }
  have lift_smul (x : K) (y : n → (PowerSeries ℂ)) : lift (C x) • y = x • y := by
    rw [lift, map_C]
    exact IsScalarTower.algebraMap_smul (PowerSeries ℂ) x y
  let D : Derivation ℚ K (n → (PowerSeries ℂ)) :=
    ⟨{ L with map_smul' := map_rat_smul L }, by show mulComm _ T v = _; simp [mulComm_def], by
      intro x y; show mulComm (C _) T v = _
      rw [map_mul, mulComm_mul,
        (mulComm_zero _ _).mp ((orderLT_one _).mp ((orderLT_succ _ _).mp d _) _) v,
        lift_smul, lift_smul, add_comm]; rfl⟩
  have hd : D = 0 := Fields.deriv_ext c.basis (fun i => by
    show mulComm (coord c.z (.some i)) T v = _
    rw [h]; rfl)
  exact DFunLike.congr_fun hd b

lemma orderLT_extend {α : Type*} (z : α → (PowerSeries K)) (p : ℕ) (T : Operator K n)
    (test : ∀ w : List α, w.length = p → iterComm (w.map z) T = 0)
    (ext : ∀ w : List (PowerSeries K), w.length + 1 = p →
      (∀ i, mulComm (z i) (iterComm w T) = 0) → ∀ a, mulComm a (iterComm w T) = 0) :
    T ∈ orderLT p := by
  suffices h : ∀ (w : List (PowerSeries K)) (v : List α), w.length + v.length = p →
      iterComm (w ++ v.map z) T = 0 by
    intro w l
    simpa using h w [] (by simp [l])
  intro w
  induction w with
  | nil => intro v l; exact test _ (by simpa using l)
  | cons a w ih =>
    intro v l
    rw [List.length_cons] at l
    rw [List.cons_append, iterComm_cons]
    refine ext _ (by simp; omega) (fun i => ?_) _
    rw [iterComm_append, ← iterComm_mulComm]
    simpa only [List.map_cons, iterComm_append, iterComm_cons] using ih (i :: v) (by simp; omega)

lemma orderLT_coords {ι : Type*} (c : Coords K n ι) {p : ℕ} (T : Operator K n)
    (d : T ∈ orderLT (p+1))
    (h : ∀ w, List.length w = p → iterComm (w.map (coord c.z)) T = 0) :
    T ∈ orderLT p :=
  orderLT_extend _ _ _ h fun w l => mulComm_coord c _ (fun u j => by
    rw [← iterComm_append]; exact d _ (by rw [List.length_append]; omega))

lemma cube_sum (T : Operator K n) (v : n → (PowerSeries K)) (q : ℕ) (a : Fin q → (PowerSeries K)) :
    ∑ u, cubeRow a u • T (cubeInput v a u) = iterComm (List.ofFn a) T v := by
  induction q generalizing v with
  | zero => simp [cubeInput, cubeRow, iterComm]
  | succ q ih =>
    rw [List.ofFn_succ, iterComm_cons, mulComm_def, ← ih, ← ih,
      ← (Fin.consEquiv (fun _ : Fin (q+1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.smul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl; intro u _
      simp [cubeRow, cubeInput, Fin.prod_univ_succ, mul_comm (a 0), mul_smul]
    · apply Finset.sum_congr rfl; intro u _
      simp [cubeRow, cubeInput, Fin.prod_univ_succ, mul_smul]

lemma TestFamily.orderLT_of_all [Fintype n] {m : ℕ} (τ : TestFamily K n m) (T : Operator K n)
    (pass : ∀ u : τ.Test, u.holds T) : T ∈ orderLT (m+1) := by
  apply orderLT_extend (Subtype.val : τ.slopes → (PowerSeries K))
  · intro w l
    obtain ⟨b,rfl⟩ : ∃ b : Fin (m+1) → τ.slopes, List.ofFn b = w := by
      rw [← l]; exact ⟨w.get, List.ofFn_get _⟩
    rw [List.map_ofFn]
    apply LinearMap.ext; intro v; rw [← cube_sum]
    exact pass (.cube v (Subtype.val ∘ b) (fun i => (b i).property))
  · intro w _ aux a
    obtain ⟨b,hb,h⟩ := τ.localParameter
    refine mulComm_rich τ.rich _ (fun a ha => aux ⟨a,ha⟩) ⟨-1-b, ?_, h⟩ a
    suffices mulComm (-1 : (PowerSeries K)) (iterComm w T) = 0 by
      have kb : mulComm b (iterComm w T) = 0 := aux ⟨b,hb⟩
      have ke := mulComm_add (-1-b) b (iterComm w T)
      rw [sub_add_cancel,this,kb,add_zero] at ke
      exact ke.symm
    simp [mulComm_zero]

def unit : Operator K n :=
  LinearMap.compLeft { toFun := lift, map_add' := map_add _, map_smul' := map_rat_smul lift } n

lemma unit_orderLT : (unit : Operator K n) ∈ orderLT 1 := by
  refine (orderLT_one _).mpr fun a => (mulComm_zero ..).mpr fun v => ?_
  funext i
  exact map_mul lift a (v i)

lemma mulComm_scalarOp (a b : (PowerSeries K)) (T : Operator K n) :
    mulComm b (T.comp (scalarOp a)) = (mulComm b T).comp (scalarOp a) := by
  apply LinearMap.ext
  intro v
  simp [mulComm_def, scalarOp, smul_comm a b]

lemma orderLT_scalarOp {p : ℕ} (a : (PowerSeries K)) {T : Operator K n} (h : T ∈ orderLT p) :
    T.comp (scalarOp a) ∈ orderLT p := by
  induction p generalizing T with
  | zero => rw [in_zero] at *; rw [h]; rfl
  | succ p ih =>
    rw [orderLT_succ] at h ⊢
    exact fun b => by rw [mulComm_scalarOp]; exact ih (h b)

variable {ι : Type*} (c : Coords K n ι)

lemma mulComm_op (T : Operator K n) (i : Option ι) (a b : (PowerSeries K))
    (d : ∀ v, c.op i (a • v) = a • c.op i v + b • v) :
    mulComm a (T.comp (c.op i)) = (mulComm a T).comp (c.op i) + T.comp (scalarOp b) := by
  apply LinearMap.ext; intro v
  simp [mulComm_def, scalarOp, d]
  abel

lemma orderLT_op {p : ℕ} (T : Operator K n) (h : T ∈ orderLT p) (i) :
    T.comp (c.op i) ∈ orderLT (p+1) := by
  induction p generalizing T with
  | zero =>
    rw [in_zero] at h
    rw [h, LinearMap.zero_comp]; exact Submodule.zero_mem _
  | succ p ih =>
    rw [orderLT_succ]
    intro a
    obtain ⟨b,hb⟩ := c.deriv i a
    rw [mulComm_op c T i a b hb]
    exact Submodule.add_mem _ (ih _ ((orderLT_succ _ _).mp h _)) (orderLT_scalarOp _ h)

section
variable [DecidableEq ι]

lemma mulComm_coord_op (T : Operator K n) (i j) :
    mulComm (coord c.z j) (T.comp (c.op i)) =
      (mulComm (coord c.z j) T).comp (c.op i) + (if i = j then T else 0) := by
  by_cases h : i = j
  · subst j
    rw [mulComm_op c T i _ 1 (by simpa using c.self i), ite_eq_left rfl]
    congr 1; exact LinearMap.ext fun v => by simp [scalarOp]
  · rw [mulComm_op c T i _ 0 (by simpa using c.apart i j h), ite_eq_right h]
    congr 1; exact LinearMap.ext fun v => by simp [scalarOp]

lemma iterComm_op (T : Operator K n) (i) (v : List (Option ι)) :
    iterComm (v.map (coord c.z)) (T.comp (c.op i)) =
      (iterComm (v.map (coord c.z)) T).comp (c.op i) +
      v.count i • iterComm ((v.erase i).map (coord c.z)) T := by
  induction v with
  | nil => simp [iterComm]
  | cons j v ih =>
    rw [List.map_cons, iterComm_cons, ih, map_add, mulComm_coord_op, map_nsmul, iterComm_cons, List.count_cons]
    by_cases h : i = j
    · subst j
      rw [List.erase_cons_head, ite_eq_left rfl, ite_eq_left (by simp), add_nsmul, one_nsmul, add_assoc]

      by_cases mem : i ∈ v
      · have E : mulComm (coord c.z i) (iterComm ((v.erase i).map (coord c.z)) T) =
            iterComm (v.map (coord c.z)) T :=
          (iterComm_perm ((List.perm_cons_erase mem).map (coord c.z)) T).symm
        rw [E]
        abel
      · simp [List.count_eq_zero.mpr mem]
    · rw [List.erase_cons_tail (by simpa using Ne.symm h), ite_eq_right h, add_zero,
        ite_eq_right (by simpa using Ne.symm h), add_zero]
      rfl

end

namespace Coords

def wordOp (c : Coords K n ι) : List (Option ι) → Operator K n
  | [] => unit
  | i :: w => (c.wordOp w).comp (c.op i)

lemma word_append (u v) (x) :
    c.word (u ++ v) x = c.word u (c.word v x) := by
  induction u with
  | nil => rfl
  | cons => simp_all [word]

lemma wordOp_apply (w) (x) :
    c.wordOp w x = lift ∘ c.word w.reverse x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => simp [wordOp, ih, word_append, word]

lemma wordOp_orderLT (w) :
    c.wordOp w ∈ orderLT (w.length+1) := by
  induction w with
  | nil => exact unit_orderLT
  | cons i w ih => exact orderLT_op c _ ih _

lemma wordOp_diag (w) :
    ∃ k : ℕ, k ≠ 0 ∧ iterComm (w.map (coord c.z)) (c.wordOp w) = k • unit := by
  classical
  induction w with
  | nil => exact ⟨1, by simp, (one_nsmul _).symm⟩
  | cons i w ih =>
    obtain ⟨k,k0,eq⟩ := ih
    refine ⟨(i :: w).count i * k, mul_ne_zero
      (List.count_pos_iff.mpr (List.mem_cons_self ..)).ne' k0, ?_⟩
    rw [wordOp, iterComm_op,
      show iterComm ((i :: w).map (coord c.z)) (c.wordOp w) = 0 from wordOp_orderLT c w _ (by simp),
      LinearMap.zero_comp, zero_add, List.erase_cons_head,eq,mul_smul]

lemma wordOp_off (w v) (vl : List.length v = List.length w) (np : ¬v.Perm w) :
    iterComm (v.map (coord c.z)) (c.wordOp w) = 0 := by
  classical
  induction w generalizing v with
  | nil => simp at vl; simp [vl] at np
  | cons i w ih =>
    rw [wordOp, iterComm_op,
      show iterComm (v.map (coord c.z)) (c.wordOp w) = 0 from wordOp_orderLT c w _ (by simp [vl]),
      LinearMap.zero_comp, zero_add]
    by_cases mem : i ∈ v
    · have p := List.perm_cons_erase mem
      rw [ih _ (by simpa [vl] using p.length_eq.symm) (fun h => np (p.trans (h.cons i))), smul_zero]
    · simp [List.count_eq_zero.mpr mem]

end Coords

namespace TestFamily

variable [Fintype n] {m : ℕ} (τ : TestFamily K n m)

def clears : Submodule (PowerSeries ℂ) (Operator K n) := {
  carrier := {T | ∀ v r, (v,r) ∈ τ.eye → r ⬝ᵥ T v = 0}
  zero_mem' _ _ _ := dotProduct_zero _
  , add_mem' f g v r e := by rw [LinearMap.add_apply,dotProduct_add,f _ _ e,g _ _ e,zero_add]
  smul_mem' _ _ f v r e := by rw [LinearMap.smul_apply, dotProduct_smul, f _ _ e, smul_zero] }

lemma iterComm_clears (w : List (PowerSeries K)) {T} (h : T ∈ τ.clears) : iterComm w T ∈ τ.clears := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    intro v r e
    rw [iterComm_cons, mulComm_def, dotProduct_sub, dotProduct_smul, ih _ _ (τ.smul e a), ih _ _ e]
    simp

variable (det : τ.Detects)
include det

lemma scalar_hit {T} (h : T ∈ τ.clears) {p : ℕ} (d : T ∈ orderLT (p+1))
    {w : List (Option ι)} (len : w.length = p) :
    ∃ b : (PowerSeries ℂ), iterComm (w.map (coord c.z)) (T - b • c.wordOp w) = 0 := by
  obtain ⟨f,val⟩ := det _ (fun a => (mulComm_zero _ _).mp
      ((orderLT_one _).mp (top_mem d (by simp [len])) a)) (iterComm_clears τ (w.map (coord c.z)) h)
  obtain ⟨k,hk,diag⟩ := c.wordOp_diag w
  have uk : IsUnit (k : (PowerSeries ℂ)) := by
    rw [isUnit_iff_constantCoeff,map_natCast]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hk)
  obtain ⟨b,e⟩ := (uk.dvd : (k : (PowerSeries ℂ)) ∣ f)
  refine ⟨b, ?_⟩
  rw [map_sub,map_smul,diag,← Nat.cast_smul_eq_nsmul (PowerSeries ℂ),smul_smul,mul_comm,← e,sub_eq_zero]
  exact LinearMap.ext val

lemma forced [Finite ι] (R : Submodule (PowerSeries ℂ) (Operator K n))
    (wordOp : ∀ w, List.length w ≤ m → c.wordOp w ∈ τ.clears ∧ c.wordOp w ∈ R)
    (p : ℕ) (small : p ≤ m+1) (T) (d : T ∈ orderLT p) (h : T ∈ τ.clears) :
    T ∈ R := by
  induction p generalizing T with
  | zero => rw [(in_zero _).mp d]; exact R.zero_mem
  | succ p ih =>
    let active (T : Operator K n) : Set (List (Option ι)) :=
      {w | w.length = p ∧ iterComm (w.map (coord c.z)) T ≠ 0}
    have finite (T) : (active T).Finite :=
      (Set.finite_range (List.ofFn (n := p))).subset (by
        rintro w ⟨wl,-⟩
        rw [← wl]; exact ⟨w.get,List.ofFn_get _⟩)
    revert d h
    refine (measure (fun x => (active x).ncard)).wf.induction
      (C := fun S => S ∈ orderLT (p+1) → S ∈ τ.clears → S ∈ R) T ?_
    clear T
    intro T ihT d h
    by_cases zero : active T = ∅
    · apply ih (by omega) T _ h
      exact orderLT_coords c T d fun w wl => by
        by_contra ne
        exact (Set.eq_empty_iff_forall_notMem.mp zero) w ⟨wl,ne⟩
    obtain ⟨w,len,ne⟩ := Set.nonempty_iff_ne_empty.mpr zero
    obtain ⟨b,z⟩ := scalar_hit c τ det h d len
    obtain ⟨s,t⟩ := wordOp w (by omega)
    suffices mem : T - b • c.wordOp w ∈ R from
      (R.sub_mem_iff_left (R.smul_mem _ t)).mp mem
    refine ihT _ ?_ ((orderLT _).sub_mem d ((orderLT _).smul_mem _ (by simpa [len] using c.wordOp_orderLT w)))
      (τ.clears.sub_mem h (τ.clears.smul_mem _ s))
    apply Set.ncard_lt_ncard _ (finite T)
    refine ⟨?_, fun incl => (incl (show w ∈ active T from ⟨len,ne⟩)).2 z⟩
    rintro v ⟨l,nz⟩
    refine ⟨l, fun eq => nz ?_⟩
    by_cases perm : v.Perm w
    · rwa [iterComm_perm (perm.map _)]
    rw [map_sub,map_smul,eq,c.wordOp_off w v (by omega) perm, smul_zero, sub_zero]

end TestFamily

open Filter

section

variable {σ : Type*} (F : Filter σ) [F.NeBot]

private def avg : (σ → (PowerSeries ℂ)) →ₗ[(PowerSeries ℂ)] (PowerSeries ℂ) where
  toFun x := mk fun j => filterAverage F ℂ (fun i => coeff j (x i))
  map_add' x y := by
    ext j
    simp only [coeff_mk, map_add, Pi.add_apply]
    rw [← map_add]
    rfl
  map_smul' b x := by
    ext j
    simp only [RingHom.id_apply, coeff_mk, Pi.smul_apply, smul_eq_mul, coeff_mul]
    simp_rw [← smul_eq_mul (α := ℂ), ← map_smul]
    rw [← map_sum]
    congr 1; ext; simp

private lemma avg_zero (x : σ → (PowerSeries ℂ)) (h : ∀ᶠ i in F, x i = 0) :
    avg F x = 0 :=
  (forall_coeff_eq_zero _).mp fun j => by
    show coeff j (mk (fun k => filterAverage F ℂ (fun i => coeff k (x i)))) = _
    rw [coeff_mk]
    apply filterAverage_eq; exact h.mono fun i e => by rw [e,map_zero]

private def avgOp (T : σ → Operator K n) : Operator K n where
  toFun v j := avg F (fun i => T i v j)
  map_add' v w := by
    funext j; rw [Pi.add_apply,← map_add]; congr 1; funext; simp
  map_smul' q v := by
    funext j; rw [RingHom.id_apply,Pi.smul_apply,← map_rat_smul]; congr 1; funext; simp

private lemma avgConst (T : σ → Operator K n) (e y)
    (h : ∀ᶠ i in F, constant (T i e) = y) :
    constant (avgOp F T e) = y := by
  funext j
  show constantCoeff (mk (fun k => filterAverage F ℂ (fun i => coeff k (T i e j)))) = _
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  apply filterAverage_eq
  filter_upwards [h] with i hi
  rw [coeff_zero_eq_constantCoeff_apply]
  exact congrFun hi j

private lemma avgTest [Fintype n] {m} {τ : TestFamily K n m} (p : τ.Test) (T : σ → Operator K n)
    (h : ∀ᶠ i in F, p.holds (T i)) : p.holds (avgOp F T) := by
  cases p with
  | eye v r =>
    simp only [TestFamily.Test.holds,dotProduct] at *
    change ∑ j, r j • avg F (fun i => T i v j) = 0
    simp_rw [← map_smul]
    rw [← map_sum]
    apply avg_zero
    filter_upwards [h] with i hi
    simpa using hi
  | cube v a =>
    simp only [TestFamily.Test.holds] at *
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    change ∑ u, cubeRow a u • avg F (fun i => T i (cubeInput v a u) j) = 0
    simp_rw [← map_smul]
    rw [← map_sum]
    apply avg_zero
    filter_upwards [h] with i hi
    simpa using congrFun hi j

end

def residue (e : n → (PowerSeries K)) :
    Operator K n →ₛₗ[constantCoeff (R := ℂ)] (n → ℂ) where
  toFun T := constant (T e)
  map_add' _ _ := by funext; simp [constant]
  map_smul' _ _ := by funext; simp [constant]

variable [Fintype n] {m : ℕ} {τ : TestFamily K n m}

def solutions (F : Finset τ.Test) : Submodule (PowerSeries ℂ) (Operator K n) := {
  carrier := { T | ∀ p ∈ F, p.holds T }
  zero_mem' p _ := by cases p <;> simp [TestFamily.Test.holds]
  , add_mem' h g p e := by
    specialize h p e; specialize g p e
    cases p <;> simp only [TestFamily.Test.holds, LinearMap.add_apply] at *
    · rw [dotProduct_add,h,g,zero_add]
    · simp_rw [smul_add]; rw [Finset.sum_add_distrib,h,g,zero_add]
  smul_mem' b _ h p e := by
    specialize h p e
    cases p <;> simp only [TestFamily.Test.holds, LinearMap.smul_apply] at *
    · rw [dotProduct_smul,h,smul_zero]
    · simp_rw [smul_comm _ b]; rw [← Finset.smul_sum,h,smul_zero] }

theorem TestFamily.finite_force (τ : TestFamily K n m) (det : τ.Detects)
    [Finite ι] (c : Coords K n ι)
    (pass : ∀ w, w.length ≤ m → ∀ v r, (v,r) ∈ τ.eye → r ⬝ᵥ (lift ∘ c.word w v) = 0)
    (e : n → (PowerSeries K)) (J : Submodule ℂ (n → ℂ))
    (aim : ∀ w, w.length ≤ m → constant (lift ∘ c.word w e) ∈ J) :
    ∃ F : Finset τ.Test, ∀ T, (∀ p ∈ F, p.holds T) → constant (T e) ∈ J := by
  classical
  have : RingHomSurjective (constantCoeff (R := ℂ)) := ⟨fun x => ⟨C x,constantCoeff_C x⟩⟩
  let P (F : Finset τ.Test) := (solutions F).map (residue e)
  obtain ⟨F,-,minimal⟩ := (measure (fun F => Module.finrank ℂ (P F))).wf.has_min Set.univ
    (Set.univ_nonempty)
  use F
  intro T hT
  have y : constant (T e) ∈ P F := Submodule.mem_map.mpr ⟨T,hT,rfl⟩
  have chooseSol (G : Finset τ.Test) : constant (T e) ∈ P G := by
    have anti : Antitone P := fun _ _ le => Submodule.map_mono (fun _ x p h => x p (le h))
    apply anti (Finset.subset_union_right (s₁ := F))
    rwa [Submodule.eq_of_le_of_finrank_le (anti Finset.subset_union_left)
      (le_of_not_gt (minimal _ (Set.mem_univ _)))]
  choose W hW res using fun G => Submodule.mem_map.mp (chooseSol G)
  have acc (p : τ.Test) : p.holds (avgOp atTop W) :=
    avgTest _ _ _ ((eventually_finset_mem_atTop p).mono fun G h => hW G p h)
  rw [← avgConst atTop W e _ (Eventually.of_forall res)]
  refine forced c τ det (J.comap (residue e)) ?_ (m+1) le_rfl (avgOp atTop W)
    (TestFamily.orderLT_of_all τ _ acc) (fun v r h => acc (.eye v r h))
  intro w wl
  constructor
  · intro v r h; rw [c.wordOp_apply]; exact pass _ (by simpa) v r h
  · show constant (c.wordOp w e) ∈ J
    rw [c.wordOp_apply]
    exact aim _ (by simpa)

end OAI.NumberTheory.Transcendence.Schanuel.Osculation

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Flags.Quotient
section

/-!
# The vertex quotient

Start with path words (on main slots `ι` together with auxiliary
slots `Fin (m+1) × Bool`, all truncation level `n ≥ 1`). The auxiliary
slots come in pairs. For each pair, retain a length-one letter in
exactly one auxiliary slot (two choices). This gives the Tate-twisted
vertices. Do this in direct sums, and sum out a repetition index
`Cyc`. This file defines the integer matrix (`sender`) for the map
and verifies equivariance.
Also defines the other two arrows in our diagram.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Holonomy Specialization Matrix

abbrev Pair (m : ℕ) := Fin (m+1)
abbrev Aux (m : ℕ) := Pair m × Bool
abbrev Slots (ι : Type) (m : ℕ) := ι ⊕ Aux m
abbrev Big (n : ℕ) (ι : Type) (m : ℕ) := Ix n (Slots ι m)
abbrev Vert (m : ℕ) := Pair m → Bool

abbrev Src (n : ℕ) (ι : Type) (m : ℕ) (Test Cyc : Type) :=
  Big n ι m × (Test × Cyc)
abbrev Mid (n : ℕ) (ι : Type) (m : ℕ) (Test : Type) :=
  Ix n ι × (Test × Vert m)

variable {m n : ℕ} {ι Test Cyc : Type}

-- a.k.a. short
def letter (hn : 1 ≤ n) : W n := ⟨[false], hn⟩

lemma letter_ne (hn : 1 ≤ n) : letter hn ≠ emptyW :=
  fun h => Nat.succ_ne_zero 0 (congrArg len h)

/-- Auxiliary pair row when choosing side `s`. -/
def pairWord (hn : 1 ≤ n) (s b : Bool) : W n :=
  if b = s then letter hn else emptyW

def auxWord (hn : 1 ≤ n) (u : Vert m) : Ix n (Aux m) :=
  fun r => pairWord hn (u r.1) r.2

def decorate (hn : 1 ≤ n) (u : Vert m) (w : Ix n ι) : Big n ι m :=
  Sum.elim w (auxWord hn u)

def primary (w : Big n ι m) : Ix n ι := fun i => w (.inl i)
def aux (w : Big n ι m) : Ix n (Aux m) := fun r => w (.inr r)

lemma decorate_eq (hn : 1 ≤ n) {u v : Vert m} {w w' : Ix n ι} :
    decorate hn u w = decorate hn v w' ↔ w = w' ∧ u = v := by
  constructor
  · intro h
    refine ⟨congrArg primary h, ?_⟩
    funext i
    by_contra ne
    have hi := congrFun h (.inr (i, u i))
    change pairWord hn _ _ = pairWord hn _ _ at hi
    rw [pairWord, pairWord, ite_eq_left rfl, ite_eq_right ne] at hi
    exact letter_ne hn hi
  · rintro ⟨rfl, rfl⟩
    rfl

lemma decorate_iff (hn : 1 ≤ n) (u : Vert m) (w : Ix n ι) (x : Big n ι m) :
    x = decorate hn u w ↔ primary x = w ∧ aux x = auxWord hn u := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    apply funext
    rintro (i|r)
    · rfl
    · exact congrFun h r

variable [Fintype ι]

lemma deg_split (x : Big n ι m) : deg x = deg (primary x) + deg (aux x) := by
  rw [deg, Fintype.sum_sum_type]
  rfl

lemma deg_auxWord (hn : 1 ≤ n) (u : Vert m) :
    deg (auxWord hn u) = m+1 := by
  have h (s b) : len (pairWord hn s b) = if b = s then 1 else 0 := by
    rw [pairWord]; split <;> rfl
  rw [deg, Fintype.sum_prod_type]
  have one (s : Bool) : ∑ b, len (pairWord hn s b) = 1 := by cases s <;> simp [h]
  simp only [auxWord, one]
  simp [Pair]

lemma deg_decorate (hn : 1 ≤ n) (u : Vert m) (w : Ix n ι) :
    deg (decorate hn u w) = (m+1) + deg w := by
  rw [deg_split, add_comm]
  change deg (auxWord hn u) + deg w = _
  rw [deg_auxWord]

/-- In low degree there is a wholly unused auxiliary pair. -/
lemma exists_blank (x : Big n ι m) (hx : deg x ≤ m) :
    ∃ i : Pair m, ∀ b, aux x (i,b) = emptyW := by
  by_contra! h
  have lo : m+1 ≤ deg (aux x) := by
    rw [deg, Fintype.sum_prod_type]
    calc
      m+1 = ∑ _i : Pair m, 1 := by simp [Pair]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨b, hb⟩ := h i
        have pos : 0 < len (aux x (i,b)) :=
          Nat.pos_of_ne_zero (mt (len_eq_zero _).mp hb)
        exact le_trans pos (Finset.single_le_sum
          (f := fun b => len (aux x (i,b)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
  rw [deg_split] at hx
  omega

variable [DecidableEq Test]
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Vertex quotient. -/
def sender (hn : 1 ≤ n) :
    Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R :=
  .of fun i j =>
    if j.2.1 = i.2.1 ∧ j.1 = decorate hn i.2.2 i.1 then 1 else 0

lemma map_sender (hn : 1 ≤ n) (φ : R →+* S) :
    (sender hn : Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R).map φ = sender hn := by
  ext; simp [sender, apply_ite φ]

lemma sender_apply (hn : 1 ≤ n) (i : (Mid n ι m Test)) (j : (Src n ι m Test Cyc)) :
    sender hn i j =
      if j.2.1 = i.2.1 ∧ j.1 = decorate hn i.2.2 i.1 then (1 : R) else 0 := rfl

lemma sender_pure (hn : 1 ≤ n) :
    PreservesDegree (fun j => deg j.1) (fun i => (m+1) + deg i.1)
      (sender hn : Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R) := by
  intro i j hij
  rw [sender_apply, ite_eq_right]
  rintro ⟨_, eq⟩
  apply hij
  dsimp only
  rw [eq, deg_decorate, sub_self]

variable [DecidableEq ι]
variable [Fintype Test] [Fintype Cyc]

lemma sender_mul {l : Type*} (hn : 1 ≤ n)
    (M : Matrix (Src n ι m Test Cyc) l R) (i : (Mid n ι m Test)) (j : l) :
    ((sender hn : Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R) * M) i j =
      ∑ c : Cyc, M (decorate hn i.2.2 i.1, i.2.1, c) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, sender_apply]
  rw [Finset.sum_eq_single (decorate hn i.2.2 i.1)]
  · rw [Finset.sum_eq_single i.2.1]
    · simp
    · intro t _ ht; simp [ht]
    · simp
  · intro w _ hw; simp [hw]
  · simp

lemma sender_epi (hn : 1 ≤ n) [Nonempty Cyc] :
    ∃ M : Matrix (Src n ι m Test Cyc) (Mid n ι m Test) R, (sender hn : Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R) * M = 1 := by
  classical
  let c : Cyc := Classical.ofNonempty
  refine ⟨.of (fun j i => if j = (decorate hn i.2.2 i.1, i.2.1, c) then 1 else 0), ?_⟩
  ext ⟨w,t,u⟩ ⟨w',t',u'⟩
  rw [sender_mul, Finset.sum_eq_single c]
  · simp only [of_apply, Prod.mk.injEq, decorate_eq, and_true, Matrix.one_apply]
    exact if_congr (and_right_comm.trans and_assoc) rfl rfl
  · intro b _ hb; simp [hb]
  · simp

lemma sender_block [DecidableEq Cyc] (hn : 1 ≤ n)
    (M : Test × Cyc → Matrix (Big n ι m) (Big n ι m) R)
    (i : (Mid n ι m Test)) (j : (Src n ι m Test Cyc)) :
    ((sender hn : Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R) * blockDiagonal M) i j =
      if j.2.1 = i.2.1 then M j.2 (decorate hn i.2.2 i.1) j.1 else 0 := by
  obtain ⟨_, t, c⟩ := j
  rw [sender_mul, Finset.sum_eq_single c]
  · rw [blockDiagonal_apply]
    dsimp only
    by_cases h : t = i.2.1
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [blockDiagonal_apply, hb]
  · simp

omit [Fintype Cyc] in
lemma block_sender (hn : 1 ≤ n)
    (M : Test × Vert m → Matrix (Ix n ι) (Ix n ι) R)
    (i : (Mid n ι m Test)) (j : (Src n ι m Test Cyc)) :
    (blockDiagonal M * (sender hn : Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R)) i j =
      if j.2.1 = i.2.1 ∧ aux j.1 = auxWord hn i.2.2
      then M i.2 i.1 (primary j.1) else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (primary j.1, i.2)]
  · simp [blockDiagonal_apply, sender_apply, decorate_iff]
  · rintro ⟨w,k⟩ _ ne
    by_cases h : i.2 = k
    · subst k
      have ne' : primary j.1 ≠ w := fun e => ne (congrArg (·, i.2) e.symm)
      simp [sender_apply, decorate_iff, ne']
    simp [blockDiagonal_apply, h]
  · simp

open MatrixApprox

omit [DecidableEq ι] in
lemma tensor_split
    (f : Slots ι m → Matrix (W n) (W n) R) (x y : Big n ι m) :
    piKronecker f x y =
      piKronecker (fun i => f (.inl i)) (primary x) (primary y) *
      piKronecker (fun r => f (.inr r)) (aux x) (aux y) := by
  rw [piKronecker_apply, Fintype.prod_sum_type]
  rfl

lemma tensorFamily_split (f : Slots ι m → GL (W n) R)
    (x y : Big n ι m) :
    (tensorFamily f).val x y =
      (tensorFamily (fun i => f (.inl i))).val (primary x) (primary y) *
      (tensorFamily (fun r => f (.inr r))).val (aux x) (aux y) :=
  tensor_split _ _ _

lemma row_of_short {M : Matrix (W n) (W n) R} {a : R}
    (hn : 1 ≤ n) (h : GradedScaling len a M) (s : M (letter hn) emptyW = 0)
    (b t : Bool) (w : W n) :
    M (pairWord hn t b) w =
      if w = pairWord hn t b then a ^ len (pairWord hn t b) else 0 := by
  rcases le_or_gt (len (pairWord hn t b)) (len w) with le | gt
  · rw [h _ _ le]
    exact if_congr eq_comm rfl rfl
  rw [ite_eq_right (fun e => gt.ne (congrArg _ e))]
  rw [pairWord] at gt ⊢
  split_ifs at gt ⊢
  · rw [(len_eq_zero w).mp (Nat.lt_one_iff.mp gt)]
    exact s
  · exact (Nat.not_lt_zero _ gt).elim

lemma tensorFamily_aux_short {f : Aux m → GL (W n) R} {a : R}
    (hn : 1 ≤ n) (h : ∀ r, GradedScaling len a (f r).val)
    (s : ∀ r, (f r).val (letter hn) emptyW = 0)
    (u : Vert m) (w : Ix n (Aux m)) :
    (tensorFamily f).val (auxWord hn u) w =
      if w = auxWord hn u then a ^ (m+1) else 0 := by
  have point (r : Aux m) :
      (f r).val (auxWord hn u r) (w r) =
        if w r = auxWord hn u r then a ^ len (auxWord hn u r) else 0 :=
    row_of_short hn (h r) (s r) _ _ _
  simp only [tensorFamily_val, piKronecker_apply, point, Fintype.prod_ite_zero,
    ← funext_iff, Finset.prod_pow_eq_pow_sum]
  rw [← deg, deg_auxWord]

/-- Compare whole sums with a common tensor action. -/
lemma sender_tensorFamily [DecidableEq Cyc] {f : Slots ι m → GL (W n) R} {a : R}
    (hn : 1 ≤ n) (h : ∀ r, GradedScaling len a (f (.inr r)).val)
    (s : ∀ r, (f (.inr r)).val (letter hn) emptyW = 0) :
    (sender hn : Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R) *
        blockDiagonal (fun _ => (tensorFamily f).val) =
      blockDiagonal (fun _ => a ^ (m+1) • (tensorFamily (fun i => f (.inl i))).val) *
        (sender hn : Matrix (Mid n ι m Test) (Src n ι m Test Cyc) R) := by
  ext i j
  rw [sender_block, block_sender]
  by_cases he : j.2.1 = i.2.1
  · simp only [he, ite_true, true_and]
    rw [tensorFamily_split]
    rw [show aux (decorate hn i.2.2 i.1) = auxWord hn i.2.2 from rfl,
      show primary (decorate hn i.2.2 i.1) = i.1 from rfl,
      tensorFamily_aux_short hn h s]
    split
    · exact mul_comm _ _
    · exact mul_zero _
  simp [he]

/-! ## The other two arrows -/

variable {I J K V : Type*}

section
open scoped Kronecker

variable (I R)
variable [DecidableEq I]

/-- Integral combinations among copies of an `I`-space. -/
def relay (U : Matrix K J ℤ) : Matrix (I × K) (I × J) R :=
  (1 : Matrix I I R) ⊗ₖ U.map (Int.castRingHom R)

lemma relay_apply (U : Matrix K J ℤ) (i : I × K) (j : I × J) :
    relay R I U i j = if i.1 = j.1 then (U i.2 j.2 : R) else 0 := by
  simp [relay, kroneckerMap_apply, Matrix.one_apply]

lemma relay_pure (U : Matrix K J ℤ) (w : I → ℕ) :
    PreservesDegree (fun j => w j.1) (fun i => w i.1) (relay R I U) := by
  intro i j hij
  rw [relay_apply, ite_eq_right]
  intro eq
  apply hij
  dsimp only
  rw [eq, sub_self]

variable [Fintype I] [Fintype K] [DecidableEq J]

lemma relay_mono (U : Matrix K J ℤ) (mono : ∃ T : Matrix J K ℤ, T * U = 1) :
    ∃ P : Matrix (I × J) (I × K) R, P * relay R I U = 1 := by
  obtain ⟨T, hT⟩ := mono
  refine ⟨relay R I T, ?_⟩
  rw [relay, relay, ← mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.map_mul, hT, Matrix.map_one _ (map_zero _) (map_one _),
    one_kronecker_one]

variable {R I} [Fintype J]

lemma relay_block [DecidableEq K] (U : Matrix K J ℤ) (M : Matrix I I R) :
    relay R I U * blockDiagonal (fun _ => M) =
      blockDiagonal (fun _ => M) * relay R I U := by
  rw [relay, ← kronecker_one, ← kronecker_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq J] [Fintype K] in
lemma relay_mulVec (U : Matrix K J ℤ) (v : I × J → R) (k : K) :
    (fun i => (relay R I U *ᵥ v) (i,k)) =
      ∑ j, U k j • (fun i => v (i,j)) := by
  funext i
  rw [Finset.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp [relay_apply, zsmul_eq_mul]

end

lemma map_relay (I : Type*) [DecidableEq I] (U : Matrix K J ℤ) (φ : R →+* S) :
    (relay R I U).map φ = relay S I U := by
  ext; simp [relay_apply, apply_ite φ]

variable [DecidableEq J]

/-- Read out from one marked copy. -/
def readout (j : J) (M : Matrix V I R) : Matrix V (I × J) R :=
  .of fun i k => if k.2 = j then M i k.1 else 0

lemma map_readout (j : J) (M : Matrix V I R) (φ : R →+* S) :
    (readout j M).map φ = readout j (M.map φ) := by
  ext; simp [readout, apply_ite φ]

lemma readout_pure (j : J) {M : Matrix V I R}
    {d : I → ℕ} {e : V → ℕ} (h : PreservesDegree d e M) :
    PreservesDegree (fun i => d i.1) e (readout j M) := by
  intro i k hik
  simp [readout, h (i := i) (j := k.1) hik]

variable [Fintype I] [Fintype J]

lemma readout_epi [DecidableEq V] (j : J) {M : Matrix V I R}
    (epi : ∃ T : Matrix I V R, M * T = 1) :
    ∃ P : Matrix (I × J) V R, readout j M * P = 1 := by
  obtain ⟨T, hT⟩ := epi
  refine ⟨.of fun k i => T k.1 i, ?_⟩
  rw [← hT]
  ext
  simp [Matrix.mul_apply, Fintype.sum_prod_type, readout]

lemma readout_mulVec (j : J) (M : Matrix V I R) (v : I × J → R) :
    readout j M *ᵥ v = M *ᵥ fun i => v (i,j) := by
  funext k
  simp [mulVec, dotProduct, Fintype.sum_prod_type, readout]

lemma readout_block [Fintype V] (j : J) {M N : Matrix V I R}
    {B : Matrix I I R} {D : Matrix V V R} (h : N * B = D * M) :
    readout j N * blockDiagonal (fun _ => B) = D * readout j M := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, readout_mulVec]
  simp_rw [mulVec_blockDiagonal]
  rw [mulVec_mulVec, h, ← mulVec_mulVec, ← mulVec_mulVec, readout_mulVec]

end OAI.NumberTheory.Transcendence.Schanuel.Flags

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Osculation.IntegralDiagram
section

/-!
# Integer relations among path tests

Following §M3 of the Schanuel manuscript, describe the tests by a split integer matrix.
Each additional test can require an integer combination of the variables to vanish.
Finitely many such tests enforce all integer relations.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open PowerSeries Matrix

variable {K : IntermediateField ℚ ℂ} {I α : Type} [Fintype I]

structure IntegralDiagram (m : ℕ) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ)
    (e : I → K⟦X⟧) (target : (I → ℂ) → Prop) where
  Var : Type
  Slot : Type
  [ftVar : Fintype Var]
  [ftSlot : Fintype Slot]
  [decVar : DecidableEq Var]
  [decSlot : DecidableEq Slot]
  mark : Var
  M : Matrix (Slot × (Fin (m+1) → Bool)) Var ℤ
  split : ∀ j, ∃ t, ∀ k, M t k = if k = j then 1 else 0
  screen : Slot → PathTest K I α m
  good : ∀ s, (screen s).good H deg
  high : ∃ v : Var → I → K⟦X⟧, v mark = e ∧ ∀ s u, ∑ j, M (s,u) j • v j = (screen s).input u
  low : ∀ w : Var → I → ℂ⟦X⟧, (∀ s, (screen s).accept H deg (fun u => ∑ j, M (s,u) j • w j)) →
    target (constant (w mark))

instance fieldsch19289p0 : OAI.schProjectionType (@IntegralDiagram.ftVar) := @IntegralDiagram.ftVar
instance fieldsch19289p1 : OAI.schProjectionType (@IntegralDiagram.ftSlot) := @IntegralDiagram.ftSlot
instance fieldsch19289p2 : OAI.schProjectionType (@IntegralDiagram.decVar) := @IntegralDiagram.decVar
instance fieldsch19289p3 : OAI.schProjectionType (@IntegralDiagram.decSlot) := @IntegralDiagram.decSlot

variable {m : ℕ} {H : α → Matrix I I K⟦X⟧} {deg : I → ℕ} {e : I → K⟦X⟧}
    {target : (I → ℂ) → Prop}

namespace IntegralDiagram

variable (D : IntegralDiagram m H deg e target)

instance : Nonempty D.Var := ⟨D.mark⟩

instance : Nonempty D.Slot :=
  (D.split D.mark).elim fun t _ => ⟨t.1⟩

lemma split_matrix : ∃ L : Matrix _ _ ℤ, L * D.M = (1 : Matrix D.Var D.Var ℤ) := by
  choose t ht using D.split
  refine ⟨of fun i j => if j = t i then 1 else 0, ?_⟩
  ext i k
  simp [Matrix.mul_apply, ht, Matrix.one_apply,eq_comm]

lemma high_lift : ∃ v : D.Var → I → ℂ⟦X⟧, v D.mark = Osculation.lift ∘ e ∧
    ∀ s u, ∑ j, D.M (s,u) j • v j = Osculation.lift ∘ (D.screen s).input u := by
  obtain ⟨v,start,h⟩ := D.high
  refine ⟨fun j => Osculation.lift ∘ v j, by simp only [start], fun s u => ?_⟩
  rw [← h]
  funext i
  simp

end IntegralDiagram

private lemma match_rows {J A B : Type} [Fintype J]
    [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B]
    (v : J → A) (w : J → B)
    (compat : (Fintype.linearCombination ℤ v).ker ≤ (Fintype.linearCombination ℤ w).ker) :
    ∃ T : A →ₗ[ℚ] B, ∀ j, T (v j) = w j := by
  classical
  have : Module.Injective ℤ B := by
    let : DivisibleBy B ℤ := ⟨fun b n => (n:ℚ)⁻¹ • b, by simp, fun {n} b h => by
      simpa only [Int.cast_smul_eq_zsmul] using
        smul_inv_smul₀ ((Int.cast_ne_zero (α := ℚ)).mpr h) b⟩
    exact (Module.Baer.of_divisible _).injective
  let f := Fintype.linearCombination ℤ v
  obtain ⟨L,hL⟩ := Module.Injective.out
    (f.range.subtype.comp f.quotKerEquivRange.toLinearMap)
    (Subtype.val_injective.comp f.quotKerEquivRange.injective)
    (f.ker.liftQ (Fintype.linearCombination ℤ w) compat)
  refine ⟨⟨L.toAddHom, map_rat_smul L⟩, fun j => ?_⟩
  let z (k : J) : ℤ := if k = j then 1 else 0
  have h : L (Fintype.linearCombination ℤ v z) = Fintype.linearCombination ℤ w z :=
    hL (f.ker.mkQ z)
  change L (v j) = _
  simpa [Fintype.linearCombination_apply,z,ite_smul] using h

private theorem exists_integralDiagram {S : Type} [Fintype S]
    (screen : S → PathTest K I α m)
    (good : ∀ s, (screen s).good H deg)
    (s₀ : S) (init : (screen s₀).v = e)
    (force : ∀ T : Operator K I, (∀ s, (screen s).pass H deg T) →
      target (constant (T e))) :
    Nonempty (IntegralDiagram m H deg e target) := by
  classical
  let J := S × (Fin (m+1) → Bool)
  let v (j : J) := (screen j.1).input j.2
  have base : v (s₀, fun _ => false) = e := (PathTest.input_false _).trans init
  obtain ⟨R,rel⟩ := IsNoetherian.noetherian (Fintype.linearCombination ℤ v).ker
  refine ⟨{
    Var := J
    Slot := S ⊕ R
    mark := (s₀,fun _ => false)
    M := of fun t k => Sum.elim
      (fun s => if k = (s,t.2) then 1 else 0)
      (fun r : R => if t.2 = (fun _ => true) then r.val k else 0)
      t.1
    split := fun (s,u) => ⟨(.inl s,u), fun _ => rfl⟩
    screen := Sum.elim screen (fun _ => ⟨0,0,none⟩)
    good := Sum.rec good (fun _ _ => by simp)
    high := ⟨v,base,?_⟩
    low := ?_ }⟩
  · rintro (s|r) u
    · simp [ite_smul,v,J]
    have h : ∑ j, r.val j • v j = 0 :=
      show r.val ∈ (Fintype.linearCombination ℤ v).ker from rel ▸ Submodule.subset_span r.property
    by_cases hu : u = (fun _ => true)
    · simpa [hu, PathTest.input,cubeInput] using h
    · simp [hu,PathTest.input,cubeInput]
  · intro w accept
    have compat : (Fintype.linearCombination ℤ v).ker ≤ (Fintype.linearCombination ℤ w).ker := by
      rw [← rel, Submodule.span_le]
      intro r hr
      show ∑ j, r j • w j = 0
      have h := accept (.inr ⟨r,hr⟩)
      simp only [Sum.elim_inr,PathTest.accept,of_apply] at h
      rw [Finset.sum_eq_single (fun _ => true)] at h
      · simpa [cubeRow] using h
      · intro u _ ne; simp [ne]
      · simp
    obtain ⟨T,hT⟩ := match_rows v w compat
    rw [← hT,base]
    apply force
    intro s
    have eq : T ∘ (screen s).input = fun u => w (s,u) :=
      funext fun u => hT (s,u)
    rw [PathTest.pass, eq]
    simpa [ite_smul,J] using accept (.inl s)

theorem FiniteTests.exists_diagram (h : FiniteTests m H deg e target) :
    Nonempty (IntegralDiagram m H deg e target) := by
  obtain ⟨F,good,force⟩ := h
  classical
  let screen : Option F → PathTest K I α m
    | some s => s.val
    | none => ⟨e,0,none⟩
  refine exists_integralDiagram screen ?_ none rfl (fun T pass => force T (fun s hs => pass (some ⟨s,hs⟩)))
  rintro (_|⟨s⟩)
  · simp [PathTest.good,screen]
  · exact good s.val s.property

end OAI.NumberTheory.Transcendence.Schanuel.Osculation

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Osculation.Connection
section

/-!
# Scalar detection and finite path tests

If the leading column detects scalars under conjugation, a compatible connection yields
finitely many path tests constraining the constant coefficient of the output.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open Matrix PowerSeries OAI.Algebra.PowerSeries

variable {K : IntermediateField ℚ ℂ}
variable {I α : Type} [Fintype I]

/-- Conjugates bounded on the leading column detect scalars. -/
def DetectsScalars (m : ℕ) [DecidableEq I] (deg : I → ℕ) (H G : α → Matrix I I K⟦X⟧)
    (i₀ : I) : Prop :=
  ∀ T : Matrix I I ℂ⟦X⟧,
    (∀ a i, m < deg i → ((H a).map Osculation.lift * T * (G a).map Osculation.lift) i i₀ = 0) →
    ∃ b : ℂ⟦X⟧, T = b • 1

variable {m : ℕ} {deg : I → ℕ} {H G : α → Matrix I I K⟦X⟧} {i₀ : I}

def Small (deg : I → ℕ) (m : ℕ) (A : Matrix I I K⟦X⟧) (x : I → K⟦X⟧) : Prop :=
  ∀ i, m < deg i → (A *ᵥ x) i = 0

private def trial (m : ℕ) (deg : I → ℕ) (H : α → Matrix I I K⟦X⟧) : TestFamily K I m where
  eye := {p | ∃ a, Small deg 0 (H a) p.1 ∧ ∃ i, m < deg i ∧ p.2 = (H a).map Osculation.lift i}
  smul := by
    rintro v r ⟨a,h,p⟩ b
    exact ⟨a, fun i hi => by rw [mulVec_smul,Pi.smul_apply,h i hi,smul_zero], p⟩
  slopes := Set.range logSlope
  rich k := ⟨_, Set.mem_range_self k, constant_logSlope k⟩
  localParameter := ⟨_, Set.mem_range_self (-1), by simp [constant_logSlope], by
    norm_num [coeff_one_logSlope]⟩

private lemma as_screen (t : (trial m deg H).Test) :
    ∃ s : PathTest K I α m, s.good H deg ∧
      ∀ T, s.pass H deg T → t.holds T := by
  cases t with
  | eye v r ok =>
    obtain ⟨a,hi,i,lt,eq⟩ := ok
    change r = _ at eq
    subst r
    refine ⟨⟨v,0,some a⟩, by simp [PathTest.good]; exact hi, fun T p => ?_⟩
    simp only [PathTest.pass,PathTest.accept,Function.comp_apply,PathTest.input_false] at p
    exact p i lt
  | cube v a ok =>
    simp only [TestFamily.Test.holds]
    choose b hb using ok
    obtain rfl : a = logSlope ∘ b := (funext hb).symm
    exact ⟨⟨v,b,none⟩, by simp [PathTest.good], fun _ p => p⟩

private lemma detects [DecidableEq I] (glass : DetectsScalars m deg H G i₀)
    (prod : ∀ a, H a * G a = 1) (zero : deg i₀ = 0) :
    (trial m deg H).Detects := by
  intro T h t
  let M : Matrix I I ℂ⟦X⟧ := of fun i j => T (Pi.single j 1) i
  have eq v : T v = M *ᵥ (Osculation.lift ∘ v) := by
    have sum : v = ∑ j, v j • Pi.single j 1 := by
      funext i; simp [Pi.single_apply]
    conv_lhs => rw [sum,map_sum]
    funext i
    simp [h,M,mulVec,dotProduct,mul_comm]
  suffices ∃ b : ℂ⟦X⟧, M = b • 1 by
    obtain ⟨b,hb⟩ := this
    exact ⟨b,fun v => by rw [eq,hb,smul_mulVec,one_mulVec]⟩
  apply glass M
  intro a i hi
  change (( (H a).map Osculation.lift * M ) *ᵥ (Osculation.lift ∘ (G a).col i₀)) i = _
  rw [← mulVec_mulVec, ← eq]
  apply t
  refine ⟨a, ?_,i,hi,rfl⟩
  intro j hj
  change (H a * G a) j i₀ = _
  rw [prod, Matrix.one_apply, ite_eq_right]
  rintro rfl; omega

theorem DetectsScalars.finiteTests [DecidableEq I] (glass : DetectsScalars m deg H G i₀)
    (prod : ∀ a, H a * G a = 1) (zero : deg i₀ = 0)
    {ι : Type} [Finite ι] (c : Coords K I ι)
    (trans : ∀ a d v, Small deg d (H a) v →
      ∀ i, Small deg (d+1) (H a) (c.op i v))
    (e : I → K⟦X⟧) (J : Submodule ℂ (I → ℂ))
    (aim : ∀ w, w.length ≤ m → constant (Osculation.lift ∘ c.word w e) ∈ J) :
    FiniteTests m H deg e (· ∈ J) := by
  classical
  have pass (w) (le : List.length w ≤ m) (v r) (ok : (v,r) ∈ (trial m deg H).eye) :
      r ⬝ᵥ (Osculation.lift ∘ c.word w v) = 0 := by
    obtain ⟨a,p,i,hi,eq⟩ := ok
    change r = _ at eq
    subst r
    have s : Small deg w.length (H a) (c.word w v) := by
      clear le
      induction w with
      | nil => exact p
      | cons i _ ih => exact trans _ _ _ ih i
    change ((H a).map Osculation.lift *ᵥ (Osculation.lift ∘ c.word w v)) i = _
    rw [← RingHom.map_mulVec, s i (le.trans_lt hi),map_zero]
  obtain ⟨F,force⟩ := TestFamily.finite_force _ (detects glass prod zero) c pass e J aim
  choose s good works using fun t : (trial m deg H).Test => as_screen t
  exact ⟨F.image s,by simpa using fun t (_ : t ∈ F) => good t,fun T h =>
    force T fun t ht => works t T (h _ (Finset.mem_image_of_mem _ ht))⟩

namespace DetectsScalars

def covDeriv {R : Type*} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)
    (M : Matrix I I R) : Module.End ℚ (I → R) where
  toFun v := D ∘ v - M *ᵥ v
  map_add' v w := by funext; simp [mulVec_add]; abel
  map_smul' b v := by funext; simp [mulVec_smul,smul_sub]

lemma covDeriv_smul {R : Type*} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)
    (M : Matrix I I R) (b : R) (v) :
    covDeriv D M (b • v) = b • covDeriv D M v + D b • v := by
  funext; simp [covDeriv, mulVec_smul,D.leibniz]; ring

/-- In frame H, the transformed connection increases degree by at most one. -/
def Compatible (deg : I → ℕ) (H : Matrix I I K⟦X⟧)
    {R : Type*} [CommSemiring R] [Algebra R K] (D : Derivation R K⟦X⟧ K⟦X⟧)
    (M : Matrix I I K⟦X⟧) : Prop :=
  ∃ N : Matrix I I K⟦X⟧,
    (∀ i j, deg j + 1 < deg i → N i j = 0) ∧
    H.map D = N * H - H * M

lemma Compatible.small {H : Matrix I I K⟦X⟧}
    {D : Derivation ℚ K⟦X⟧ K⟦X⟧} {M} (travel : Compatible deg H D M)
    {d v} (small : Small deg d H v) :
    Small deg (d+1) H (covDeriv D M v) := by
  obtain ⟨N,bound,eq⟩ := travel
  have leib : D ∘ (H *ᵥ v) = H *ᵥ (D ∘ v) + H.map D *ᵥ v := by
    funext
    simp [mulVec,dotProduct,D.leibniz,Finset.sum_add_distrib,mul_comm]
  have trans : H *ᵥ covDeriv D M v = D ∘ (H *ᵥ v) - N *ᵥ (H *ᵥ v) := by
    change H *ᵥ (D ∘ v - M *ᵥ v) = _
    rw [mulVec_sub,leib,eq,sub_mulVec,mulVec_mulVec,mulVec_mulVec]
    abel
  intro i hi
  rw [trans, Pi.sub_apply, Function.comp_apply, small i (by omega), map_zero,
    sub_eq_zero]
  symm
  change ∑ j, N i j * _ = _
  apply Finset.sum_eq_zero
  intro j _
  by_cases p : d < deg j
  · rw [small j p,mul_zero]
  rw [bound i j (by omega),zero_mul]

lemma covDeriv_C (D : Derivation ℚ K K) (M : Matrix I I K) (x) :
    covDeriv (coeffDeriv D) (M.map C) (C ∘ x) = C ∘ covDeriv D M x := by
  funext
  simp [covDeriv, coeffDeriv_C, mulVec,dotProduct]

theorem via_connection [DecidableEq I] (glass : DetectsScalars m deg H G i₀)
    (prod : ∀ a, H a * G a = 1) (zero : deg i₀ = 0)
    (td : Algebra.trdeg ℚ K < Cardinal.aleph0)
    (conn : Derivation ℚ K K → Matrix I I K)
    (arc : ∀ a, Compatible deg (H a) (derivative (R := K)) 0)
    (coeff : ∀ a D, Compatible deg (H a) (coeffDeriv D) ((conn D).map C))
    (e : I → K) (W : ℕ → (I → K) → Prop)
    (empty : ∀ k, W k 0) (hit : W 0 e)
    (step : ∀ k v, W k v → ∀ D, W (k+1) (covDeriv D (conn D) v))
    (J : Submodule ℂ (I → ℂ))
    (finish : ∀ k, k ≤ m → ∀ v, W k v → (algebraMap K ℂ ∘ v) ∈ J) :
    FiniteTests m H deg (C ∘ e) (· ∈ J) := by
  classical
  obtain ⟨s,basis⟩ := exists_isTranscendenceBasis ℚ K
  have : Finite s := Cardinal.lt_aleph0_iff_finite.mp (basis.cardinalMk_eq_trdeg.trans_lt td)
  choose Ds hD using fun i : s =>
    Fields.exists_derivation basis.1 (fun j => if i = j then (1:K) else 0)
  let D : Option s → Derivation ℚ K⟦X⟧ K⟦X⟧
    | none => (derivative (R := K)).restrictScalars ℚ
    | some i => coeffDeriv (Ds i)
  let M : Option s → Matrix I I K⟦X⟧
    | none => 0
    | some i => (conn (Ds i)).map C
  have delta (i j) : D i (coord Subtype.val j) = if i = j then 1 else 0 := by
    cases i <;> cases j <;>
      simp [D,coord,coeffDeriv_C,coeffDeriv_X,hD,apply_ite C]
  let c : Coords K I s := {
    z := Subtype.val
    basis := basis
    op i := covDeriv (D i) (M i)
    deriv i b := ⟨_,covDeriv_smul _ _ b⟩
    self := by intros; rw [covDeriv_smul,delta,ite_eq_left rfl,one_smul]
    apart := by rintro i j h v; rw [covDeriv_smul,delta,ite_eq_right h,zero_smul,add_zero]
  }
  refine glass.finiteTests prod zero c ?_ _ _ ?_
  · intro a _ _ h i
    have t : Compatible deg (H a) (D i) (M i) := by
      cases i
      · exact arc a
      · exact coeff a _
    exact t.small h
  intro w le
  obtain ⟨v,hv,eq⟩ : ∃ v, W w.length v ∧ c.word w (C ∘ e) = C ∘ v := by
    clear le
    induction w with
    | nil => exact ⟨_,hit,rfl⟩
    | cons i w ih =>
      obtain ⟨v,hv,eq⟩ := ih
      rw [Coords.word, LinearMap.comp_apply,eq]
      cases i with
      | none =>
        refine ⟨_,empty _,?_⟩
        funext
        simp [c,D,M,covDeriv]
      | some i => exact ⟨_,step _ _ hv (Ds i),covDeriv_C ..⟩
  rw [eq]
  convert finish _ le v hv using 1
  funext
  simp [constant,Osculation.lift]

end DetectsScalars

end OAI.NumberTheory.Transcendence.Schanuel.Osculation

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Flags.Weights
section

/-!
# Realizing screens with seed flags

The formal-series calculation for the top and depth-`m` levels
of our generated flag. In de Rham coordinates throughout.

Setup:
* A main deformation has transport `H` (so its step 0 is
  spanned by the empty column of the inverse).
* We use cyclicity: the top lines of a finite nonempty list
  of main deformations span generically.
* The auxiliary pairs are deformed so that the relevant two
  coordinates of a pair have ratio prescribed by a log slope.

Then for a cube test:
* the sum of step-0 images contains the cube input generically,
* the sum of depth-`m` images is killed by the alternating cube row,
  since one of the `m+1` pairs is read at its step-0 column.

Eye tests use just the designated deformation (instead of varying
over the cyclic list).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Holonomy Specialization Osculation Matrix PowerSeries

variable {K : IntermediateField ℚ ℂ} {n m : ℕ}

section

/-- Condition on inverse transports along auxiliary arcs. -/
structure Impulse (hn : 1 ≤ n) (b : Pair m → K)
    (P : Aux m → GL (W n) (ℂ⟦X⟧)) : Prop where
  base : ∀ r, (P r).val emptyW emptyW = 1
  motion : ∀ r, (P r).val (letter hn) emptyW =
    -logLine (if r.2 then (b r.1 : ℂ) else 1)

end

def amplitude (hn : 1 ≤ n) (P : Aux m → GL (W n) (ℂ⟦X⟧))
    (u : Vert m) (w : Ix n (Aux m)) : (ℂ⟦X⟧) :=
  (tensorFamily P).val (auxWord hn u) w

def weight (b : Pair m → K) (u : Vert m) : (ℂ⟦X⟧) :=
  ∏ i, if u i then Osculation.lift (logSlope (b i)) else 1

def pulse : (ℂ⟦X⟧) := -logLine 1

lemma pulse_ne : pulse ≠ 0 := neg_ne_zero.mpr logLine_one_ne_zero

namespace Impulse

def component (hn : 1 ≤ n) (P : Aux m → GL (W n) (ℂ⟦X⟧))
    (w : Ix n (Aux m)) (i : Pair m) (t : Bool) :=
  ∏ j, (P (i,j)).val (pairWord hn t j) (w (i,j))

variable {hn : 1 ≤ n} {P : Aux m → GL (W n) (ℂ⟦X⟧)} {b : Pair m → K}

lemma factor (u : Vert m) (w : Ix n (Aux m)) :
    amplitude hn P u w = ∏ i, component hn P w i (u i) := by
  rw [amplitude, tensorFamily_val, MatrixApprox.piKronecker_apply, Fintype.prod_prod_type]
  rfl

lemma component_blank (h : Impulse hn b P) (w : Ix n (Aux m))
    (i : Pair m) (hi : ∀ j, w (i,j) = emptyW) (t : Bool) :
    component hn P w i t = (if t then Osculation.lift (logSlope (b i)) else 1) * pulse := by
  have slope : Osculation.lift (logSlope (b i)) = logSlope (b i : ℂ) :=
    map_logSlope (algebraMap K ℂ) _
  cases t <;> simp [component, hi, pairWord, h.base, h.motion, slope, pulse, logSlope_mul]

lemma amplitude_empty (h : Impulse hn b P) (u : Vert m) :
    amplitude hn P u emptyIx = weight b u * pulse ^ (m+1) := by
  rw [factor]
  simp_rw [fun i => h.component_blank emptyIx i (fun _ => rfl)]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp [weight, Pair]

lemma alternating (h : Impulse hn b P) (w : Ix n (Aux m))
    (i : Pair m) (hi : ∀ j, w (i,j) = emptyW) :
    ∑ u, cubeRow (logSlope ∘ b) u * amplitude hn P u w = 0 := by
  simp only [cubeRow, Function.comp_apply, factor, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k (t : Bool) =>
    (if t then 1 else -Osculation.lift (logSlope (b k))) * component hn P w k t)]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [h.component_blank w i hi]

end Impulse

variable {ι α Test Cyc : Type} [Fintype ι] [DecidableEq ι]

section

/-- Base change of the inverse transport matrix to complex series. -/
def backward (U : GL (Ix n ι) K⟦X⟧) : Matrix (Ix n ι) (Ix n ι) (ℂ⟦X⟧) :=
  (U⁻¹).val.map Osculation.lift

/-- Finite cyclicity test on row vectors. -/
def Cyclic (H : α → GL (Ix n ι) K⟦X⟧) (a : Cyc → α) : Prop :=
  ∀ v : (Ix n ι) → (ℂ⟦X⟧),
    (∀ c, (v ᵥ* backward (H (a c))) emptyIx = 0) → v = 0

def chooseRay (a : Cyc → α) (s : PathTest K (Ix n ι) α m) (c : Cyc) :=
  s.eye.getD (a c)

end

lemma forward_backward (U : GL (Ix n ι) K⟦X⟧) :
    U.val.map Osculation.lift * backward U = 1 := by
  rw [backward, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]

lemma backward_forward (U : GL (Ix n ι) K⟦X⟧) :
    backward U * U.val.map Osculation.lift = 1 := by
  rw [backward, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

variable {H : α → GL (Ix n ι) K⟦X⟧} {a : Cyc → α}

lemma cyclic_or_eye [Nonempty Cyc] (hc : Cyclic H a) (s : PathTest K (Ix n ι) α m)
    (hg : s.good (fun r => (H r).val) deg) (v : (Ix n ι) → (ℂ⟦X⟧))
    (hv : ∀ c, (v ᵥ* backward (H (chooseRay a s c))) emptyIx = 0) :
    v ⬝ᵥ (Osculation.lift (K := K) ∘ s.v) = 0 := by
  cases he : s.eye with
  | none =>
    simp only [chooseRay, he, Option.getD_none] at hv
    rw [hc v hv, zero_dotProduct]
  | some r =>
    have h := hv (Classical.ofNonempty)
    rw [chooseRay, he, Option.getD_some] at h
    rw [← one_mulVec (Osculation.lift (K := K) ∘ s.v), ← backward_forward (H r),
      ← mulVec_mulVec, dotProduct_mulVec]
    rw [dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = emptyIx
    · rw [hi, h, zero_mul]
    rw [← RingHom.map_mulVec, (hg r he).2 i (Nat.pos_of_ne_zero
      (mt (deg_eq_zero _).mp hi)), map_zero, mul_zero]

variable [Fintype Test] [DecidableEq Test] [Fintype Cyc] [DecidableEq Cyc]

section

/-- Checkable form on the seed de Rham arc family:
direct sum of tensors, with auxiliary impulses. -/
structure Fits (hn : 1 ≤ n) (H : α → GL (Ix n ι) K⟦X⟧) (a : Cyc → α)
    (s : Test → PathTest K (Ix n ι) α m) (F : Frame (Src n ι m Test Cyc) (ℂ⟦X⟧))
    (P : Test × Cyc → Aux m → GL (W n) (ℂ⟦X⟧)) : Prop where
  degree : F.degree = fun j => deg j.1
  impulse : ∀ tc, Impulse hn (s tc.1).b (P tc)
  form : ∃ f : Test × Cyc → Matrix (Big n ι m) (Big n ι m) (ℂ⟦X⟧),
    F.mat = blockDiagonal f ∧
    ∀ tc x y, f tc x y =
      backward (H (chooseRay a (s tc.1) tc.2)) (primary x) (primary y) *
      (tensorFamily (P tc)).val (aux x) (aux y)

end

variable {hn : 1 ≤ n} {s : Test → PathTest K (Ix n ι) α m}
variable {F : Frame (Src n ι m Test Cyc) (ℂ⟦X⟧)}
variable {P : Test × Cyc → Aux m → GL (W n) (ℂ⟦X⟧)}

lemma Fits.entry (h : Fits hn H a s F P)
    (i : (Ix n ι)) (t : Test) (u : Vert m) (w : Big n ι m) (t' : Test) (c : Cyc) :
    ((sender hn : Matrix (Mid n ι m Test) (Src n ι m Test Cyc) (ℂ⟦X⟧)) * F.mat) (i,t,u) (w,t',c) =
      if t' = t then
        backward (H (chooseRay a (s t') c)) i (primary w) *
          amplitude hn (P (t',c)) u (aux w)
      else 0 := by
  obtain ⟨f, hf, eq⟩ := h.form
  rw [hf, sender_block, eq]
  rfl

variable {G : Frame (Mid n ι m Test) (ℂ⟦X⟧)}

/-- Each high-degree row of G-coordinates kills the
top line of every sending summand in test `t`. Contracting
that row by vertex weights consequently kills the top lines in
the main slot space. -/
lemma contracted_zero
    (h : Fits hn H a s F P) (arrow : F.Arrow G (sender hn))
    (j : (Mid n ι m Test)) (hj : 0 < G.degree j) (t : Test) (c : Cyc) :
    ((fun i => ∑ u, G.coor j (i,t,u) * weight (s t).b u) ᵥ*
      backward (H (chooseRay a (s t) c))) emptyIx = 0 := by
  have kill := arrow (i := j) (j := (emptyIx,t,c)) (by
    rw [h.degree]
    dsimp only
    rw [deg_emptyIx]
    omega)
  rw [Frame.Twist, Matrix.mul_assoc, Matrix.mul_apply,
    Fintype.sum_prod_type] at kill
  simp_rw [Fintype.sum_prod_type_right] at kill
  simp only [h.entry, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at kill
  apply mul_right_cancel₀ (pow_ne_zero (m+1) pulse_ne)
  rw [zero_mul, ← kill, vecMul, dotProduct]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
  rw [show primary (emptyIx : Big n ι m) = emptyIx from rfl,
    show aux (emptyIx : Big n ι m) = emptyIx from rfl,
    (h.impulse (t,c)).amplitude_empty]
  dsimp only
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma lift_input (s : PathTest K (Ix n ι) α m) (u : Vert m) (i : (Ix n ι)) :
    Osculation.lift (s.input u i) = weight s.b u * Osculation.lift (s.v i) := by
  simp [PathTest.input, cubeInput, weight, apply_ite Osculation.lift]

lemma high [Nonempty Cyc] (hc : Cyclic H a)
    (hg : ∀ t, (s t).good (fun r => (H r).val) deg)
    (h : Fits hn H a s F P) (arrow : F.Arrow G (sender hn))
    (v : (Mid n ι m Test) → (ℂ⟦X⟧)) (eq : ∀ i t u, v (i,t,u) = Osculation.lift ((s t).input u i)) :
    G.Mem 0 v := by
  intro j hj
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [← cyclic_or_eye hc _ (hg t) _ (contracted_zero h arrow j hj t)]
  simp only [eq, lift_input, dotProduct, Finset.sum_mul, Function.comp_apply, mul_assoc]

/-- Test a linear equation on generating columns of degree ≤ d. -/
lemma low_test {R ι κ L : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype L]
    {F : Frame ι R} {G : Frame κ R} {M : Matrix κ ι R}
    (strict : Strict false F G M) {d : ℕ} {v : κ → R} (hv : G.Mem d v)
    (slot : L → κ) (w : L → R)
    (test : ∀ j, F.degree j ≤ d → ∑ l, w l * (M * F.mat) (slot l) j = 0) :
    ∑ l, w l * v (slot l) = 0 := by
  obtain ⟨c, hc, u, hu, eq⟩ := strict.mem_epi hv
  have he : c • v = (M * F.mat) *ᵥ (F.coor *ᵥ u) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, F.mat_mul_coor, Matrix.mul_one, eq]
  apply mul_left_cancel₀ hc
  rw [mul_zero]
  calc
    _ = ∑ l, w l * (c • v) (slot l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
    _ = 0 := by
      rw [he]
      let x := F.coor *ᵥ u
      change ∑ l, w l * ((M * F.mat) *ᵥ x) (slot l) = _
      simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul]
      rcases le_or_gt (F.degree j) d with hj | hj
      · rw [test j hj, zero_mul]
      · rw [show x j = 0 from hu j hj, mul_zero]

lemma low (h : Fits hn H a s F P) (strict : Strict false F G (sender hn))
    (v : (Mid n ι m Test) → (ℂ⟦X⟧)) (hv : G.Mem m v) (t : Test) :
    (s t).accept (fun r => (H r).val) deg (fun u i => v (i,t,u)) := by
  unfold PathTest.accept
  cases eye : (s t).eye with
  | none =>
    dsimp only
    funext i
    rw [Finset.sum_apply]
    refine low_test strict hv (fun u => (i,t,u)) (cubeRow _) ?_
    rintro ⟨w,t',c⟩ le
    rw [h.degree] at le
    change deg w ≤ m at le
    simp_rw [h.entry]
    by_cases ht : t' = t
    · subst t'
      simp only [ite_true]
      simp_rw [mul_left_comm (cubeRow _ _) (backward _ _ _)]
      obtain ⟨k, hk⟩ := exists_blank w le
      rw [← Finset.mul_sum, (h.impulse (t,c)).alternating _ k hk, mul_zero]
    simp [ht]
  | some r =>
    dsimp only
    intro i hi
    refine low_test strict hv (fun j => (j,t,fun _ => false))
      (((H r).val.map Osculation.lift) i) ?_
    rintro ⟨w,t',c⟩ le
    rw [h.degree] at le
    change deg w ≤ m at le
    rw [deg_split] at le
    simp_rw [h.entry]
    by_cases ht : t' = t
    · subst t'
      simp only [ite_true, ← mul_assoc]
      rw [← Finset.sum_mul, ← Matrix.mul_apply, chooseRay, eye,
        Option.getD_some, forward_backward, Matrix.one_apply_ne, zero_mul]
      intro he
      rw [he] at hi
      omega
    simp [ht]

/-- Under the stated pp operations (in de Rham coordinates),
the desired constraints on the final frame are automatic. -/
theorem levels [Nonempty Cyc] (hc : Cyclic H a)
    {e : (Ix n ι) → K⟦X⟧} {target : ((Ix n ι) → ℂ) → Prop}
    (D : IntegralDiagram m (fun r => (H r).val) deg e target)
    {V : Type} [Fintype V] [DecidableEq V]
    {N : Matrix V (Ix n ι) ℂ}
    {F : Frame (Src n ι m D.Slot Cyc) (ℂ⟦X⟧)}
    {G : Frame (Mid n ι m D.Slot) (ℂ⟦X⟧)}
    {L : Frame ((Ix n ι) × D.Var) (ℂ⟦X⟧)}
    {Z : Frame V ℂ}
    {P : D.Slot × Cyc → Aux m → GL (W n) (ℂ⟦X⟧)}
    (fits : Fits hn H a D.screen F P)
    (send : Strict false F G (sender hn))
    (center : Strict true L G (relay (ℂ⟦X⟧) (Ix n ι) D.M))
    (out : (L.map constantCoeff).Surj Z (readout D.mark N)) :
    Z.Mem 0 (N *ᵥ constant (Osculation.lift ∘ e)) ∧
      ∀ y, Z.Mem m y → ∃ x, target x ∧ N *ᵥ x = y := by
  constructor
  · obtain ⟨v, vm, eq⟩ := D.high_lift
    let u : (Ix n ι) × D.Var → (ℂ⟦X⟧) := fun p => v p.2 p.1
    have top : L.Mem 0 u := by
      apply center.mem_mono
      apply high hc D.good fits send.1
      intro i t b
      exact congrFun ((relay_mulVec D.M u (t,b)).trans (eq t b)) i
    have img := arrow_mem out.1 (mem_map top constantCoeff)
    rw [readout_mulVec] at img
    rw [← vm]
    exact img
  intro y hy
  obtain ⟨v, hv, eq⟩ := surj_mem out hy
  obtain ⟨u, hu, rfl⟩ := lift_mem (F := L) (d := m) constantCoeff C (by simp) v hv
  rw [readout_mulVec] at eq
  let w (k : D.Var) (i : (Ix n ι)) := u (i,k)
  refine ⟨constant (w D.mark), D.low w ?_, eq⟩
  intro t
  have h := low fits send _ (arrow_mem center.1 hu) t
  have hr : (fun b i => (relay (ℂ⟦X⟧) (Ix n ι) D.M *ᵥ u) (i,t,b)) =
      fun b => ∑ k, D.M (t,b) k • w k :=
    funext fun b => relay_mulVec D.M u (t,b)
  rwa [← hr]

end OAI.NumberTheory.Transcendence.Schanuel.Flags

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Flags.Moment
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Holonomy Specialization Matrix PolyAction

variable {p : Pole} {ι : Type}

/-- Unit sources. -/
abbrev site (t : ι → Dot p) : Holonomy.Site p ι := stem t

/-- Unit sources and auxiliary units. -/
abbrev bigSite (m : ℕ) (t : ι → Dot p) : Holonomy.Site p (Slots ι m) :=
  stem (Sum.elim t 1)

variable {K : IntermediateField ℚ ℂ}
variable [Fintype ι] [DecidableEq ι]

/-- The moving degree flags on paths, in flat coordinates
(direct sum over `D`). -/
def seed {D : Type} [Fintype D] [DecidableEq D]
    (n : ℕ) (s : Holonomy.Site p ι) (c : D → Coord ι → K) :
    Arc (Ix n ι × D) where
  degree i := deg i.1
  basis z := (glBlockDiagonal fun d =>
    cmp n (s.ray (algebraMap K ℂ ∘ c d) z))⁻¹

/-- Frames and arrows of the diagram. Use `Generated` for the properties. -/
structure Diagram (ι : Type) [Fintype ι] [DecidableEq ι]
    (n m d : ℕ) where
  D : Type
  I : Type
  J : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [neD : Nonempty D]
  [finI : Fintype I]
  [decI : DecidableEq I]
  [neI : Nonempty I]
  [finJ : Fintype J]
  [decJ : DecidableEq J]
  [neJ : Nonempty J]
  F₀ : Arc (Big n ι m × D)
  F₁ : Arc I
  F₂ : Arc J
  F₃ : Frame (Mon ι d) ℂ
  G₀ : Frame (Big n ι m × D) ℂ
  G₁ : Frame I ℂ
  G₂ : Frame J ℂ
  G₃ : Frame (Mon ι d) ℂ
  X : Matrix I (Big n ι m × D) ℤ
  Y : Matrix I J ℤ
  Z : Matrix (Mon ι d) J ℤ

instance fieldsch19600p0 : OAI.schProjectionType (@Diagram.finD) := @Diagram.finD
instance fieldsch19600p1 : OAI.schProjectionType (@Diagram.decD) := @Diagram.decD
instance fieldsch19600p2 : OAI.schProjectionType (@Diagram.neD) := @Diagram.neD
instance fieldsch19600p3 : OAI.schProjectionType (@Diagram.finI) := @Diagram.finI
instance fieldsch19600p4 : OAI.schProjectionType (@Diagram.decI) := @Diagram.decI
instance fieldsch19600p5 : OAI.schProjectionType (@Diagram.neI) := @Diagram.neI
instance fieldsch19600p6 : OAI.schProjectionType (@Diagram.finJ) := @Diagram.finJ
instance fieldsch19600p7 : OAI.schProjectionType (@Diagram.decJ) := @Diagram.decJ
instance fieldsch19600p8 : OAI.schProjectionType (@Diagram.neJ) := @Diagram.neJ

variable {n m d : ℕ}

/-- Intertwining squares connecting the seed and final representations. -/
def Diagram.Links (P : Diagram ι n m d)
    {R : Type} [CommRing R]
    (A : GL (Big n ι m) R)
    (B : Matrix (Mon ι d) (Mon ι d) R) : Prop :=
  ∃ U : GL P.I R, ∃ V : GL P.J R,
    U.val * P.X.map (Int.castRingHom R) =
      P.X.map (Int.castRingHom R) * blockDiagonal (fun _ => A.val) ∧
    U.val * P.Y.map (Int.castRingHom R) =
      P.Y.map (Int.castRingHom R) * V.val ∧
    B * P.Z.map (Int.castRingHom R) =
      P.Z.map (Int.castRingHom R) * V.val

/-- The squares exist whenever the seed actions come from tensor
products with the expected shape on the auxiliary slots, and the
final action is obtained by moment projection and Tate twist. -/
def Diagram.Arithmetic (P : Diagram ι n m d) : Prop :=
  ∀ (hn : 1 ≤ n) (hd : d ≤ n) {R : Type} [CommRing R]
    (x : Rˣ) (f : Slots ι m → GL (W n) R)
    (B : Matrix (Mon ι d) (Mon ι d) R),
    (∀ i, GradedScaling len (x : R) (f i).val) →
    (∀ r, (f (.inr r)).val (short hn) emptyW = 0) →
    B * (bettiMoment ι hd).map (Int.castRingHom R) =
      (bettiMoment ι hd).map (Int.castRingHom R) * (tensorFamily (fun i => f (.inl i))).val →
    P.Links (tensorFamily f) ((x : R) ^ (m+1) • B)

/-- Analytic conditions on pp diagram. -/
structure Sound (P : Diagram ι n m d) : Prop where
  trans₀ : P.F₀.Transverse
  trans₁ : P.F₁.Transverse
  trans₂ : P.F₂.Transverse
  activeX : P.F₀.Surj P.F₁ (P.X.map (Int.castRingHom ℂ))
  activeY : P.F₂.Inj P.F₁ (P.Y.map (Int.castRingHom ℂ))
  activeZ : (P.F₂.atPt 0).Surj P.F₃ (P.Z.map (Int.castRingHom ℂ))
  weight₀ : P.G₀.SplitsWeights
  weight₁ : P.G₁.SplitsWeights
  weight₂ : P.G₂.SplitsWeights
  weight₃ : P.G₃.SplitsWeights
  centralX : P.G₀.Central P.G₁ (P.X.map (Int.castRingHom ℂ))
  centralY : P.G₂.Central P.G₁ (P.Y.map (Int.castRingHom ℂ))
  centralZ : P.G₂.Central P.G₃ (P.Z.map (Int.castRingHom ℂ))

structure Generated (y z : ι → K) (t : ι → Dot p)
    (P : Diagram ι n m d) : Prop extends Sound P where
  arithmetic : P.Arithmetic
  seeded : ∃ c : P.D → Coord (Slots ι m) → K,
    P.F₀ = seed n (bigSite m t) c
  center : P.G₀ = P.F₀.atPt 0
  degree : P.G₃.degree = fun i => (m+1) + i.val.degree
  top : P.F₃.Mem 0 (evalVec d 0)
  contain : ∀ v, P.F₃.Mem m v →
    affMat d (tatePeriod • 1) (algebraMap K ℂ ∘ z) *ᵥ v ∈
      Groups.vecSpan (algebraMap K ℂ) (JetBound.jet d y z m)

/-- Generation of Kummer moment flags from free path seed arcs. -/
class Generation : Prop where
  produce {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} (tr : Algebra.trdeg ℚ K < Cardinal.aleph0)
    (y z : ι → K) {p : Pole} (t : ι → Dot p)
    (hy : ∀ i, (t i).z = y i)
    (hz : ∀ i, (t i).log = z i)
    {n m d : ℕ} (lt : m < n) (le : d ≤ n) :
    ∃ P : Diagram ι n m d, Generated y z t P

end OAI.NumberTheory.Transcendence.Schanuel.Flags

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Osculation.Moments
section

/-!
# Finite tests for membership in a moment jet space

Apply the connection criterion to formal parallel transport. After projection to
moments, the constant coefficient lies in the scalar extension of the jet space.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open Holonomy Matrix PowerSeries PolyAction

open Groups

variable [ScalarRigidity] {p : Pole} {n m d : ℕ} {K : IntermediateField ℚ ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma transport_detectsScalars (lt : m < n) (z : Coord ι → K) (safe : ∀ i, Safe p (z i)) :
    DetectsScalars m deg (fun c => (drive p n z c).val)
      (fun c => (drive p n z c)⁻¹.val) emptyIx := by
  intro T test
  apply ScalarRigidity.detect (algebraMap K ℂ) p lt (algebraMap K ℂ ∘ z)
  · intro i
    simp only [Safe,Function.comp_apply,← map_ratCast (algebraMap K ℂ) p.a,
      map_ne_zero,ne_eq,(algebraMap K ℂ).injective.eq_iff]
    exact safe i
  intro c w high
  rw [← map_drive _ _ _ _ _ safe, ← map_inv]
  exact test c w high

/-- A finite family of path tests on any vector lifting evaluation in a moment system,
to force that the output at the center projects into the base-changed jet space. -/
theorem finiteTests_momentJet (lt : m < n) (bd : d ≤ n) (y z : ι → K)
    (td : Algebra.trdeg ℚ K < Cardinal.aleph0)
    (safe : ∀ i, Safe p (stem y i)) (e : Ix n ι → K)
    (hit : deRhamMoment ι K bd *ᵥ e = evalVec d z) :
    FiniteTests m (fun c => (drive p n (stem y) c).val) deg (C ∘ e)
      (fun v => deRhamMoment ι ℂ bd *ᵥ v ∈ vecSpan (algebraMap K ℂ) (JetBound.jet d y z m)) := by
  refine (transport_detectsScalars lt _ safe).via_connection (fun _ => Units.mul_inv _) (by simp) td
    (fun D => omega p n (stem y) (D ∘ stem y)) ?_ ?_ e
    (fun k v => deRhamMoment ι K bd *ᵥ v ∈ JetBound.jet d y z k)
    ?_ ?_ ?_
    ((vecSpan (algebraMap K ℂ) (JetBound.jet d y z m)).comap
      (mulVecLin (deRhamMoment ι ℂ bd))) ?_
  · intro c
    refine ⟨omega p n (lines (stem y) c) (C ∘ c), ?_, ?_⟩
    · intro i j h; apply homog_omega; dsimp only; omega
    · rw [derivative_drive,mul_zero,sub_zero]
  · intro c D
    exact ⟨_, fun i j h => by apply homog_omega; dsimp only; omega, coeffDeriv_tensor _ _ _ _ _ safe⟩
  · simp
  · rw [hit]; exact JetBound.evalVec_mem_jet
  · intro k v hv D
    change deRhamMoment _ _ _ *ᵥ (D ∘ v - omega _ _ _ _ *ᵥ v) ∈ _
    rw [deRhamMoment_nabla]
    exact JetBound.nabla_mem_jet hv
  · intro k le v hv
    change deRhamMoment ι ℂ bd *ᵥ vecMap (algebraMap K ℂ) v ∈ vecSpan _ _
    rw [← map_deRhamMoment (algebraMap K ℂ), ← vecMap_mulVec]
    exact mem_vecSpan_of_mem _ (JetBound.jet_mono le hv)

end OAI.NumberTheory.Transcendence.Schanuel.Osculation

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Flags.Diagrams
section

/-!
# Diagrams of filtered spaces

The arithmetic maps determine subspaces and quotients of the initial flags.
Given cyclicity, transversality and the integral diagram, `assemble` applies
`levels` to identify the required steps of the final filtration.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Holonomy Specialization Matrix PolyAction PowerSeries

section

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
variable {A : Arc σ} {B : Arc τ}

/-- Active Taylor flag, reported in coordinates of `G` (dormant). -/
def deRham (a : A.Hol) (G : Frame σ ℂ) : Frame σ ℂ⟦X⟧ :=
  inCoords (taylorFrame a) (G.map C)

variable {M N : Matrix τ σ ℂ} {G : Frame σ ℂ} {H : Frame τ ℂ}

lemma dr_strict {a : A.Hol} {b : B.Hol} {mono : Bool}
    (s : Strict mono (taylorFrame a) (taylorFrame b) (M.map C))
    (eq : G.Twist H M = N) :
    Strict mono (deRham a G) (deRham b H) (N.map C) := by
  rw [← eq, Frame.map_twist]
  exact s.coords _ _

lemma dr_center (a : A.Hol) :
    (deRham a G).map constantCoeff = inCoords (A.atPt 0) G := by
  rw [deRham, map_coords, taylorFrame_center]
  apply congrArg (inCoords _)
  exact Frame.ext rfl (Units.ext (Matrix.ext fun _ _ => constantCoeff_C _))

lemma of_square (h : N * G.coor = H.coor * M) : G.Twist H M = N := by
  rw [Frame.Twist, ← h, Matrix.mul_assoc, G.coor_mul_mat, Matrix.mul_one]

lemma epi_twist (eq : G.Twist H M = N)
    (epi : ∃ T : Matrix σ τ ℂ, N * T = 1) :
    ∃ S : Matrix σ τ ℂ, M * S = 1 := by
  obtain ⟨T, hT⟩ := epi
  refine ⟨G.mat * T * H.coor, ?_⟩
  rw [← Frame.untwist H H (M * _), H.twist_mul G, H.twist_untwist, eq,
    hT, Matrix.mul_one, H.mat_mul_coor]

lemma mem_coords {F : Frame σ ℂ} {x : σ → ℂ} {m : ℕ} :
    (inCoords F G).Mem m (G.coor *ᵥ x) ↔ F.Mem m x := by
  rw [coords_mem, mulVec_mulVec, G.mat_mul_coor, one_mulVec]

lemma mem_scale {F : Frame σ ℂ} {x : σ → ℂ} {m : ℕ}
    (h : F.Mem m x) (c : ℂ) : F.Mem m (c • x) := by
  intro i hi
  rw [mulVec_smul, Pi.smul_apply, h i hi, smul_zero]

lemma weighs_of_coor (h : PreservesWeights G.degree G.degree G.coor) : G.SplitsWeights :=
  h.inv

end

variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K : IntermediateField ℚ ℂ}

def tau : ℂˣ := Units.mk0 (tatePeriod) tatePeriod_ne_zero

section
variable (n : ℕ) (s : Holonomy.Site p ι) (D : Type) [Fintype D] [DecidableEq D]

/-- Seed dormant frame. -/
def base : Frame (Ix n ι × D) ℂ where
  degree i := deg i.1
  basis := (glBlockDiagonal fun _ => cmp n s)⁻¹

lemma base_coor :
    (base n s D).coor = blockDiagonal (fun _ => (cmp n s).val) := rfl

lemma base_weighs : (base n s D).SplitsWeights := by
  apply weighs_of_coor
  intro i j hij
  rw [base_coor, blockDiagonal_apply]
  split
  · exact (gradedScaling_cmp n s).ge hij
  · rfl

lemma seed_zero (c : D → Coord ι → K) :
    (seed n s c).atPt 0 = base n s D := by
  simp [seed, Arc.atPt, base]

end

section

variable (n m : ℕ) (t : ι → Dot p)

/-- Dormant at both nodes 1 and 2 (repeated twisted paths). -/
def repeated (D : Type) [Fintype D] [DecidableEq D] :
    Frame (Ix n ι × D) ℂ where
  degree i := (m+1) + deg i.1
  basis := (glBlockDiagonal fun _ => tau ^ (m+1) • cmp n (site t))⁻¹

lemma repeated_coor (D : Type) [Fintype D] [DecidableEq D] :
    (repeated n m t D).coor =
      blockDiagonal (fun _ => tatePeriod ^ (m+1) • (cmp n (site t)).val) := rfl

lemma repeated_weighs (D : Type) [Fintype D] [DecidableEq D] :
    (repeated n m t D).SplitsWeights := by
  apply weighs_of_coor
  rw [repeated_coor]
  intro i j hij
  dsimp only [repeated] at hij
  rw [blockDiagonal_apply]
  split
  · exact ((gradedScaling_cmp n (site t)).ge.smul _)
      (i := i.1) (j := j.1) (by dsimp only; omega)
  · rfl

end

section

variable (m d : ℕ) (t : ι → Dot p)

/-- Dormant at the final node. -/
def moment : Frame (Mon ι d) ℂ where
  degree i := (m+1) + i.val.degree
  basis := (tau ^ (m+1) • AGL.sym d ⟨tau • 1, (site t).log⟩)⁻¹

lemma moment_coor :
    (moment m d t).coor =
      tatePeriod ^ (m+1) • affMat d (tatePeriod • 1) (site t).log := rfl

lemma moment_weighs : (moment m d t).SplitsWeights := by
  apply weighs_of_coor
  rw [moment_coor]
  apply ShiftGE.smul
  intro i j hij
  dsimp only [moment] at hij
  by_contra h
  have := degree_le_of_affMat h
  omega

end

variable {n m d : ℕ} (t : ι → Dot p)
variable {Test Cyc J : Type}
variable [Fintype Test] [Fintype Cyc] [Fintype J]
variable [DecidableEq Test] [DecidableEq Cyc] [DecidableEq J]

section

lemma sent_square (hn : 1 ≤ n) :
    ((base n (bigSite m t) (Test × Cyc))).Twist (repeated n m t (Test × Vert m)) (sender hn) = sender hn := by
  apply of_square
  rw [base_coor, repeated_coor]
  have blank : (cmp1 n (1 : Dot p) 1).val (letter hn) emptyW = 0 :=
    (cmp1_short_empty 1 1 hn).trans (sub_self _)
  unfold Holonomy.cmp
  exact sender_tensorFamily hn (fun _ => gradedScaling_cmp1 _ _ _) (fun _ => blank)

lemma sent [Nonempty Cyc] (hn : 1 ≤ n)
    {A : Arc (Src n ι m Test Cyc)} (a : A.Transverse) :
    ∃ (B : Arc (Mid n ι m Test)) (b : B.Transverse),
      A.Surj B ((sender hn).map (Int.castRingHom ℂ)) ∧
      ((base n (bigSite m t) (Test × Cyc))).Central (repeated n m t (Test × Vert m)) ((sender hn).map (Int.castRingHom ℂ)) ∧
      Strict false (deRham a.1 (base n (bigSite m t) (Test × Cyc))) (deRham b.1 (repeated n m t (Test × Vert m))) (sender hn) := by
  obtain ⟨B,b,s,r⟩ := quotient_arc (m := (Mid n ι m Test)) a (sender_epi hn)
  refine ⟨B,b,?_⟩
  rw [map_sender]
  refine ⟨s, ?_, ?_⟩
  · rw [Frame.Central, sent_square]
    exact sender_pure hn
  have h := dr_strict r (sent_square t hn)
  rwa [map_sender] at h

lemma relayed (U : Matrix (Test × Vert m) J ℤ)
    (mono : ∃ T : Matrix J (Test × Vert m) ℤ, T * U = 1)
    {B : Arc (Mid n ι m Test)} (b : B.Transverse) :
    ∃ (L : Arc ((Ix n ι × J))) (l : L.Transverse),
      L.Inj B ((relay ℤ (Ix n ι) U).map (Int.castRingHom ℂ)) ∧
      ((repeated n m t J)).Central (repeated n m t (Test × Vert m)) ((relay ℤ (Ix n ι) U).map (Int.castRingHom ℂ)) ∧
      Strict true (deRham l.1 (repeated n m t J)) (deRham b.1 (repeated n m t (Test × Vert m))) (relay _ (Ix n ι) U) := by
  have eq : ((repeated n m t J)).Twist (repeated n m t (Test × Vert m)) (relay ℂ (Ix n ι) U) = relay ℂ (Ix n ι) U := by
    apply of_square
    rw [repeated_coor, repeated_coor, relay_block]
  obtain ⟨L,l,s,r⟩ := restrict_arc b (relay_mono ℂ (Ix n ι) U mono)
  refine ⟨L,l,?_⟩
  rw [map_relay]
  refine ⟨s, ?_, ?_⟩
  · rw [Frame.Central, eq]
    exact relay_pure _ _ U (fun i => (m+1) + deg i)
  have h := dr_strict r eq
  rwa [map_relay] at h

lemma read_square (j : J) (hd : d ≤ n) :
    ((repeated n m t J)).Twist (moment m d t) ((readout j (bettiMoment ι hd)).map (Int.castRingHom ℂ)) =
      readout j (deRhamMoment ι ℂ hd) := by
  apply of_square
  rw [repeated_coor, moment_coor, map_readout]
  apply readout_block
  rw [Matrix.mul_smul, deRhamMoment_cmp, Matrix.smul_mul]

lemma read_final (j : J) (hd : d ≤ n)
    {L : Arc ((Ix n ι × J))} (l : L.Hol) :
    ∃ Z : Frame (Mon ι d) ℂ,
      (L.atPt 0).Surj Z ((readout j (bettiMoment ι hd)).map (Int.castRingHom ℂ)) ∧
      ((repeated n m t J)).Central (moment m d t) ((readout j (bettiMoment ι hd)).map (Int.castRingHom ℂ)) ∧
      ((deRham l (repeated n m t J)).map constantCoeff).Surj (inCoords Z (moment m d t))
        (readout j (deRhamMoment ι ℂ hd)) := by
  have eq := read_square (m := m) t j hd
  obtain ⟨T,hT,_⟩ := deRhamMoment_section ι ℂ hd
  obtain ⟨Z,s⟩ := exists_surj (epi_twist eq (readout_epi j ⟨T,hT⟩)) (L.atPt 0)
  refine ⟨Z, s, ?_, ?_⟩
  · rw [Frame.Central, eq]
    apply readout_pure (d := fun i => (m+1) + deg i)
    intro i w ne
    apply homog_deRhamMoment
    dsimp only [moment] at ne
    simpa only [Nat.cast_add, add_sub_add_left_eq_sub] using ne
  rw [dr_center, ← eq]
  exact surj_coords _ _ s

end

section

variable [Nonempty Test] [Nonempty Cyc] [Nonempty J]

def diagram (hn : 1 ≤ n) (hd : d ≤ n)
    (U : Matrix (Test × Vert m) J ℤ) (j : J)
    (A : Arc (Src n ι m Test Cyc)) (B : Arc (Mid n ι m Test))
    (L : Arc (Ix n ι × J)) (Z : Frame (Mon ι d) ℂ) :
    Diagram ι n m d where
  D := Test × Cyc
  I := Mid n ι m Test
  J := Ix n ι × J
  F₀ := A
  F₁ := B
  F₂ := L
  F₃ := Z
  G₀ := base n (bigSite m t) (Test × Cyc)
  G₁ := repeated n m t (Test × Vert m)
  G₂ := repeated n m t J
  G₃ := moment m d t
  X := sender hn
  Y := relay ℤ (Ix n ι) U
  Z := readout j (bettiMoment ι hd)

lemma arithmetic (hn : 1 ≤ n) (hd : d ≤ n)
    (U : Matrix (Test × Vert m) J ℤ) (j : J)
    (A : Arc (Src n ι m Test Cyc)) (B : Arc (Mid n ι m Test))
    (L : Arc (Ix n ι × J)) (Z : Frame (Mon ι d) ℂ) :
    (diagram t hn hd U j A B L Z).Arithmetic := by
  intro _ _ R _ x f M take blank eq
  dsimp only [Diagram.Links, diagram]
  let g := tensorFamily (fun i => f (.inl i))
  let T := x ^ (m+1) • g
  have val : T.val = (x : R) ^ (m+1) • g.val := rfl
  refine ⟨glBlockDiagonal (fun _ => T), glBlockDiagonal (fun _ => T), ?_, ?_, ?_⟩
  · rw [glBlockDiagonal_val, val, map_sender]
    exact (sender_tensorFamily hn (fun _ => take _) blank).symm
  · rw [glBlockDiagonal_val, glBlockDiagonal_val, map_relay, relay_block]
  rw [glBlockDiagonal_val, map_readout]
  symm
  apply readout_block
  rw [val, Matrix.mul_smul, Matrix.smul_mul, eq]

end

section

variable (m) (hd : d ≤ n) (y z : ι → K)

/-- Desired condition after projecting a vector in path space. -/
def target (v : Ix n ι → ℂ) : Prop :=
  deRhamMoment ι ℂ hd *ᵥ v ∈ Groups.vecSpan (algebraMap K ℂ) (JetBound.jet d y z m)

omit [Fintype ι] [DecidableEq ι] in
lemma log_site (hz : ∀ i, (t i).log = z i) :
    (site t).log = algebraMap K ℂ ∘ z := by
  ext i
  simp only [Holonomy.Site.log, site, stem_tgt, stem_src, hz, Dot.log_one, sub_zero]
  rfl

variable {m t hd y z} {Z : Frame (Mon ι d) ℂ}

lemma eval_hit (e : Ix n ι → K)
    (hit : deRhamMoment ι K hd *ᵥ e = evalVec d z) :
    deRhamMoment ι ℂ hd *ᵥ Osculation.constant (Osculation.lift ∘ (C ∘ e)) =
      evalVec d (algebraMap K ℂ ∘ z) := by
  have h : Osculation.constant (Osculation.lift ∘ (C ∘ e)) = algebraMap K ℂ ∘ e := by
    funext i
    simp [Osculation.constant, Osculation.lift]
  rw [h, ← map_deRhamMoment (algebraMap K ℂ)]
  funext i
  rw [← RingHom.map_mulVec, hit, map_evalVec]
  rfl

lemma top_final (hz : ∀ i, (t i).log = z i)
    (h : (inCoords Z (moment m d t)).Mem 0 (evalVec d (algebraMap K ℂ ∘ z))) :
    Z.Mem 0 (evalVec d 0) := by
  rw [← mem_coords (G := moment m d t), moment_coor, smul_mulVec,
    affMat_mulVec_evalVec, mulVec_zero, zero_add, log_site t z hz]
  exact mem_scale h _

lemma contain_final (hz : ∀ i, (t i).log = z i)
    (h : ∀ w, (inCoords Z (moment m d t)).Mem m w →
      ∃ x, target m hd y z x ∧ deRhamMoment ι ℂ hd *ᵥ x = w)
    (v : Mon ι d → ℂ) (hv : Z.Mem m v) :
    affMat d (tatePeriod • 1) (algebraMap K ℂ ∘ z) *ᵥ v ∈
      Groups.vecSpan (algebraMap K ℂ) (JetBound.jet d y z m) := by
  rw [← mem_coords (G := moment m d t), moment_coor, smul_mulVec,
    log_site t z hz] at hv
  obtain ⟨x,hx,eq⟩ := h _ (mem_unscale (pow_ne_zero _ tatePeriod_ne_zero) hv)
  rw [← eq]
  exact hx

end

/-- Assemble an arithmetic generation diagram.

`H` is main-word transport for index set `α`; `cyclic` is spanning;
`D` encodes operator forcing; `fits` is the hypothesis on the chosen
transverse seed arc family. -/
theorem assemble [Nonempty Cyc]
    (hn : 1 ≤ n) (hd : d ≤ n) (y z : ι → K)
    (hz : ∀ i, (t i).log = z i)
    (e : Ix n ι → K) (hit : deRhamMoment ι K hd *ᵥ e = evalVec d z)
    {α : Type} {H : α → GL (Ix n ι) K⟦X⟧}
    {r : Cyc → α} (cyclic : Cyclic H r)
    (D : Osculation.IntegralDiagram m (fun i => (H i).val) deg (C ∘ e) (target m hd y z))
    {A : Arc (Src n ι m D.Slot Cyc)} (a : A.Transverse)
    (seeded : ∃ c : D.Slot × Cyc → Coord (Slots ι m) → K,
      A = seed n (bigSite m t) c)
    (fits : ∃ P, Fits hn H r D.screen
      (deRham a.1 (base n (bigSite m t) (D.Slot × Cyc))) P) :
    ∃ S : Diagram ι n m d, Generated y z t S := by
  obtain ⟨B,b,act1,cent1,h₁⟩ := sent t hn a
  obtain ⟨L,l,act2,cent2,h₂⟩ := relayed t D.M D.split_matrix b
  obtain ⟨Z,act3,cent3,h₃⟩ := read_final (m := m) t D.mark hd l.1
  obtain ⟨P,f⟩ := fits
  obtain ⟨top, low⟩ := levels cyclic D f h₁ h₂ h₃
  rw [eval_hit e hit] at top
  have center : base n (bigSite m t) (D.Slot × Cyc) = A.atPt 0 := by
    obtain ⟨c,eq⟩ := seeded
    rw [eq, seed_zero]
  exact ⟨diagram t hn hd D.M D.mark A B L Z,
    ⟨a, b, l, act1, act2, act3, base_weighs ..,
     repeated_weighs .., repeated_weighs .., moment_weighs ..,
     cent1, cent2, cent3⟩,
    arithmetic t hn hd D.M D.mark A B L Z, seeded, center, rfl,
    top_final hz top, contain_final hz low⟩

end OAI.NumberTheory.Transcendence.Schanuel.Flags

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Flags.Generation
section

/-!
# Generation of moment flags

Choose the main slopes from a cyclic family or use a single prescribed deformation.
The auxiliary pairs have slopes `1` and `b`. The connection has pure degree one,
which implies transversality.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Matrix Specialization Holonomy PowerSeries
open scoped Matrix.Norms.Operator

section

variable {I D : Type} [DecidableEq D]

lemma taylorMatrix_block (f : D → ℂ → Matrix I I ℂ) :
    taylorMatrix (fun z => blockDiagonal (fun i => f i z)) =
      blockDiagonal (fun i => taylorMatrix (f i)) := by
  ext ⟨j,i⟩ ⟨k,l⟩
  by_cases h : i = l
  · simp [taylorMatrix_apply, blockDiagonal_apply, h]
  · simp [taylorMatrix_apply, blockDiagonal_apply, h, taylorSeries_const]

variable [Fintype D] [Fintype I]

lemma analytic_block {f : D → ℂ → Matrix I I ℂ}
    (h : ∀ i, AnalyticAt ℂ (f i) 0) :
    AnalyticAt ℂ (fun z => blockDiagonal (fun i => f i z)) 0 := by
  rw [analyticAt_op_iff]
  intro i j
  simp only [blockDiagonal_apply]
  by_cases e : i.2 = j.2
  · simp only [ite_eq_left e]
    exact (h _).op_apply _ _
  simp only [ite_eq_right e]
  exact analyticAt_const

variable [DecidableEq I]

lemma connection_of {F : Frame I ℂ⟦X⟧} (P : Matrix I I ℂ⟦X⟧)
    (h : F.coor.map (derivative (R := ℂ)) = P * F.coor) :
    connection F = -P := by
  apply eq_neg_of_add_eq_zero_left
  have one : F.coor * F.mat = (1 : Matrix I I ℂ).map C := by
    simp
  have := deriv_mul_mat F.coor F.mat
  rw [one, deriv_map_C, h, Matrix.mul_assoc, F.coor_mul_mat, Matrix.mul_one] at this
  exact this.symm

end

section

variable {p : Pole} {ι D : Type} {K : IntermediateField ℚ ℂ}

variable [Fintype ι] [DecidableEq ι]

section

variable [Fintype D] [DecidableEq D]
variable (n : ℕ) (s : Holonomy.Site p ι) (c : D → Coord ι → K)

lemma seed_coor (z : ℂ) :
    (seed n s c).coor z = blockDiagonal (fun i =>
      (cmp n (s.ray ((algebraMap K ℂ) ∘ c i) z)).val) := rfl

lemma seed_hol : (seed n s c).Hol := by
  have h : AnalyticAt ℂ (seed n s c).coor 0 := by
    rw [funext (seed_coor n s c)]
    exact analytic_block (fun i => analytic_cmp_ray n s ((algebraMap K ℂ) ∘ c i))
  change AnalyticAt ℂ (fun z => ((((seed n s c).basis z)⁻¹)⁻¹).val) 0
  conv => arg 2; ext; rw [GeneralLinearGroup.coe_inv]
  exact h.op_inv (((seed n s c).basis 0)⁻¹).isUnit

lemma seed_forward (h : (seed n s c).Hol) :
    (taylorFrame h).coor =
      blockDiagonal (fun i => (drive p n s.z ((algebraMap K ℂ) ∘ c i)).val) *
      ((base n s D).map C).coor := by
  rw [taylorFrame_coor, funext (seed_coor n s c),
    taylorMatrix_block (fun i z => (cmp n (s.ray ((algebraMap K ℂ) ∘ c i) z)).val),
    Frame.coor_map, base_coor, blockDiagonal_map _ _ (map_zero _),
    ← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext fun i => taylorMatrix_cmp n s ((algebraMap K ℂ) ∘ c i))

lemma seed_backward (h : (seed n s c).Hol) :
    (deRham h (base n s D)).mat =
      blockDiagonal (fun i => (drive p n s.z ((algebraMap K ℂ) ∘ c i))⁻¹.val) := by
  rw [deRham, coords_mat]
  conv => rhs; rw [← Matrix.mul_one (blockDiagonal _), ← (taylorFrame h).coor_mul_mat]
  rw [seed_forward, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← blockDiagonal_mul]
  simp only [Units.inv_mul, ← Pi.one_def, blockDiagonal_one, Matrix.one_mul]

lemma seed_trans : (seed n s c).Transverse := by
  let h := seed_hol n s c
  apply (trans_iff h).mp
  let R := blockDiagonal (fun i =>
    omega p n (lines s.z ((algebraMap K ℂ) ∘ c i)) (C ∘ ((algebraMap K ℂ) ∘ c i)))
  have eq : (taylorFrame h).coor.map (derivative (R := ℂ)) = R * (taylorFrame h).coor := by
    rw [seed_forward, deriv_mul_mat, Frame.coor_map, deriv_map_C, Matrix.mul_zero,
      zero_add, blockDiagonal_map _ _ (map_zero _)]
    simp_rw [derivative_drive]
    rw [← Matrix.mul_assoc, ← blockDiagonal_mul]
  rw [trans, connection_of R eq]
  intro i j hij
  dsimp only [R]
  rw [Matrix.neg_apply, neg_eq_zero, blockDiagonal_apply]
  split
  · apply homog_omega
    change -(deg i.1 : ℤ) - - (deg j.1 : ℤ) < -1 at hij
    dsimp only
    omega
  · rfl

end

section

variable {n m : ℕ} (t : ι → Dot p) (y : ι → K)
variable (hy : ∀ i, (t i).z = y i)
include hy

omit [Fintype ι] [DecidableEq ι] in
lemma site_z : (site t).z = (algebraMap K ℂ) ∘ stem y := by
  apply funext; rintro ⟨i,_|_⟩
  · simp [Holonomy.Site.z, site]
  · exact hy i

omit [Fintype ι] [DecidableEq ι] in
lemma safe (i : Coord ι) : Safe p (stem y i) := by
  have h := (site t).safe i
  rw [site_z t y hy, Function.comp_apply] at h
  exact ⟨fun e => h.1 (by rw [e,map_zero]), fun e => h.2 (by rw [e,map_ratCast])⟩

lemma backward_drive (c : Coord ι → K) :
    backward (drive p n (stem y) c) = (drive p n (site t).z ((algebraMap K ℂ) ∘ c))⁻¹.val := by
  rw [site_z t y hy, ← map_drive p n _ c (algebraMap K ℂ) (safe t y hy)]
  rfl

lemma cyclic [ScalarRigidity] (n : ℕ) :
    ∃ S : Finset (Coord ι → K), S.Nonempty ∧
      Cyclic (drive p n (stem y)) (fun i : S => i.val) := by
  obtain ⟨S, h, v⟩ := ScalarRigidity.cyclic (algebraMap K ℂ) p n (site t).z (site t).safe
  refine ⟨S, h, fun x hx => v x ?_⟩
  intro c hc
  have h₁ := hx ⟨c,hc⟩
  rw [backward_drive t y hy] at h₁
  exact h₁

end

variable {m : ℕ}

/-- Auxiliary target slope. -/
def slope (b : Pair m → K) (r : Aux m) : K :=
  if r.2 then b r.1 else 1

/-- Extend slopes to all endpoints of the seed. -/
def extend (c : Coord ι → K) (b : Pair m → K) :
    Coord (Slots ι m) → K :=
  fun i => Sum.elim (fun j => c (j,i.2)) (fun r => if i.2 then slope b r else 0) i.1

def invAux (p : Pole) (n : ℕ) (b : Pair m → K) (r : Aux m) :
    GL (W n) ℂ⟦X⟧ :=
  (drive1 p n 1 1 0 ((algebraMap K ℂ) (slope b r)))⁻¹

variable {n : ℕ}

lemma impulse (p : Pole) (hn : 1 ≤ n) (b : Pair m → K) :
    Impulse hn b (invAux p n b) := by
  have take (r) := gradedScaling_drive1 p n 1 1 0 ((algebraMap K ℂ) (slope b r))
  constructor
  · intro r
    exact ((take r).inv (one_mul 1)).diag _ |>.trans (one_pow _)
  intro r
  rw [invAux, show letter hn = short hn from rfl, (take r).inv_short hn (one_mul 1),
    one_mul, drive1_short_empty]
  have e : (algebraMap K ℂ) (slope b r) = if r.2 then (b r.1 : ℂ) else 1 := by
    rw [slope]
    split
    · rfl
    · exact map_one _
  rw [e, Osculation.logLine, line, map_one]

lemma extend_drives (t : ι → Dot p)
    (c : Coord ι → K) (b : Pair m → K) (i j : Big n ι m) :
    (drive p n (bigSite m t).z ((algebraMap K ℂ) ∘ extend c b))⁻¹.val i j =
      (drive p n (site t).z ((algebraMap K ℂ) ∘ c))⁻¹.val (primary i) (primary j) *
      (tensorFamily (invAux p n b)).val (aux i) (aux j) := by
  rw [drive, drive, ← map_inv, ← map_inv, tensorFamily_split]
  apply congrArg (fun M => _ * (tensorFamily M).val (aux i) (aux j))
  funext r
  change (drive1 p n (1 : Dot p).z (1 : Dot p).z ((algebraMap K ℂ) 0) ((algebraMap K ℂ) (slope b r)))⁻¹ = _
  rw [Dot.z_one, map_zero]
  rfl

lemma seeds {Test Cyc : Type}
    [Fintype Test] [DecidableEq Test] [Fintype Cyc] [DecidableEq Cyc]
    (hn : 1 ≤ n) (y : ι → K) (t : ι → Dot p)
    (hy : ∀ i, (t i).z = y i)
    (a : Cyc → Coord ι → K)
    (s : Test → Osculation.PathTest K (Ix n ι) (Coord ι → K) m) :
    ∃ (c : Test × Cyc → Coord (Slots ι m) → K)
      (h : (seed n (bigSite m t) c).Transverse),
      ∃ P, Fits hn (drive p n (stem y)) a s
        (deRham h.1 (base n (bigSite m t) (Test × Cyc))) P := by
  let c (tc : Test × Cyc) :=
    extend (chooseRay a (s tc.1) tc.2) (s tc.1).b
  have h := seed_trans n (bigSite m t) c
  refine ⟨c, h, (fun tc => invAux p n (s tc.1).b), rfl,
    (fun tc => impulse p hn (s tc.1).b), _,
    seed_backward _ _ _ h.1, ?_⟩
  intro tc x y'
  rw [backward_drive t y hy]
  exact extend_drives t _ _ x y'

end

theorem Generation.of_estimates [ScalarRigidity] : Generation := by
  constructor
  intro ι _ _ K tr y z p t hy hz n m d lt le
  have hn : 1 ≤ n := by omega
  obtain ⟨e,hit⟩ := deRhamMoment_surj ι K le (PolyAction.evalVec d z)
  have force : Osculation.FiniteTests m (fun c => (drive p n (stem y) c).val)
      deg (C ∘ e) (target m le y z) :=
    Osculation.finiteTests_momentJet lt le y z tr (safe t y hy) e hit
  obtain ⟨D⟩ := force.exists_diagram
  obtain ⟨S, sn, hc⟩ := cyclic t y hy n
  have : Nonempty (↥S) := sn.to_subtype
  classical
  obtain ⟨c,h,fits⟩ := seeds hn y t hy (fun i : S => i.val) D.screen
  exact assemble t hn le y z hz e hit hc D h ⟨c,rfl⟩ fits

end OAI.NumberTheory.Transcendence.Schanuel.Flags

end
end
