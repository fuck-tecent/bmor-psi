import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part109Available
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part034Game
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part056TorusInterpolation
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part002PumpBound
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part027ComparisonPower
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.QbarEmbedding
section

/-!
# Embeddings of algebraic extensions

Two ways of indexing embeddings of algebraic numbers are `qbar →+* ℂ` and `GQ`.
Here is the bridge `galOfEmbedding`.

`qbarEmbeddingEquiv` moves the codomain of embeddings between ℂ and qbar. Of
course all such moves are unique; on number fields the forward direction
agrees definitionally with `Exponential.toQbar`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Move the codomain from ℂ to qbar. -/
def qbarEmbeddingEquiv : (K →+* ℂ) ≃ (K →+* qbar) where
  toFun f := f.codRestrict qbar fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom f.toRatAlgHom)
  invFun f := (algebraMap qbar ℂ).comp f
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma coe_qbarEmbeddingEquiv (f : K →+* ℂ) (x) :
    (qbarEmbeddingEquiv K f x : ℂ) = f x := rfl

@[simp] lemma qbarEmbeddingEquiv_symm_apply (f : K →+* qbar) (x) :
    (qbarEmbeddingEquiv K).symm f x = (f x : ℂ) := rfl

/-- Embeddings of qbar as Galois elements. -/
def galOfEmbedding : (qbar →+* ℂ) ≃ GQ where
  toFun f := .ofBijective (qbarEmbeddingEquiv qbar f).toRatAlgHom (AlgHom.normal_bijective ..)
  invFun g := (algebraMap qbar ℂ).comp g.toAlgHom.toRingHom
  left_inv _ := rfl
  right_inv _ := AlgEquiv.ext fun _ => rfl

@[simp] lemma coe_galOfEmbedding (f : qbar →+* ℂ) (x) :
    (galOfEmbedding f x : ℂ) = f x := rfl

@[simp] lemma galOfEmbedding_symm_apply (g : GQ) (x) :
    galOfEmbedding.symm g x = (g x : ℂ) := rfl

@[simp] lemma galOfEmbedding_algebraMap : galOfEmbedding (algebraMap qbar ℂ) = 1 :=
  AlgEquiv.ext fun _ => rfl

@[simp] lemma galOfEmbedding_symm_one : galOfEmbedding.symm 1 = algebraMap qbar ℂ :=
  rfl

omit [Algebra.IsAlgebraic ℚ K] in
lemma exists_embedding_comp (x : K →+* qbar) (y : K →+* ℂ) :
    ∃ σ : qbar →+* ℂ, σ.comp x = y := by
  let := x.toAlgebra
  let := y.toAlgebra
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let f : qbar →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom, RingHom.ext (fun a => f.commutes a)⟩

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Arc.Basic
section

/-!
# Basic API for arcs

In particular a bound for embeddings of the bare arithmetic gate, by testing
on the trivial representation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix Groups MatrixApprox
open scoped MvPolynomialNorm

@[simp] lemma emb_one : emb 1 = algebraMap qbar ℂ := rfl

@[simp] lemma emb_galOfEmbedding (σ : qbar →+* ℂ) : emb (galOfEmbedding σ) = σ := rfl

@[simp] lemma galOfEmbedding_emb (σ : GQ) : galOfEmbedding (emb σ) = σ :=
  galOfEmbedding.apply_symm_apply _

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {J : Type} [Fintype J] [DecidableEq J]
variable {t t' : Transition ι} {h h' : Hol ι}
variable {k c c' n a d m : ℕ} [NeZero n]

omit [Fintype J] in
@[simp] lemma run_one {R : Type} [CommRing R] (g : GL ι R) :
    run (1 : Poly ι J) g = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma test_one (grade : ι → ℕ) (hc : (Fintype.card J : ℝ) ≤ Real.exp d) :
    Test grade d (1 : Poly ι J) where
  degree := by simp only [Matrix.one_apply]; intros; split <;> simp
  norm i j := by
    rw [Matrix.one_apply]
    split
    · simp
    · simpa using Real.exp_nonneg d
  card := hc
  one := run_one _
  mul := by simp

lemma sandwich_one {l : ℕ} (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    sandwich (1 : Poly ι J) h h' F = onSides J F := by
  simp [sandwich, onLast_one]

theorem Realization.small (r : Realization t h h' k c n a m)
    (ha : 2 ≤ a) (hm : (n * a)^c ≤ m) (σ : GQ) (hσ : t.valid σ) :
    MatSmall (c * m) (r.F.map (emb σ)) := by
  have htest : Test t.grade 1 (1 : Poly ι Unit) :=
    test_one _ (by simp)
  obtain ⟨_, _, hs, _⟩ := r.model σ le_rfl (by rwa [mul_one]) htest hσ ha le_rfl
  rw [sandwich_one] at hs
  intro ⟨u,b⟩ ⟨u',b'⟩
  simpa only [map_apply, onSides_apply, ite_true] using hs ((u, ()), b) ((u', ()), b')

end OAI.NumberTheory.Transcendence.Arc

end
end
end

-- OAI.NumberTheory.Transcendence.Eff.Coefficients
section

/-! # Coefficient structures for effective period presentations -/

section

namespace OAI.NumberTheory.Transcendence.Effective

theorem realCharZero : CharZero ℝ := inferInstance

local instance (priority := 2000) fieldbpi16p0 : OAI.piProjectionType (@realCharZero) := @realCharZero in
theorem realAlgebraicFieldSubsemiring : SubsemiringClass (IntermediateField ℚ ℝ) ℝ :=
  inferInstance

theorem algebraicFieldSubsemiring : SubsemiringClass (IntermediateField ℚ ℂ) ℂ := inferInstance

end OAI.NumberTheory.Transcendence.Effective

end
end

-- OAI.NumberTheory.Transcendence.Eff.ExternalDefs
section

/-!
# Code formats for algorithms

Use Mathlib `Partrec` with its standard `Primcodable` instances:
products and lists over naturals and integers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

local instance (priority := 2000) fieldbpi17p0 : OAI.piProjectionType (@Effective.realCharZero) := @Effective.realCharZero
local instance (priority := 2000) fieldbpi17p1 : OAI.piProjectionType (@Effective.algebraicFieldSubsemiring) := @Effective.algebraicFieldSubsemiring
local instance (priority := 2000) fieldbpi17p2 : OAI.piProjectionType (@Effective.realAlgebraicFieldSubsemiring) := @Effective.realAlgebraicFieldSubsemiring

open scoped Classical

/-- Rational number: numerator and denominator (zero denominator decodes to zero). -/
abbrev RatCode := ℤ × ℕ

def decodeRat (z : RatCode) : ℚ := z.1 / (z.2 : ℚ)

/-- Real algebraic number: rational polynomial, constant coefficient first,
and endpoints of a rational open interval isolating one real algebraic root.
Invalid codes decode to zero. -/
abbrev AlgCode := List RatCode × RatCode × RatCode

abbrev ComplexCode := AlgCode × AlgCode

open Polynomial in
def decodeCoeff (l : List RatCode) : Polynomial ℚ :=
  l.foldr (fun z p => C (decodeRat z) + X * p) 0

def AlgCode.describes (z : AlgCode) (x : ℝ) : Prop :=
  (decodeRat z.2.1 : ℝ) < x ∧ x < (decodeRat z.2.2 : ℝ) ∧
    Polynomial.aeval x (decodeCoeff z.1) = 0

def decodeAlg (z : AlgCode) : algebraicClosure ℚ ℝ :=
  if h : ∃! x : algebraicClosure ℚ ℝ, z.describes x then
    h.exists.choose
  else 0

open Polynomial in
theorem I_mem_qbar : Complex.I ∈ qbar := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · intro h
    simpa using congrArg (eval (0 : ℚ)) h
  · simp

def mkAlgComplex (x y : algebraicClosure ℚ ℝ) : qbar :=
  ⟨⟨x, y⟩, by
    have h (z : algebraicClosure ℚ ℝ) : ((z : ℝ) : ℂ) ∈ qbar :=
      mem_algebraicClosure_iff.mpr
        ((mem_algebraicClosure_iff.mp z.property).isIntegral.map Complex.ofRealAm).isAlgebraic
    rw [Complex.mk_eq_add_mul_I]
    exact qbar.add_mem (h x) (qbar.mul_mem (h y) I_mem_qbar)⟩

def decodeComplex (z : ComplexCode) : qbar := mkAlgComplex (decodeAlg z.1) (decodeAlg z.2)

/-- Sum of terms. Each term gives a list of variable indices (repeat for powers)
and a coefficient code. A variable index out of range is interpreted as zero
(i.e., that term drops out). -/
abbrev PolyCode (α : Type) := List (List ℕ × α)

open MvPolynomial in
def decodePoly {α : Type} {R : Type*} [CommSemiring R] (dec : α → R) (n : ℕ)
    (l : PolyCode α) : MvPolynomial (Fin n) R :=
  (l.map fun p => C (dec p.2) *
    (p.1.map fun i => if h : i < n then X (⟨i, h⟩ : Fin n) else 0).prod).sum

end OAI.NumberTheory.Transcendence.Effective

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.RootI
section

/-!
# Archimedean embeddings over ℚ(i)

For a number field K containing a specified square root `i` of -1,
work with embeddings sending it to the standard square root of -1.
Every absolute value above infinity is accounted for.

This file provides symbol for the embeddings of K obtained when
composing with embeddings of qbar, to index the archimedean places of
(possibly varying) extensions while leaving them implicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.RootI
open NumberField

lemma I_mem_qbar : Complex.I ∈ qbar :=
  Effective.I_mem_qbar

def QI : qbar := ⟨Complex.I, I_mem_qbar⟩

@[simp] lemma coe_QI : (QI : ℂ) = Complex.I := rfl
lemma QI_sq : QI ^ 2 = -1 := Subtype.ext Complex.I_sq

/-- Orientation condition on a qbar embedding. -/
def Good (σ : qbar →+* ℂ) : Prop := σ QI = Complex.I

@[simp] lemma good_algebraMap : Good (algebraMap qbar ℂ) := rfl

lemma good_conj {σ : qbar →+* ℂ} (h : ¬ Good σ) :
    Good ((starRingEnd ℂ).comp σ) := by
  have he : σ QI ^ 2 = Complex.I ^ 2 := by rw [← map_pow, QI_sq, map_neg, map_one, Complex.I_sq]
  have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h
  unfold Good
  simp [he']

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  (i : RootI K) (v : InfinitePlace K)

/-- Oriented embedding, valued in qbar. -/
def embedQ : K →+* qbar := qbarEmbeddingEquiv K (i.embedding v)

@[simp] lemma coe_embedQ (x) : (i.embedQ v x : ℂ) = i.embedding v x := rfl

@[simp] lemma embedQ_val : i.embedQ v i.val = QI := Subtype.ext (i.embedding_val v)

/-- The place given by composing the embedding at v with a qbar embedding. -/
def move (σ : qbar →+* ℂ) : InfinitePlace K :=
  .mk (σ.comp (i.embedQ v))

@[simp] lemma move_algebraMap : i.move v (algebraMap qbar ℂ) = v :=
  i.mk_embedding v

lemma move_apply (σ : qbar →+* ℂ) (x : K) :
    i.move v σ x = ‖σ (i.embedQ v x)‖ := rfl

lemma embedding_move {σ : qbar →+* ℂ} (h : Good σ) :
    i.embedding (i.move v σ) = σ.comp (i.embedQ v) :=
  i.embedding_mk _ (by rw [RingHom.comp_apply, embedQ_val]; exact h)

lemma embedding_move_apply {σ : qbar →+* ℂ} (h : Good σ) (x : K) :
    i.embedding (i.move v σ) x = σ (i.embedQ v x) :=
  RingHom.congr_fun (i.embedding_move v h) x

lemma exists_move (w : InfinitePlace K) :
    ∃ σ : qbar →+* ℂ, Good σ ∧ i.move v σ = w := by
  obtain ⟨σ, h⟩ := exists_embedding_comp K (i.embedQ v) (i.embedding w)
  refine ⟨σ, ?_, by rw [move, h, mk_embedding]⟩
  simpa [Good] using RingHom.congr_fun h i.val

lemma embedQ_comap (f : K →+* L) (w : InfinitePlace L) :
    i.embedQ (w.comap f) = ((i.map f).embedQ w).comp f :=
  RingHom.ext fun _ => Subtype.ext (RingHom.congr_fun (i.embedding_comap f w) _)

lemma move_comap (f : K →+* L) (w : InfinitePlace L) (σ : qbar →+* ℂ) :
    i.move (w.comap f) σ = ((i.map f).move w σ).comap f := by
  rw [move, embedQ_comap, move, InfinitePlace.comap_mk]
  rfl

end OAI.NumberTheory.Transcendence.Arith.RootI

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pace
section

/-!
# Pace of asymptotics in the Sharp proof

Parameters from §i7 'Scales and order of limits' of Paper 6. The asymptotics
are for `L` tending to infinity, then along the `fast L` filter of compatible
data, called Paces. This just takes sample scales increasing sufficiently
fast (but not according to any particular formula), and requires divisibility
to avoid rounding lengths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Pace
def m (L : ℕ) : ℕ := 2 ^ L
def r (L : ℕ) : ℕ := L ^ 5
def H (L : ℕ) : ℕ := (m L)^2 * L^2
def R (L : ℕ) : ℕ := L ^ 20
def depth (L : ℕ) : ℕ := L ^ 8
def lam (L : ℕ) : ℝ := ((2 : ℝ) ^ (L ^ 2))⁻¹
/-- bend = γ -/
def bend (L : ℕ) : ℝ := R L / (H L : ℝ)
/-- Offset budget (padding by ≤1 bit vs manuscript) -/
def K (L s : ℕ) : ℕ := 2 ^ (3 * m L * L^2 / r L + 1 + s * (L * R L))

abbrev Lane (L : ℕ) := Fin (r L)
abbrev Samples (L : ℕ) := Fin (m L)
abbrev Vars (L : ℕ) := Lane L × Samples L
end Pace

open Pace

structure Pace (L : ℕ) where
  T : ℕ
  N : ℕ
  w : Samples L → ℕ
  D : Samples L → ℕ
  T_pos : 0 < T
  N_eq : ∀ i, w i * D i = N
  w_lb : ∀ i, T^10 ≤ w i
  D_lb : ∀ i, T^10 ≤ D i
  sep : ∀ {i j}, i < j → T * w i ≤ w j
  div : ∀ {d : ℕ}, d ≠ 0 → d ≤ T → ∀ i, d ∣ D i

namespace Pace
open Filter

def fast (L : ℕ) : Filter (Pace L) := comap T atTop

theorem tendsto_T (L : ℕ) : Tendsto T (fast L) atTop :=
  tendsto_comap

variable {L : ℕ} (p : Pace L)

/-- Handy fixed o(N) budget much larger than the clock lengths. -/
def light : ℝ := p.N / (p.T : ℝ)

theorem w_pos (i : Samples L) : 0 < p.w i :=
  (pow_pos p.T_pos _).trans_le (p.w_lb i)

theorem D_pos (i : Samples L) : 0 < p.D i :=
  (pow_pos p.T_pos _).trans_le (p.D_lb i)

theorem m_pos (L : ℕ) : 0 < m L :=
  pow_pos (by decide : 0 < (2 : ℕ)) _

instance : NeZero (m L) := ⟨(m_pos L).ne'⟩

theorem N_lb : p.T^20 ≤ p.N := by
  rw [show 20 = 10+10 from rfl, pow_add]
  exact (Nat.mul_le_mul (p.w_lb 0) (p.D_lb 0)).trans_eq (p.N_eq 0)

theorem N_pos : 0 < p.N :=
  (pow_pos p.T_pos _).trans_le p.N_lb

end Pace

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Approx
section

/-!
# Arithmetic deformation interface

Paper 6 bridge-to-boost interface. Arrays (tensor coordinates) are here treated simply
as families of polynomials. The high prediction `D` and low models `X` are in *base*
coordinates, i.e. after the respective changes of variables to the common base.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {I τ V : Type*}

/--
An arithmetic family `H` with controlled height, close in the chosen inclusion to `D`
and close, through each `σ` and low view `t`, to some member of the indicated model class.
Heights use one simultaneous algebraic denominator `d` (log-budgets for it and for
the archimedean sizes of the family, separately).
-/
structure ArithApprox (views : (qbar →+* ℂ) → τ → Prop)
    (model : τ → (I → MvPolynomial V ℂ) → Prop)
    (height precision : ℝ) (D : I → MvPolynomial V ℂ)
    (d : qbar) (H : I → MvPolynomial V qbar) : Prop where
  ne : d ≠ 0
  integral_den : IsIntegral ℤ d
  house_den : ∀ σ : qbar →+* ℂ, ‖σ d‖ ≤ Real.exp height
  integral : ∀ i a, IsIntegral ℤ (d * coeff a (H i))
  house : ∀ (σ : qbar →+* ℂ) i, ‖map σ (H i)‖ ≤ Real.exp height
  high : ∀ i, ‖map (algebraMap qbar ℂ) (H i) - D i‖ ≤ Real.exp (-precision)
  low : ∀ σ t, views σ t → ∃ X, model t X ∧
    ∀ i, ‖map σ (H i) - X i‖ ≤ Real.exp (-precision)

/--
`T` occurs at zero in a polynomial deformation whose values on the unit circle have
arithmetic approximations.
-/
def Deform (views : (qbar →+* ℂ) → τ → Prop) (model : τ → (I → MvPolynomial V ℂ) → Prop)
    (height precision : ℝ) (T : I → MvPolynomial V ℂ) : Prop :=
  ∃ D : I → Polynomial (MvPolynomial V ℂ), (∀ i, (D i).eval 0 = T i) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∃ d H,
      ArithApprox views model height precision (fun i => (D i).eval (C z)) d H

variable {views : (qbar →+* ℂ) → τ → Prop} {model : τ → (I → MvPolynomial V ℂ) → Prop}
  {h p : ℝ}

theorem ArithApprox.weaken {h' p' : ℝ} {D d H}
    (ha : ArithApprox views model h p D d H) (hh : h ≤ h') (hp : p' ≤ p) :
    ArithApprox views model h' p' D d H where
  ne := ha.ne
  integral_den := ha.integral_den
  house_den σ := (ha.house_den σ).trans (Real.exp_le_exp.mpr hh)
  integral := ha.integral
  house σ i := (ha.house σ i).trans (Real.exp_le_exp.mpr hh)
  high i := (ha.high i).trans (Real.exp_le_exp.mpr (neg_le_neg hp))
  low σ t hv := by
    obtain ⟨X, hm, he⟩ := ha.low σ t hv
    exact ⟨X, hm, fun i => (he i).trans (Real.exp_le_exp.mpr (neg_le_neg hp))⟩

theorem Deform.weaken {h' p' : ℝ} {T}
    (ha : Deform views model h p T) (hh : h ≤ h') (hp : p' ≤ p) :
    Deform views model h' p' T := by
  obtain ⟨D, h0, ha⟩ := ha
  refine ⟨D, h0, fun z hz => ?_⟩
  obtain ⟨d, H, hH⟩ := ha z hz
  exact ⟨_, _, hH.weaken hh hp⟩

section Affine

variable [Fintype I] {J : Type*} {model' : τ → (J → MvPolynomial V ℂ) → Prop} {g : ℝ}

private theorem error_affine (a : I → ℂ) (b : ℂ) (hb : ‖b‖ + ∑ i, ‖a i‖ ≤ Real.exp g)
    {X Y : I → MvPolynomial V ℂ} (hxy : ∀ i, ‖X i - Y i‖ ≤ Real.exp (-p)) :
    ‖(C b + ∑ i, C (a i) * X i) - (C b + ∑ i, C (a i) * Y i)‖ ≤ Real.exp (-(p - g)) := by
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg,
    Real.exp_add]
  have ha : ∑ i, ‖a i‖ ≤ Real.exp g := (le_add_of_nonneg_left (norm_nonneg b)).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub]
  refine (norm_mul_le ..).trans ?_
  rw [norm_C]
  exact mul_le_mul_of_nonneg_left (hxy i) (norm_nonneg _)

private theorem house_affine (a : I → ℂ) (b : ℂ)
    (hb : ‖b‖ + ∑ i, ‖a i‖ ≤ Real.exp g) (hh : 0 ≤ h)
    {X : I → MvPolynomial V ℂ} (hx : ∀ i, ‖X i‖ ≤ Real.exp h) :
    ‖C b + ∑ i, C (a i) * X i‖ ≤ Real.exp (h + g) := by
  rw [add_comm h, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  rw [add_mul, Finset.sum_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_C]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp hh)
  · refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_mul_le ..).trans ?_
    rw [norm_C]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

theorem ArithApprox.affine {D d H}
    (ha : ArithApprox views model h p D d H)
    (a : J → I → qbar) (b : J → qbar)
    (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hai : ∀ j i, IsIntegral ℤ (a j i)) (hbi : ∀ j, IsIntegral ℤ (b j))
    (hsize : ∀ (σ : qbar →+* ℂ) j, ‖σ (b j)‖ + ∑ i, ‖σ (a j i)‖ ≤ Real.exp g)
    (hmodel : ∀ σ t, views σ t → ∀ X, model t X →
      model' t (fun j => C (σ (b j)) + ∑ i, C (σ (a j i)) * X i)) :
    ArithApprox views model' (h + g) (p - g)
      (fun j => C (algebraMap qbar ℂ (b j)) + ∑ i, C (algebraMap qbar ℂ (a j i)) * D i) d
      (fun j => C (b j) + ∑ i, C (a j i) * H i) where
  ne := ha.ne
  integral_den := ha.integral_den
  house_den σ := (ha.house_den σ).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hg))
  integral j c := by
    classical
    rw [coeff_add_apply, coeff_C_apply, coeff_sum_apply, mul_add, Finset.mul_sum]
    apply IsIntegral.add
    · split
      · exact ha.integral_den.mul (hbi j)
      · rw [mul_zero]; exact isIntegral_zero
    · refine IsIntegral.sum _ fun i _ => ?_
      rw [coeff_C_mul_apply, mul_left_comm]
      exact (hai j i).mul (ha.integral i c)
  house σ j := by
    simp only [map_add, map_sum, map_mul, map_C]
    exact house_affine _ _ (hsize σ j) hh (ha.house σ)
  high j := by
    simp only [map_add, map_sum, map_mul, map_C]
    exact error_affine _ _ (hsize _ j) ha.high
  low σ t hv := by
    obtain ⟨X, hm, he⟩ := ha.low σ t hv
    refine ⟨_, hmodel σ t hv X hm, fun j => ?_⟩
    simp only [map_add, map_sum, map_mul, map_C]
    exact error_affine _ _ (hsize σ j) he

/-- Transport deformation by a controlled integral affine map. -/
theorem Deform.affine {T} (ha : Deform views model h p T)
    (a : J → I → qbar) (b : J → qbar)
    (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hai : ∀ j i, IsIntegral ℤ (a j i)) (hbi : ∀ j, IsIntegral ℤ (b j))
    (hsize : ∀ (σ : qbar →+* ℂ) j, ‖σ (b j)‖ + ∑ i, ‖σ (a j i)‖ ≤ Real.exp g)
    (hmodel : ∀ σ t, views σ t → ∀ X, model t X →
      model' t (fun j => C (σ (b j)) + ∑ i, C (σ (a j i)) * X i)) :
    Deform views model' (h + g) (p - g)
      (fun j => C (algebraMap qbar ℂ (b j)) + ∑ i, C (algebraMap qbar ℂ (a j i)) * T i) := by
  obtain ⟨D, h0, hD⟩ := ha
  refine ⟨fun j => Polynomial.C (C (algebraMap qbar ℂ (b j))) +
    ∑ i, Polynomial.C (C (algebraMap qbar ℂ (a j i))) * D i, ?_, ?_⟩
  · simp [Polynomial.eval_finsetSum, h0]
  · intro z hz
    obtain ⟨d, H, ha⟩ := hD z hz
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul]
    exact ⟨_, _, ha.affine a b hh hg hai hbi hsize hmodel⟩

end Affine

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Spec
section

/-!
# Booster interface

One-step arithmetic amplification for the Key Lemma of paper 6. This
replaces the Boost Lemma (lem:boost) with a dual transfer of *nonvanishing*
against a small integral probe.

We use probes on tensor powers and their coefficients in directions,
`splitDot f j A E`. Counting the number of bad seeds in the Boost Lemma is
replaced by keeping track of the order `j`. The conclusion of an amplification
step is a *single* descendant retaining nonvanishing, with the same
(unselected exponents and block-)grade, biased distribution, and controlled
order increase. There is no branching count or real error term.

An input for this form of boosting is the bridge deformation property
of the tensors; it is abstracted as the hypothesis `hdeform` below.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}

/-- A low view uses the given archimedean place of the distinguished
copy of `K`, and may label any marked weight system. -/
def KeyData.views (D : KeyData i cmp S) (σ : qbar →+* ℂ)
    (t : InfinitePlace K × S) : Prop :=
  RootI.Good σ ∧ t.1 = i.move D.star σ

namespace Boost

open Filter MvPolynomial Pace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ}

/-- Budget for input heights (logarithmic, per copy). -/
def budget (p : Pace L) : ℝ := (L : ℝ)^100 * p.light

def height (p : Pace L) : ℝ := lam L ^ 3 * p.N

def precision (p : Pace L) : ℝ := (m L : ℝ)^10 * p.N

structure SmallProbe (p : Pace L) {I : Type} [Fintype I] {k : ℕ}
    (f : (Fin k → I) → ℤ) : Prop where
  pos : 0 < k
  card : (Fintype.card I : ℝ) ≤ exp (budget p)
  bound w : |(f w : ℝ)| ≤ exp (budget p * k)

/-- Small polynomial parametrization over ℤ. -/
structure SmallFamily (p : Pace L) {I Param : Type}
    (A : I → MvPolynomial Param (MvPolynomial (Vars L) ℂ)) : Prop where
  norm z : ‖A z‖ ≤ exp (budget p)
  integer z : A z ∈ coeffsSubring _ (coeffsSubring _ ⊥)

/-- One-step dual boosting property. -/
structure Works (D : KeyData i cmp S) (hi lo : ℕ) (p : Pace L) : Prop where
  boost (e : n ↪ Lane L)
    {I : Type} [Fintype I] {k : ℕ} {f : (Fin k → I) → ℤ}
    (hf : SmallProbe p f)
    {Param : Type} {A E : I → MvPolynomial Param (MvPolynomial (Vars L) ℂ)}
    (hA : SmallFamily p A) (hE : SmallFamily p E)
    (model : InfinitePlace K × S → (I → MvPolynomial (Vars L) ℂ) → Prop)
    (hdeform : ∀ q : Param → qbar, (∀ a, IsOfFinOrder (q a)) →
      Deform D.views model (height p) (precision p)
        (fun z => pump e (fun _ => D.High hi) (eval (fun a => C (q a : ℂ)) (A z))))
    {j : ℕ} {β : Vars L →₀ ℕ}
    (hmin : lam L ^ 2 * k * p.N ≤ blockMass e p.w β)
    (hmax : ∑ l, laneMass p.w β l ≤ (m L : ℝ)^2 * k * p.N)
    (hne : ∃ a, coeff β (coeff a (splitDot f j A E)) ≠ 0) :
    ∃ t X E' j' β',
      model t (fun z => pump e (fun _ => D.Low lo t) (X z)) ∧
      coeff β' (splitDot f j' X E') ≠ 0 ∧
      (j' : ℝ) ≤ j + k / (m L : ℝ) ∧
      SameGrade e β β' ∧
      charge e p.w (D.wt t.2) β' ≤ D.κ / 2 * blockMass e p.w β

class Results : Prop where
  works {K : Type} [Field K] [NumberField K] {i : RootI K}
    {n : Type} [Fintype n] [DecidableEq n]
    {cmp : Comparison K n} {S : Marks K}
    (D : KeyData i cmp S) {hi lo : ℕ} (hhi : 0 < hi) (hlo : 0 < lo) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      (∀ j, ∃ X, D.Sample (p.w j) X) → Works D hi lo p

end Boost

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end
