import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part059Carry
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part086FormalHeight

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec
section

/-!
# Torus worlds: interface

We construct arithmetic moves for the mobile sensor from finitely many
logarithms of algebraic numbers, with a finite-place bridge to trivial
logarithms. The comparison and finite-level actions are taken through an
arbitrary natural representation of the affine group (with a probe).

`Spec` is the assembly input to the deduction of the p-adic logarithm law.
Its dependence on parameters allows varying height data after fixing the
finite level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Matrix Filter

variable {K : IntermediateField ℚ ℂ} {I B : Type} [Fintype B] [DecidableEq B]
  {c : Config} {J : Type}

structure Ready (A : AffRep I B) (L : LogData K I)
    [Fintype J] [DecidableEq J] (w : World B c J) : Prop where
  period : w.P false = A.period L
  height : w.H ≤ Real.exp ((c.s : ℝ)^40) * c.goodPrec
  valid : w.Valid
  good : w.Good
  localizes : w.Localizes
  remarks (σ : GK K) : w.Remarks σ (A.gal L c.n σ)

def Splits (A : AffRep I B) (L : LogData K I)
    [Fintype J] [DecidableEq J] (w w' : World B c J) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : L.Split p c.n) (σ : GK K),
    MoveBridge w w' (s.tau.comp (σ : GQ).toRingEquiv.toRingHom) s.tau
      (fun v => if v then 1 else A.gl 1 (-s.ell))
      (A.gl 1 s.shift * A.gal L c.n σ)

def HasWorlds (A : AffRep I B) (L : LogData K I) (c : Config) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J),
    (Fintype.card J : ℝ) ≤ Real.exp c.ℓ ∧
    ∃ w w' : World B c J,
      Ready A L w ∧ Ready A (LogData.zero K I) w' ∧ Splits A L w w'

def Spec : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (I B : Type) [Fintype I] [Fintype B] [DecidableEq B]
    (A : AffRep I B) (L : LogData K I),
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k n : ℕ,
    Real.log n ≤ Real.exp s → Real.log k ≤ Real.exp s →
    ∀ᶠ ℓ : ℝ in atTop,
      let c : Config := {s, k, n, ℓ}
      c.Valid B → HasWorlds A L c

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Flow
section

/-!
# Flow calculus

A natural action of additive translation by matrices gives, over a characteristic zero
field, a nilpotent matrix (infinitesimal action). Evaluating polynomials on it depends
only on a finite jet. Truncated exponential series give the original action back.
We use this to make algebraic transport moves for logarithms, and to compare with
actual translations at archimedean and nonarchimedean places.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Finset Polynomial

structure Flow (Z : Type) [Fintype Z] [DecidableEq Z] where
  step {R : Type} [CommRing R] : R → Matrix Z Z R
  map_step {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    (step x).map f = step (f x)
  step_zero {R : Type} [CommRing R] : step (0 : R) = 1
  step_add {R : Type} [CommRing R] (x y : R) : step (x+y) = step x * step y

namespace Flow

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)
variable {R S : Type} [CommRing R] [CommRing S]

theorem map_apply (f : R →+* S) (x : R) (i j : Z) :
    f (F.step x i j) = F.step (f x) i j :=
  congrArg (fun A => A i j) (F.map_step f x)

def gen (R : Type) [CommRing R] : Matrix Z Z R :=
  .of fun i j => (F.step (X : R[X]) i j).coeff 1

theorem map_gen (f : R →+* S) :
    (F.gen R).map f = F.gen S := by
  ext i j
  simp only [gen, Matrix.map_apply, Matrix.of_apply, ← Polynomial.coeff_map]
  have h := F.map_apply (mapRingHom f) X i j
  simp only [coe_mapRingHom, map_X] at h
  rw [h]

theorem eval_step (x : R) (i j : Z) :
    (F.step (X : R[X]) i j).eval x = F.step x i j := by
  have h := F.map_apply (evalRingHom x) X i j
  simpa using h

theorem gen_power_mem (A : Subring R) (h : ℕ) (i j : Z) :
    (F.gen R ^ h) i j ∈ A := by
  rw [← F.map_gen A.subtype, ← Matrix.map_pow _ _ _, Matrix.map_apply]
  exact Subtype.property _

theorem derivative_step [IsDomain R] [Infinite R] (i j : Z) :
    derivative (F.step (X : R[X]) i j) =
      ∑ k, C (F.gen R i k) * F.step X k j := by
  refine Polynomial.funext fun x => ?_
  have h : taylor x (F.step X i j) = F.step (taylor x X) i j :=
    F.map_apply (taylorAlgHom x).toRingHom X i j
  rw [← taylor_coeff_one, h, taylor_X, step_add, ← F.map_step C x,
    Matrix.mul_apply, finsetSum_coeff, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, coeff_mul_C, eval_mul, eval_C, eval_step]
  rfl

theorem gen_pow [IsDomain R] [Infinite R] (i j : Z) (h : ℕ) :
    (F.gen R ^ h) i j =
      (h.factorial : R) * (F.step (X : R[X]) i j).coeff h := by
  induction h generalizing i with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero,
      eval_step, step_zero]
  | succ h ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have heq := coeff_derivative (F.step (X : R[X]) i j) h
    rw [derivative_step, finsetSum_coeff] at heq
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm _ (h.factorial : R), mul_assoc, mul_comm _ ((F.step X i j).coeff _),
      ← heq, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [coeff_C_mul, mul_left_comm]

theorem gen_pow_card :
    F.gen ℤ ^ Fintype.card Z = 0 := by
  have hnil : IsNilpotent (F.gen ℤ) := by
    refine ⟨univ.sup (fun ij : Z × Z =>
      (F.step (X : ℤ[X]) ij.1 ij.2).natDegree) + 1, ?_⟩
    ext i j
    rw [gen_pow, coeff_eq_zero_of_natDegree_lt, mul_zero, Matrix.zero_apply]
    refine Nat.lt_succ_of_le ?_
    exact le_sup (f := fun ij : Z × Z => (F.step (X : ℤ[X]) ij.1 ij.2).natDegree)
      (mem_univ (i,j))
  have cp : (F.gen ℤ).charpoly = X ^ Fintype.card Z :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  have h := Matrix.aeval_self_charpoly (F.gen ℤ)
  rwa [cp, map_pow, aeval_X] at h

theorem gen_pow_of_card_le (R : Type) [CommRing R] {h : ℕ} (hle : Fintype.card Z ≤ h) :
    F.gen R ^ h = 0 := by
  refine pow_eq_zero_of_le hle ?_
  rw [← F.map_gen (Int.castRingHom R), ← Matrix.map_pow, gen_pow_card]
  simp

/-- Evaluate a jet polynomial at the infinitesimal generator. -/
def jet : R[X] →ₐ[R] Matrix Z Z R := aeval (F.gen R)

theorem jet_eq_sum (p : R[X]) :
    F.jet p = ∑ h ∈ range (Fintype.card Z), p.coeff h • F.gen R ^ h := by
  rw [jet, aeval_eq_sum_range' (n := Fintype.card Z + p.natDegree + 1) (by omega)]
  refine (sum_subset (range_mono (by omega)) (fun h hh hn => ?_)).symm
  rw [F.gen_pow_of_card_le R (not_lt.mp (mt mem_range.mpr hn)), smul_zero]

theorem jet_apply (p : R[X]) (i j : Z) :
    F.jet p i j = ∑ h ∈ range (Fintype.card Z), p.coeff h * (F.gen R ^ h) i j := by
  rw [jet_eq_sum, Matrix.sum_apply]
  rfl

theorem jet_mem (A : Subring R) {p : R[X]} (h : ∀ h < Fintype.card Z, p.coeff h ∈ A)
    (i j : Z) : F.jet p i j ∈ A := by
  rw [jet_apply]
  exact A.sum_mem fun h₀ h₁ => A.mul_mem (h _ (mem_range.mp h₁)) (F.gen_power_mem ..)

theorem map_jet (f : R →+* S) (p : R[X]) :
    (F.jet p).map f = F.jet (p.map f) := by
  ext i j
  rw [Matrix.map_apply, jet_apply, jet_apply, map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [coeff_map, map_mul, ← F.map_gen f, ← Matrix.map_pow, Matrix.map_apply]

theorem jet_congr {p q : R[X]} (h : ∀ h < Fintype.card Z, p.coeff h = q.coeff h) :
    F.jet p = F.jet q := by
  rw [jet_eq_sum, jet_eq_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem jet_C_mul (x : R) (p : R[X]) :
    F.jet (C x * p) = x • F.jet p := by
  rw [← smul_eq_C_mul, map_smul]

theorem commute_gen [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) : Commute T (F.gen R) := by
  ext i j
  have eq : ∑ k, C (T i k) * F.step X k j = ∑ k, F.step X i k * C (T k j) := by
    refine Polynomial.funext fun x => ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_step]
    exact congrArg (fun A => A i j) (h x)
  replace eq := congrArg (fun p => p.coeff 1) eq
  simp only [finsetSum_coeff, coeff_C_mul, coeff_mul_C] at eq
  simpa only [Matrix.mul_apply, gen, Matrix.of_apply] using eq

theorem commute_jet [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) (p : R[X]) : Commute T (F.jet p) := by
  rw [jet_eq_sum]
  exact Commute.sum_right _ _ _ fun i _ => ((F.commute_gen h).pow_right i).smul_right _

variable {K : Type} [Field K] [CharZero K]

theorem jet_exp {p : K[X]} {x : K}
    (hp : ∀ h < Fintype.card Z, p.coeff h = x ^ h / h.factorial) :
    F.jet p = F.step x := by
  ext i j
  rw [jet_apply, ← eval_step]
  set q := F.step (X : K[X]) i j
  rw [eval_eq_sum_range' (n := Fintype.card Z + q.natDegree + 1) (by omega)]
  have hf (h : ℕ) : (h.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  trans ∑ h ∈ range (Fintype.card Z), q.coeff h * x ^ h
  · refine sum_congr rfl fun h hh => ?_
    rw [hp h (mem_range.mp hh), gen_pow, ← mul_assoc, div_mul_cancel₀ _ (hf h), mul_comm]
  · refine sum_subset (range_mono (by omega)) (fun h _ hn => ?_)
    have hh := F.gen_pow (R := K) i j h
    rw [gen_pow_of_card_le _ _ (not_lt.mp (mt mem_range.mpr hn)), Matrix.zero_apply] at hh
    have : q.coeff h = 0 := (mul_eq_zero.mp hh.symm).resolve_left (hf h)
    rw [this, zero_mul]

end Flow

/-! ## Taylor polynomials -/

def pref {R : Type*} [Semiring R] (t : ℕ) (a : ℕ → R) : R[X] :=
  ∑ h ∈ range t, monomial h (a h)

theorem coeff_pref {R : Type*} [Semiring R] {t h : ℕ} (a : ℕ → R) (hh : h < t) :
    (pref t a).coeff h = a h := by
  simp [pref, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, hh]

theorem natDegree_pref {R : Type*} [Semiring R] {t : ℕ} (a : ℕ → R) (ht : 0 < t) :
    (pref t a).natDegree < t := by
  have : (pref t a).natDegree ≤ t-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun h hh =>
      (natDegree_monomial_le ..).trans (by rw [mem_range] at hh; omega))
  omega

theorem eval_pref {R : Type*} [Semiring R] (t : ℕ) (a : ℕ → R) (x : R) :
    (pref t a).eval x = ∑ h ∈ range t, a h * x^h := by
  simp [pref, eval_finsetSum]

def expPoly {K : Type*} [Field K] (t : ℕ) (x : K) : K[X] :=
  pref t (fun h => x ^ h / h.factorial)

def taylorPoly (t : ℕ) (f : ℂ → ℂ) (x : ℂ) : ℂ[X] :=
  pref t (fun h => iteratedDeriv h f x / h.factorial)

theorem coeff_taylorPoly {t h : ℕ} (f : ℂ → ℂ) (x : ℂ) (hh : h < t) :
    (taylorPoly t f x).coeff h = iteratedDeriv h f x / h.factorial :=
  coeff_pref _ hh

theorem iteratedDeriv_wave (h : ℕ) (a x : ℂ) :
    iteratedDeriv h (fun z => Complex.exp (a*z)) x = a ^ h * Complex.exp (a*x) := by
  have he : iteratedDeriv h Complex.exp = Complex.exp := by
    induction h with
    | zero => simp
    | succ h ih => rwa [iteratedDeriv_succ', Complex.deriv_exp]
  rw [iteratedDeriv_comp_const_mul Complex.contDiff_exp, he]

theorem taylorPoly_wave_zero (t : ℕ) (a : ℂ) :
    taylorPoly t (fun z => Complex.exp (a*z)) 0 = expPoly t a := by
  simp only [taylorPoly, iteratedDeriv_wave, mul_zero, Complex.exp_zero, mul_one, expPoly]

/-! ## Entire-functions algebra -/

def entire : Subalgebra ℂ (ℂ → ℂ) := {
  carrier := {f | Differentiable ℂ f}
  , add_mem' hf hg := Differentiable.add hf hg
  mul_mem' hf hg := Differentiable.mul hf hg
  algebraMap_mem' _ := differentiable_const _ }

abbrev Entire := ↥entire

def ev (x : ℂ) : Entire →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ _ x).comp entire.val

namespace Entire

theorem ext {f g : Entire} (h : ∀ x, ev x f = ev x g) : f = g :=
  Subtype.ext (funext h)

theorem diff (f : Entire) : Differentiable ℂ (fun x => ev x f) := f.property

def z : Entire := ⟨id, differentiable_id⟩

@[simp] theorem ev_z (x : ℂ) : ev x z = x := rfl

def poly : ℂ[X] →ₐ[ℂ] Entire := aeval z

@[simp] theorem ev_poly (x : ℂ) (p : ℂ[X]) : ev x (poly p) = p.eval x := by
  rw [poly, ← aeval_algHom_apply, ev_z]
  rfl

def shift (a : ℂ) : Entire →ₐ[ℂ] Entire where
  toFun f := ⟨fun x => ev (x+a) f, (diff f).comp (differentiable_id.add_const a)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem ev_shift (x a : ℂ) (f : Entire) : ev x (shift a f) = ev (x+a) f := rfl

end Entire

/-- `exp(a z)` as an entire function. -/
def wave (a : ℂ) : Entire :=
  ⟨fun x => Complex.exp (a*x), by
    show Differentiable ℂ _
    fun_prop⟩

@[simp] theorem ev_wave (x a : ℂ) : ev x (wave a) = Complex.exp (a*x) := rfl

theorem wave_add (a b : ℂ) : wave (a+b) = wave a * wave b := by
  refine Entire.ext fun x => ?_
  rw [ev_wave, add_mul, Complex.exp_add, map_mul, ev_wave, ev_wave]

theorem coeff_taylorPoly_mul {t h : ℕ} (f g : ℂ → ℂ) (x : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : h < t) :
    (taylorPoly t (f*g) x).coeff h =
      (taylorPoly t f x * taylorPoly t g x).coeff h := by
  rw [coeff_taylorPoly _ _ hh, iteratedDeriv_mul hf.contDiff.contDiffAt hg.contDiff.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp only
  rw [Nat.cast_choose _ (by omega), coeff_taylorPoly _ _ (by omega),
    coeff_taylorPoly _ _ (by omega)]
  have : (↑h.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  field_simp

namespace Flow
variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem jet_const (x a : ℂ) :
    F.jet (taylorPoly (Fintype.card Z) (fun _ => a) x) =
      algebraMap ℂ (Matrix Z Z ℂ) a := by
  rw [← F.jet.commutes]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh, iteratedDeriv_const, algebraMap_eq, coeff_C]
  split
  next he => simp [he]
  next => simp

/-- Evaluate an entire function at a point plus the infinitesimal generator. -/
def eval (x : ℂ) : Entire →ₐ[ℂ] Matrix Z Z ℂ where
  toFun f := F.jet (taylorPoly (Fintype.card Z) (fun y => ev y f) x)
  map_one' := (F.jet_const x 1).trans (map_one _)
  map_zero' := (F.jet_const x 0).trans (map_zero _)
  commutes' := F.jet_const x
  map_mul' f g := by
    rw [← map_mul]
    exact F.jet_congr fun _ hh =>
      coeff_taylorPoly_mul _ _ x (Entire.diff f) (Entire.diff g) hh
  map_add' f g := by
    rw [← map_add]
    refine F.jet_congr fun h hh => ?_
    rw [coeff_add, coeff_taylorPoly _ _ hh, coeff_taylorPoly _ _ hh, coeff_taylorPoly _ _ hh,
      ← add_div, ← iteratedDeriv_add (Entire.diff f).contDiff.contDiffAt
        (Entire.diff g).contDiff.contDiffAt]
    rfl

theorem eval_eq (x : ℂ) (f : Entire) :
    F.eval x f = F.jet (taylorPoly (Fintype.card Z) (fun y => ev y f) x) := rfl

theorem eval_z (x : ℂ) : F.eval x Entire.z = F.jet (X + C x) := by
  rw [eval_eq]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh]
  change iteratedDeriv h id x / _ = _
  rw [iteratedDeriv_id, coeff_add, coeff_X, coeff_C]
  match h with
  | 0 | 1 => simp
  | _ + 2 => simp

theorem eval_poly (x : ℂ) (p : ℂ[X]) :
    F.eval x (Entire.poly p) = F.jet (p.comp (X + C x)) := by
  rw [Entire.poly, ← aeval_algHom_apply, eval_z, aeval_algHom_apply]
  rfl

theorem jet_expPoly {K : Type} [Field K] [CharZero K] {t : ℕ}
    (ht : Fintype.card Z ≤ t) (a : K) : F.jet (expPoly t a) = F.step a :=
  F.jet_exp fun _ hh => coeff_pref _ (hh.trans_le ht)

theorem eval_wave (x a : ℂ) :
    F.eval x (wave a) = Complex.exp (a*x) • F.step a := by
  rw [eval_eq, ← F.jet_expPoly le_rfl, ← jet_C_mul]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh, coeff_C_mul, expPoly, coeff_pref _ hh]
  simp only [ev_wave, iteratedDeriv_wave]
  ring

/-- Harmless constant for finite-jet evaluation. -/
def evalCost : ℝ :=
  1 + ∑ h ∈ range (Fintype.card Z), ∑ i, ∑ j, ‖(F.gen ℂ ^ h) i j‖

theorem evalCost_ge : 1 ≤ F.evalCost := by
  rw [evalCost]
  exact le_add_of_nonneg_right (by positivity)

theorem norm_eval_le {x : ℂ} (hx : ‖x‖ ≤ 1) {f : Entire} {b : ℝ}
    (hf : ∀ y, ‖y‖ ≤ 2 → ‖ev y f‖ ≤ b) (i j : Z) :
    ‖F.eval x f i j‖ ≤ b * F.evalCost := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hf 0 (by simp))
  have hs : ∀ y ∈ Metric.sphere x 1, ‖ev y f‖ ≤ b := by
    intro y hy
    apply hf
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    simpa using (norm_add_le (y-x) x).trans (show _ ≤ 2 by linarith)
  rw [eval_eq, jet_apply, evalCost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)
  rw [mul_sum]
  refine norm_sum_le_of_le _ (fun h hh => ?_)
  rw [coeff_taylorPoly _ _ (mem_range.mp hh), norm_mul, norm_div, Complex.norm_natCast]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hb
  · rw [div_le_iff₀' (by positivity)]
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le h one_pos
      (Entire.diff f).diffContOnCl hs
  · trans ∑ j, ‖(F.gen ℂ ^ h) i j‖
    · exact single_le_sum (f := fun j => ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ j)
    · exact single_le_sum (f := fun i => ∑ j, ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ i)

end Flow
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
section

/-!
# The arithmetic translation kernel

This file defines the central building block for moves of the mobile register
on a torus. For `α` the ratio of endpoint coordinates, `y` an n-th root
determined by the handle displacement and `F` the register-flow action for
the coordinate, we want to simulate

* if `y = exp(l/n)`, apply the matrix `F.step l`;
* otherwise return zero.

Here `l` is a chosen complex logarithm of `α`, for the desired path.
Fourier inversion over the modes `a` mod `n` and the jet-evaluation
calculus for `F` would do this exactly using `exp(l x)`. We implement
a polynomial version. The choice of logarithm is only in the parameters.

Crucially we tensor an extra buffer index `i<m`; we replace `exp(l x)`
by a polynomial matrix `datum` acting on the buffer. Its eigenvalues are

  `Q(x+j) * α^(-j)`,  `j<m`

for an adjustable polynomial `Q`. Its eigenvectors are chosen via cardinal
polynomials so the datum, after peeling off `exp(l x)`, has approximate
periodicity (in a low-rank sense). This will let us localize arbitrary moves.

We also give the integral scaling needed before passing to arithmetic means
and p-adic bridges.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel

open Finset Polynomial

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
variable {n m : ℕ}

def layer (α : K) (Q : K[X]) (i k j : Fin m) : K[X] :=
  C (α⁻¹ ^ j.val) * (cardinal i ((X : K[X])+j.val) * cardinal j (-(X : K[X])+k.val) *
    Q.comp ((X : K[X])+j.val))

def datum (m : ℕ) (α : K) (Q : K[X]) : Matrix (Fin m) (Fin m) K[X] :=
  .of fun i k => ∑ j, layer α Q i k j

def coord (a : Fin n) : K := (a.val : K) / n

def shift (a : Fin n) : K[X] := X + C (coord a)

def weight (y : K) (a : Fin n) : K := y⁻¹ ^ a.val / n

def term (α : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) : K[X] :=
  C (weight y a) * (layer α Q i k j).comp (shift a)

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

def block (n : ℕ) (α : K) (Q : K[X]) (y : K) (i k : Fin m) : Matrix Z Z K :=
  ∑ a : Fin n, ∑ j, F.jet (term α Q y i k a j)

theorem block_datum (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    block F n α Q y i k =
      ∑ a : Fin n, weight y a • F.jet ((datum m α Q i k).comp (shift a)) := by
  unfold datum block
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.of_apply, Polynomial.sum_comp, map_sum, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => F.jet_C_mul ..

theorem term_map (f : K →+* L) (α : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n)
    (j : Fin m) :
    (term α Q y i k a j).map f = term (f α) (Q.map f) (f y) i k a j := by
  simp only [term, layer, shift, coord, weight, Polynomial.map_mul, map_comp, polyMap_cardinal,
    Polynomial.map_add, Polynomial.map_neg, Polynomial.map_natCast, map_X, map_C, map_div₀,
    map_pow, Polynomial.map_pow, map_inv₀, map_natCast]

theorem block_map (f : K →+* L) (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    (block F n α Q y i k).map f = block F n (f α) (Q.map f) (f y) i k := by
  ext z z'
  simp only [Matrix.map_apply, block, Matrix.sum_apply, map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  rw [← term_map, ← F.map_jet, Matrix.map_apply]

theorem block_commute {T : Matrix Z Z K} (h : ∀ x, Commute T (F.step x))
    (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    Commute T (block F n α Q y i k) :=
  Commute.sum_right _ _ _ fun _ _ =>
    Commute.sum_right _ _ _ fun _ _ => F.commute_jet h _

theorem term_poly_mul (α : K) (P Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) :
    term α (P * Q) y i k a j =
      P.comp ((shift a : K[X]) + j.val) * term α Q y i k a j := by
  simp only [term, layer, mul_comp, comp_assoc, add_comp, X_comp, natCast_comp]
  ring

theorem term_C_mul (α c : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) :
    term α (C c * Q) y i k a j = C c * term α Q y i k a j := by
  rw [term_poly_mul, C_comp]

theorem block_C_mul (α c : K) (Q : K[X]) (y : K) (i k : Fin m) :
    block F n α (C c * Q) y i k = c • block F n α Q y i k := by
  simp only [block, term_C_mul, Flow.jet_C_mul, Finset.smul_sum]

theorem block_sum {ι : Type*} (s : Finset ι) (α : K) (Q : ι → K[X]) (y : K) (i k : Fin m) :
    block F n α (∑ l ∈ s, Q l) y i k = ∑ l ∈ s, block F n α (Q l) y i k := by
  unfold block
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := s)]
  simp only [term, layer, Polynomial.sum_comp, mul_sum, map_sum]

/-! ## Parameterization -/

variable {t : ℕ}

/-- Polynomial from parameters, with a natural scaling factor. -/
def param (s : ℕ) (p : Fin t → K) : K[X] :=
  C (s : K) * interp p

theorem param_map (s : ℕ) (p : Fin t → K) (f : K →+* L) :
    (param s p).map f = param s (fun j => f (p j)) := by
  rw [param, Polynomial.map_mul, map_C, interp_map, param, map_natCast]

theorem natDegree_param (s : ℕ) (ht : 0 < t) (p : Fin t → K) :
    (param s p).natDegree < t :=
  (natDegree_C_mul_le ..).trans_lt (natDegree_interp ht p)

theorem exists_param {s : ℕ} (hs : 0 < s) {Q : K[X]} (hQ : Q.natDegree < t) :
    ∃ p : Fin t → K, param s p = Q := by
  let P := C (s : K)⁻¹ * Q
  refine ⟨fun i => P.eval (i.val : K), ?_⟩
  rw [param, interp_eq ((natDegree_C_mul_le ..).trans_lt hQ), ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs.ne'), C_1, one_mul]

def basis (s : ℕ) (l : Fin t) : K[X] :=
  C (s : K) * cardinal l X

theorem basis_map (s : ℕ) (l : Fin t) (f : K →+* L) :
    (basis s l).map f = basis s l := by
  rw [basis, Polynomial.map_mul, map_C, map_natCast, polyMap_cardinal,
    map_X, basis]

theorem block_param (s : ℕ) (α : K) (p : Fin t → K) (y : K) (i k : Fin m) :
    block F n α (param s p) y i k =
      ∑ l, p l • block F n α (basis s l) y i k := by
  have h : param s p = ∑ l, C (p l) * basis s l := by
    rw [param, interp, mul_sum]
    exact sum_congr rfl fun l _ => mul_left_comm _ _ _
  rw [h, block_sum]
  exact sum_congr rfl fun l _ => block_C_mul ..

def symbolic {ι : Type} (n s : ℕ) (α : K) (v : Fin t → ι) (y : K) (i k : Fin m) :
    Matrix Z Z (MvPolynomial ι K) :=
  .of fun z z' =>
    ∑ l : Fin t, MvPolynomial.X (v l) *
      MvPolynomial.C (block F n α (basis s l) y i k z z')

theorem eval_symbolic {ι : Type} (s : ℕ) (α : K) (v : Fin t → ι)
    (f : K →+* L) (u : ι → L) (y : K) (i k : Fin m) :
    (symbolic F n s α v y i k).map (MvPolynomial.eval₂Hom f u) =
      block F n (f α) (param s (u ∘ v)) (f y) i k := by
  ext z z'
  rw [block_param, Matrix.map_apply, symbolic, Matrix.of_apply, Matrix.sum_apply, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    ← basis_map _ _ f, ← block_map]
  rfl

/-! ## Integral control -/

/-- Integer scaling factor used in each kernel. `d` clears `α⁻¹`; `r` is
normally the register dimension (jet length). -/
def scale (n m t r d : ℕ) : ℕ :=
  (n*d) * (d^m * (binDen n m r^2 * binDen n m r^2 * binDen n t r^2))

theorem scale_pos {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (m t r : ℕ) :
    0 < scale n m t r d := by
  unfold scale
  have := binDen.pos hn m r
  have := binDen.pos hn t r
  positivity

variable {d : ℕ} {S : Subring K}

theorem coord_cleared (a : Fin n) :
    Cleared ⊥ n (coord (K := K) a) := by
  have := a.isLt
  rw [Cleared, coord, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact natCast_mem _ _

theorem weight_cleared (a : Fin n) {y : K}
    (hy : Cleared S d (y⁻¹ ^ a.val)) :
    Cleared S (n*d) (weight y a) := by
  have := a.isLt
  rw [Cleared, weight, Nat.cast_mul, mul_comm (n : K), mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact hy

theorem term_clearsJet {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (a : Fin n) (hy : Cleared S d (y⁻¹ ^ a.val))
    (i k j : Fin m) (r : ℕ) :
    ClearsJet S r (scale n m t r d) (term α (interp p) y i k a j) := by
  have e₁ : shift a + (j.val : K[X]) =
      C (coord a + (j.val : K)) + X * C 1 := by
    simp only [shift, map_add, map_natCast, map_one]; ring
  have e₂ : -shift a + (k.val : K[X]) =
      C ((k.val : K) - coord a) + X * C (-1) := by
    simp only [shift, map_sub, map_natCast, map_neg, map_one]; ring
  have h₁ : Cleared ⊥ n (coord a + (j.val : K)) :=
    (coord_cleared a).add (.of_mem (natCast_mem _ _))
  have h₂ : Cleared ⊥ n ((k.val : K) - coord a) :=
    (Cleared.of_mem (natCast_mem _ _)).sub (coord_cleared a)
  have hpow : Cleared S (d^m) (α⁻¹ ^ j.val) := by
    refine Cleared.mono ?_ (pow_dvd_pow d j.isLt.le)
    rw [Cleared, Nat.cast_pow, ← mul_pow]
    exact S.pow_mem hα _
  refine ClearsJet.C_mul (weight_cleared a hy) ?_
  simp only [layer, mul_comp, C_comp, comp_assoc, comp_cardinal, add_comp, neg_comp,
    X_comp, natCast_comp, e₁, e₂]
  exact ClearsJet.C_mul hpow (((ClearsJet.cardinal h₁ S.one_mem i).mul
    (.cardinal h₂ (S.neg_mem S.one_mem) j)).mul (.interp hp h₁ S.one_mem))

omit [CharZero K] in
theorem y_cleared (a : Fin n)
    (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α) :
    Cleared S d (y⁻¹ ^ a.val) := by
  have := a.isLt
  refine hpow _ (by omega) ?_
  rw [mul_pow, pow_right_comm, inv_pow, hy]
  have he : (d : K)^n = (d : K)^(n-a.val) * (d : K)^a.val := by
    rw [← pow_add, Nat.sub_add_cancel a.isLt.le]
  rw [he, mul_assoc, ← mul_pow]
  exact S.mul_mem (S.pow_mem (natCast_mem _ _) _) (S.pow_mem hα _)

theorem term_mem (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α)
    (i k j : Fin m) (a : Fin n) (z z' : Z) :
    F.jet (term α (param (scale n m t (Fintype.card Z) d) p) y i k a j) z z' ∈ S := by
  refine F.jet_mem _ (fun h hh => ?_) _ _
  rw [param, term_C_mul, coeff_C_mul]
  exact term_clearsJet hp hα a (y_cleared a hpow hα hy) i k j _ _ hh

theorem block_mem (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α)
    (i k : Fin m) (z z' : Z) :
    block F n α (param (scale n m t (Fintype.card Z) d) p) y i k z z' ∈ S := by
  simp only [block, Matrix.sum_apply]
  exact S.sum_mem fun a _ => S.sum_mem fun j _ => term_mem F hpow hp hα hy i k j a z z'

/-! ## Eigenvectors of the datum -/

def V (m : ℕ) (x : K) : Matrix (Fin m) (Fin m) K :=
  .of fun i j => cardinal i (x+j.val)

theorem V_zero : V m (0 : K) = 1 := by
  ext i j
  rw [V, Matrix.of_apply, zero_add, cardinal_fin, Matrix.one_apply]

theorem V_add (x y : K) : V m (x+y) = V m x * V m y := by
  ext i j
  simp only [V, Matrix.of_apply, Matrix.mul_apply]
  rw [add_assoc, cardinal_add]

theorem V_inv (x : K) : V m x * V m (-x) = 1 := by
  rw [← V_add, add_neg_cancel, V_zero]

def dataset (m : ℕ) (α : K) (Q : K[X]) (x : K) : Matrix (Fin m) (Fin m) K :=
  (datum m α Q).map (eval x)

def eig (α : K) (Q : K[X]) (x : K) (j : Fin m) : K :=
  α⁻¹ ^ j.val * Q.eval (x+j.val)

theorem dataset_eq (α : K) (Q : K[X]) (x : K) :
    dataset m α Q x = V m x * Matrix.diagonal (eig α Q x) * V m (-x) := by
  ext i k
  rw [dataset, datum, Matrix.map_apply, Matrix.of_apply, eval_finsetSum, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [layer, eval_mul, eval_C, eval_comp, eval_cardinal, eval_add, eval_X, eval_neg,
    eval_natCast, Matrix.mul_diagonal, V, Matrix.of_apply, eig]
  ring

theorem dataset_sub (α : K) (Q : K[X]) (x c : K) (i k : Fin m) :
    (dataset m α Q x - c • 1) i k =
      ∑ j, V m x i j * (eig α Q x j - c) * V m (-x) j k := by
  rw [dataset_eq, ← V_inv x, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_apply, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  ring

theorem dataset_mul (α : K) (Q : K[X]) (x : K) (i j : Fin m) :
    (dataset m α Q x * V m x) i j = V m x i j * eig α Q x j := by
  rw [dataset_eq, Matrix.mul_assoc, ← V_add, neg_add_cancel, V_zero, Matrix.mul_one,
    Matrix.mul_diagonal]

open Complex (exp)

def peeled (m : ℕ) (l : ℂ) (Q : ℂ[X]) (x : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  exp (-l*x) • dataset m (exp l) Q x

theorem peeled_mul (l : ℂ) (Q : ℂ[X]) (x : ℂ) (i j : Fin m) :
    (peeled m l Q x * V m x) i j =
      V m x i j * (exp (-l*(x+j.val)) * Q.eval (x+j.val)) := by
  rw [peeled, smul_mul_assoc, Matrix.smul_apply, dataset_mul, smul_eq_mul, eig,
    mul_add, Complex.exp_add, mul_comm (-l) (j.val : ℂ), Complex.exp_nat_mul, Complex.exp_neg]
  ring

theorem peeled_shift (l : ℂ) (Q : ℂ[X]) (x : ℂ) (d : ℤ) (i j : Fin m)
    (h : (j.val : ℤ) - d ∈ Set.Ico 0 (m : ℤ)) :
    (peeled m l Q (x+d) * V m x) i j =
      (peeled m l Q x * V m x) i j := by
  obtain ⟨hl,hu⟩ := h
  let j' : Fin m := ⟨((j.val : ℤ)-d).toNat, by omega⟩
  have he : x + d + j'.val = x + j.val := by
    rw [add_assoc]
    congr 1
    exact_mod_cast (show d + j'.val = j.val by dsimp [j']; omega)
  have hv (k : Fin m) : V m (x+d) k j' = V m x k j := by
    simp [V, he]
  trans (peeled m l Q (x+d) * V m (x+d)) i j'
  · simp only [Matrix.mul_apply, hv]
  · rw [peeled_mul, peeled_mul, he, hv]

/-! ## Archimedean transform -/

def transform (n : ℕ) (y : ℂ) : Entire →ₗ[ℂ] Matrix Z Z ℂ :=
  ∑ a : Fin n, weight y a • (F.eval (coord a)).toLinearMap

theorem transform_eq (y : ℂ) (f : Entire) :
    transform F n y f =
      ∑ a : Fin n, weight y a • F.eval (coord a) f := by
  rw [transform, LinearMap.sum_apply]
  rfl

def kernel (m : ℕ) (α : ℂ) (Q : ℂ[X]) : Matrix (Fin m) (Fin m) Entire :=
  (datum m α Q).map Entire.poly

theorem kernel_eval (α : ℂ) (Q : ℂ[X]) (x : ℂ) (i k : Fin m) :
    ev x (kernel m α Q i k) = dataset m α Q x i k :=
  Entire.ev_poly ..

theorem transform_kernel (α : ℂ) (Q : ℂ[X]) (y : ℂ) (i k : Fin m) :
    transform F n y (kernel m α Q i k) = block F n α Q y i k := by
  rw [transform_eq, block_datum, kernel, Matrix.map_apply]
  exact sum_congr rfl fun a _ => by rw [Flow.eval_poly]; rfl

variable [NeZero n]

theorem transform_wave {l y : ℂ} (hy : y^n = exp l) :
    transform F n y (wave l) = if y = exp (l / n) then F.step l else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hy
    exact Complex.exp_ne_zero _ hy.symm
  set r := exp (l / n) / y
  have hr : r^n = 1 := by
    unfold r
    rw [div_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn, hy,
      div_self (Complex.exp_ne_zero _)]
  rw [transform_eq]
  trans ((∑ a ∈ range n, r^a) / (n : ℂ)) • F.step l
  · rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div, Finset.sum_smul]
    refine sum_congr rfl fun a _ => ?_
    rw [Flow.eval_wave, smul_smul, weight, coord,
      show l * (a.val / (n : ℂ)) = a.val * (l / (n : ℂ)) by ring, Complex.exp_nat_mul]
    congr 1
    dsimp [r]
    rw [div_eq_mul_inv (exp _), mul_pow]
    ring
  · have : r = 1 ↔ y = exp (l/n) := (div_eq_one_iff_eq hy0).trans eq_comm
    simp only [← this]
    split
    next h => simp [h]
    next h => simp [geom_sum_eq h, hr]

theorem norm_transform_le {y α : ℂ} {A b : ℝ} (hA : 1 ≤ A)
    (hy : y^n = α) (hα : ‖α⁻¹‖ ≤ A)
    {f : Entire} (hf : ∀ x, ‖x‖ ≤ 2 → ‖ev x f‖ ≤ b) (z z' : Z) :
    ‖transform F n y f z z'‖ ≤ A * (b * F.evalCost) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have w (a : Fin n) : ‖weight y a‖ ≤ A/n := by
    rw [weight, norm_div, norm_pow, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hn.le
    obtain h|h := le_total ‖y⁻¹‖ 1
    · exact (pow_le_one₀ (norm_nonneg _) h).trans hA
    · exact (pow_le_pow_right₀ h a.isLt.le).trans (by rw [← norm_pow, inv_pow, hy]; exact hα)
  rw [transform_eq, Matrix.sum_apply]
  have e : A * (b * F.evalCost) =
      ∑ _a : Fin n, (A/n) * (b * F.evalCost) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc (n : ℝ),
      mul_div_cancel₀ _ hn.ne']
  rw [e]
  refine norm_sum_le_of_le _ (fun a _ => ?_)
  rw [Matrix.smul_apply, norm_smul]
  have hc : ‖(coord a : ℂ)‖ ≤ 1 := by
    rw [coord, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hn]
    exact_mod_cast a.isLt.le
  exact mul_le_mul (w a) (F.norm_eval_le hc hf ..) (norm_nonneg _) (by positivity)

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Padic
section

/-!
# Splitting the kernel at a p-adic place

For a small p-adic logarithm `l` of `α`, shift roots to roots of unity and
replace `Q` with `Q(x) exp(-lx)` (using Taylor truncation for the last factor).
The move at the split point matches the original after gauge by through-`l`
translation, up to an exponentially small error. Crucially:

* the error **does not** depend on the larger interpolation length at the split point;
* parameter sizes are needed only on the source;
* by integrality after the scaling in both parameterizations (which need not
  match; at the target scaling is irrelevant), we can work through a full
  product of moves without error amplification.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Finset Polynomial
open IsUltrametricDist

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

structure PCong (t : ℕ) (x y : K) : Prop where
  le : ‖x‖ ≤ 1
  error : ‖x - y‖ ≤ Real.exp (-t)

namespace PCong
variable {t : ℕ} {x y z w : K}

omit [IsUltrametricDist K] in
theorem refl (h : ‖x‖ ≤ 1) : PCong t x x := ⟨h, by simp; positivity⟩

omit [IsUltrametricDist K] in
theorem zero : PCong t (0:K) 0 := refl (by simp)

theorem right (h : PCong t x y) : ‖y‖ ≤ 1 := by
  rw [← sub_sub_cancel x y, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans (max_le h.le (by
    rw [norm_neg]
    exact h.error.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))

theorem add (h : PCong t x y) (h' : PCong t z w) : PCong t (x+z) (y+w) where
  le := (norm_add_le_max ..).trans (max_le h.le h'.le)
  error := by
    rw [add_sub_add_comm]
    exact (norm_add_le_max ..).trans (max_le h.error h'.error)

theorem mul (h : PCong t x y) (h' : PCong t z w) : PCong t (x*z) (y*w) where
  le := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h.le).trans h'.le)
  error := by
    rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · exact (mul_le_of_le_one_right (norm_nonneg _) h'.le).trans h.error
    · exact (mul_le_of_le_one_left (norm_nonneg _) h.right).trans h'.error

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → K} (h : ∀ i ∈ s, PCong t (f i) (g i)) :
    PCong t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero : PCong t (0 : K) 0)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    rw [forall_mem_insert] at h
    exact h.1.add (ih h.2)

variable {I J L : Type*}

def Mat (t : ℕ) (A B : Matrix I J K) : Prop := ∀ i j, PCong t (A i j) (B i j)

omit [IsUltrametricDist K] in
theorem Mat.refl {A : Matrix I J K} (h : ∀ i j, ‖A i j‖ ≤ 1) : Mat t A A :=
  fun i j => PCong.refl (h i j)

theorem Mat.mul [Fintype J] {A B : Matrix I J K} {C D : Matrix J L K}
    (h : Mat t A B) (h' : Mat t C D) : Mat t (A*C) (B*D) :=
  fun _ _ => PCong.sum fun _ _ => (h _ _).mul (h' _ _)

theorem Mat.sum {s : Finset L} {A B : L → Matrix I J K} (h : ∀ i ∈ s, Mat t (A i) (B i)) :
    Mat t (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact PCong.sum fun k hk => h k hk i j

end PCong

variable (K) in
def integers : Subring K := {
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := show ‖(0:K)‖ ≤ 1 by simp
  one_mem' := show ‖(1:K)‖ ≤ 1 by simp
  neg_mem' {x} hx := (norm_neg x).trans_le hx
  , add_mem' hx hy := (norm_add_le_max ..).trans (max_le hx hy)
  mul_mem' hx hy := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy) }

theorem of_pow_mem_integers {n : ℕ} (x : K) (hn : 0 < n) (h : x^n ∈ integers K) :
    x ∈ integers K := by
  show ‖x‖ ≤ 1
  change ‖x ^ n‖ ≤ 1 at h
  rw [norm_pow] at h
  by_contra! hh
  exact not_le.mpr (one_lt_pow₀ hh hn.ne') h

end Ultrametric

namespace Flow
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem jet_pCong {t : ℕ} {P Q : K[X]}
    (h : ∀ i < Fintype.card Z, PCong t (P.coeff i) (Q.coeff i)) :
    PCong.Mat t (F.jet P) (F.jet Q) := by
  intro i j
  rw [jet_apply, jet_apply]
  exact PCong.sum fun a ha =>
    (h _ (mem_range.mp ha)).mul (.refl (F.gen_power_mem (integers K) a i j))

theorem step_integral {x : K} (hx : ‖x‖ ≤ 1) (i j : Z) : ‖F.step x i j‖ ≤ 1 :=
  F.map_apply (integers K).subtype ⟨x,hx⟩ i j ▸ (F.step (⟨x,hx⟩ : integers K) i j).property

end Flow

theorem coeff_expPoly_comp {K : Type*} [Field K] [CharZero K] (x z : K) (h t : ℕ) :
    ((expPoly t x).comp (X + C z)).coeff h =
      x^h / h.factorial * ∑ j ∈ range (t-h), (x*z)^j / j.factorial := by
  simp only [expPoly, pref, Polynomial.sum_comp, finsetSum_coeff,
    ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul,
    coeff_X_add_C_pow]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    by_cases ht : h ≤ t
    · rw [show t+1-h = t-h+1 by omega, sum_range_succ, mul_add]
      congr 1
      rw [Nat.cast_choose K ht, mul_pow,
        show x^t = x^h * x^(t-h) by rw [← pow_add, Nat.add_sub_of_le ht]]
      have fact : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
      field_simp
    · rw [show t+1-h = t-h by omega, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        mul_zero, mul_zero, add_zero]

namespace PBridge

open PadicComplex
open NormedSpace (exp)

variable {p : ℕ} [hp : Fact p.Prime]

def Small (x : ℂ_[p]) : Prop :=
  ‖x‖ ≤ Real.exp (-1) * expRadius p

namespace Small
variable {x y : ℂ_[p]}

theorem of_bound (h : ‖x‖ ≤ ((p : ℝ)^4)⁻¹) : Small x := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have he : Real.exp 1 ≤ (p : ℝ)^3 := by
    calc Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      _ ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  rw [show (4 : ℕ) = 3+1 by rfl, pow_succ, mul_inv] at h
  rw [Small, Real.exp_neg]
  exact h.trans (mul_le_mul (inv_anti₀ (by positivity) he) (inv_p_le_expRadius p)
    (by positivity) (by positivity))

theorem lt (h : Small x) : ‖x‖ < expRadius p :=
  h.trans_lt (mul_lt_of_lt_one_left (expRadius_pos p)
    (Real.exp_lt_one_iff.mpr (by norm_num)))

theorem le_one (h : Small x) : ‖x‖ ≤ 1 := (h.lt.trans (expRadius_lt_one p)).le

theorem neg (h : Small x) : Small (-x) := (norm_neg _).trans_le h

theorem mul_right (h : Small x) (hy : ‖y‖ ≤ 1) : Small (x*y) :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans h)

theorem norm_exp_le (h : Small x) : ‖exp x‖ ≤ 1 := by
  rw [← sub_add_cancel (exp x) 1]
  refine (norm_add_le_max ..).trans (max_le ?_ (norm_one.le))
  exact (LogTheory.norm_exp_sub_one h.lt).trans_le h.le_one

theorem exp_add (hx : Small x) (hy : Small y) : exp (x+y) = exp x * exp y :=
  LogTheory.exp_add hx.lt hy.lt

theorem exp_nat_mul (h : Small x) (n : ℕ) : exp (n*x) = exp x ^ n :=
  LogTheory.exp_nat_mul h.lt n

theorem mul_exp_neg (h : Small x) : exp x * exp (-x) = 1 := by
  rw [← h.exp_add h.neg, add_neg_cancel, NormedSpace.exp_zero]

theorem exp_neg (h : Small x) : exp (-x) = (exp x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right h.mul_exp_neg).symm

theorem norm_exp_inv_le (h : Small x) : ‖(exp x)⁻¹‖ ≤ 1 := by
  rw [← h.exp_neg]; exact h.neg.norm_exp_le

theorem norm_coeff (h : Small x) (n : ℕ) :
    ‖x^n / n.factorial‖ ≤ Real.exp (-n) := by
  have hf : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr hf),
    ← mul_neg_one (n : ℝ), Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h n).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (LogTheory.le_norm_factorial p _ n))
    (by positivity)
  exact pow_le_pow_of_le_one (expRadius_pos _).le (expRadius_lt_one _).le (by omega)

theorem norm_error (h : Small x) (t : ℕ) :
    ‖exp x - ∑ n ∈ range t, x^n / n.factorial‖ ≤ Real.exp (-t) := by
  have hs := (hasSum_nat_add_iff' (f := fun n => x^n / n.factorial) t).mpr (hasSum_exp h.lt)
  refine LogTheory.norm_hasSum_le hs
    (by positivity) (fun n => (h.norm_coeff (n+t)).trans ?_)
  gcongr; omega

theorem norm_mul_error (h : Small x) (t : ℕ) :
    ‖1 - exp x * ∑ n ∈ range t, (-x)^n / n.factorial‖ ≤ Real.exp (-t) := by
  rw [← h.mul_exp_neg, ← mul_sub]
  exact (norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h.norm_exp_le).trans (h.neg.norm_error t))

end Small

def adjust (t : ℕ) (l z : ℂ_[p]) : (ℂ_[p])[X] :=
  C (exp (l*z)) * (expPoly t (-l)).comp (X + C z)

variable {l z : ℂ_[p]}

theorem adjust_coeff (hl : Small l) (hz : ‖z‖ ≤ 1) (t h : ℕ) :
    PCong t ((-l)^h / h.factorial) ((adjust t l z).coeff h) := by
  refine ⟨(hl.neg.norm_coeff h).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))), ?_⟩
  rw [adjust, coeff_C_mul, coeff_expPoly_comp, neg_mul, mul_left_comm,
    ← mul_one_sub]
  refine (norm_mul_le ..).trans ((mul_le_mul (hl.neg.norm_coeff h)
    ((hl.mul_right hz).norm_mul_error (t-h)) (norm_nonneg _) (by positivity)).trans ?_)
  rw [← Real.exp_add, ← neg_add, Real.exp_le_exp, neg_le_neg_iff]
  exact_mod_cast (show t ≤ h + (t-h) by omega)

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem adjust_jet (hl : Small l) (hz : ‖z‖ ≤ 1) (t : ℕ) :
    PCong.Mat t (F.step (-l)) (F.jet (adjust t l z)) := by
  rw [← F.jet_expPoly le_rfl]
  refine F.jet_pCong (fun i hi => ?_)
  rw [expPoly, coeff_pref _ hi]
  exact adjust_coeff hl hz t i

open Kernel

variable {n m : ℕ} {y y' : ℂ_[p]}

def point (p : ℕ) [Fact p.Prime] (a : Fin n) (j : Fin m) : ℂ_[p] :=
  coord a + (j.val : ℂ_[p])

theorem norm_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (a : Fin n) (j : Fin m) :
    ‖point p a j‖ ≤ 1 := by
  show point p a j ∈ integers _
  rw [point, coord, div_eq_mul_inv]
  exact add_mem (mul_mem (natCast_mem _ _) hn) (natCast_mem _ _)

theorem exp_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (a : Fin n) (j : Fin m) :
    exp (l * point p a j) = exp (l / n) ^ a.val * exp l ^ j.val := by
  have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
  rw [show l * point p a j = (l/n)*a.val + l*j.val by unfold point coord; ring,
    (ha.mul_right (natCast_mem (integers _) _)).exp_add
      (hl.mul_right (natCast_mem (integers _) _)),
    mul_comm (l/n), mul_comm l, ha.exp_nat_mul, hl.exp_nat_mul]

theorem split_term (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (hy : y = y' * exp (l / n)) (t : ℕ) (Q : (ℂ_[p])[X]) (i k j : Fin m) (a : Fin n) :
    term 1 (expPoly t (-l) * Q) y' i k a j =
      adjust t l (point p a j) * term (exp l) Q y i k a j := by
  have hwt : weight y' a =
      exp (l * point p a j) * (weight y a * (exp l)⁻¹ ^ j.val) := by
    have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
    rw [weight, weight, exp_point hn hl, hy, mul_inv, mul_pow]
    have cancel {x : ℂ_[p]} (hx : Small x) (b : ℕ) : exp x ^ b * (exp x)⁻¹ ^ b = 1 := by
      rw [← mul_pow, ← hx.exp_neg, hx.mul_exp_neg, one_pow]
    conv_lhs => rw [← mul_one (y'⁻¹ ^ a.val), ← cancel ha a.val]
    conv_lhs => rw [← mul_one (_ / _), ← cancel hl j.val]
    ring
  have hz : shift a + (j.val : (ℂ_[p])[X]) = X + C (point p a j) := by
    rw [point, map_add, map_natCast, shift, add_assoc]
  rw [term_poly_mul, hz, adjust, term, term, layer, layer, hwt, inv_one, one_pow, map_one,
    one_mul, map_mul, map_mul]
  simp only [mul_comp, C_comp]
  ring

theorem split_block (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l) (d t : ℕ)
    {T : ℕ} {u : Fin T → ℂ_[p]} (hu : ∀ i, ‖u i‖ ≤ 1)
    (hy : y = y' * exp (l / n)) (hr : y ^ n = exp l) (i k : Fin m) :
    let Q := param (scale n m T (Fintype.card Z) d) u
    PCong.Mat t
      (F.step (-l) * block F n (exp l) Q y i k)
      (block F n 1 (expPoly t (-l) * Q) y' i k) := by
  dsimp only
  simp only [block, Finset.mul_sum]
  refine PCong.Mat.sum fun a _ => PCong.Mat.sum fun j _ => ?_
  rw [split_term hn hl hy, map_mul]
  refine (adjust_jet F hl (norm_point hn a j) t).mul (PCong.Mat.refl fun z z' => ?_)
  have hs : ∀ i, u i ∈ integers _ := hu
  exact term_mem F of_pow_mem_integers hs (.of_mem hl.norm_exp_inv_le) hr i k j a z z'

end PBridge

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Moves
section

/-!
# The arithmetic moves on a torus

This file defines the mobile world used in the proof of the torus specification.
One kernel per coordinate; the joint register threads through their blocks by
matrix multiplication. The Betti frames are translations, as are the moves
(before taking formal linear combinations). We prove the Galois remarking
and the p-adic bridge to the split world.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Matrix Kernel

section Products

variable {I R S : Type} [Fintype I]

/-- Ordered product, for slot coordinates. -/
def run [Monoid R] (x : I → R) : R :=
  (Finset.univ.toList.map x).prod

theorem run_rel [Monoid R] [Monoid S] (r : R → S → Prop)
    (hr : r 1 1) (hm : ∀ a b c d, r a c → r b d → r (a*b) (c*d))
    {x : I → R} {y : I → S} (h : ∀ i, r (x i) (y i)) :
    r (run x) (run y) := by
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simpa
  | cons i _ ih => simpa using hm _ _ _ _ (h i) ih

theorem run_property [Monoid R] (r : R → Prop)
    (hr : r 1) (hm : ∀ a b, r a → r b → r (a*b)) {x : I → R} (h : ∀ i, r (x i)) :
    r (run x) :=
  run_rel (y := x) (fun a _ => r a) hr (fun a b _ _ => hm a b) h

theorem run_eq_prod [CommMonoid R] (x : I → R) : run x = ∏ i, x i := by
  exact Finset.prod_map_toList _ x

theorem commute_run [Monoid R] {a : R} {x : I → R} (h : ∀ i, Commute a (x i)) :
    Commute a (run x) :=
  run_property _ (Commute.one_right _) (fun _ _ => Commute.mul_right) h

theorem run_mul [Monoid R] {x y : I → R} (h : ∀ i j, Commute (x i) (y j)) :
    run (fun i => x i * y i) = run x * run y := by
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simp
  | cons i l ih =>
    have hc : Commute (y i) (l.map x).prod := by
      apply Commute.list_prod_right
      intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      exact (h j i).symm
    simp only [List.map_cons, List.prod_cons, ih, mul_assoc]
    rw [hc.left_comm]

theorem run_smul [CommSemiring R] [Semiring S] [Algebra R S] (x : I → R) (y : I → S) :
    run (fun i => x i • y i) = (∏ i, x i) • run y := by
  rw [← run_eq_prod]
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simp
  | cons => simp only [List.map_cons, List.prod_cons, *, smul_mul_smul_comm]

end Products

/-! ### Slot threading -/

section Blocks

variable {I J Z R : Type}

/-- Matrix as an array of blocks. -/
abbrev Blocks (J Z R : Type) := J → J → Matrix Z Z R
abbrev Big (J Z R : Type) := Matrix (J × Z) (J × Z) R

def flat (A : Blocks J Z R) : Big J Z R :=
  .of fun i j => A i.1 j.1 i.2 j.2

def part (A : Big J Z R) (i j : J) : Matrix Z Z R :=
  .of fun x y => A (i,x) (j,y)

@[simp] theorem part_flat (A : Blocks J Z R) (i j : J) :
    part (flat A) i j = A i j := rfl

theorem part_ext {A B : Big J Z R} (h : ∀ i j, part A i j = part B i j) : A = B :=
  Matrix.ext fun i j => congrArg (fun M => M i.2 j.2) (h i.1 j.1)

open scoped Kronecker

variable [Semiring R]

theorem part_mul [Fintype J] [Fintype Z] (A B : Big J Z R) (i j : J) :
    part (A * B) i j = ∑ k, part A i k * part B k j := by
  ext
  simp [part, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem part_kronecker_one [DecidableEq J] (M : Matrix Z Z R) (i j : J) :
    part ((1 : Matrix J J R) ⊗ₖ M) i j = if i = j then M else 0 := by
  by_cases h : i = j <;> ext <;> simp [part, h]

theorem part_kron_mul [DecidableEq J] [Fintype J] [Fintype Z]
    (M : Matrix Z Z R) (A : Big J Z R) (i j : J) :
    part (((1 : Matrix J J R) ⊗ₖ M) * A) i j = M * part A i j := by
  simp [part_mul, part_kronecker_one, ite_mul]

theorem part_mul_kron [DecidableEq J] [Fintype J] [Fintype Z]
    (M : Matrix Z Z R) (A : Big J Z R) (i j : J) :
    part (A * ((1 : Matrix J J R) ⊗ₖ M)) i j = part A i j * M := by
  simp [part_mul, part_kronecker_one, mul_ite]

variable [Fintype Z] [DecidableEq Z] [Fintype I]

/-- Thread the register through a block matrix at each coordinate. -/
def thread (x : I → Blocks J Z R) : Big (I → J) Z R :=
  flat fun j k => run fun i => x i (j i) (k i)

theorem part_thread (x : I → Blocks J Z R) (j k : I → J) :
    part (thread x) j k = run fun i => x i (j i) (k i) := rfl

theorem map_thread {S : Type} [Semiring S] (f : R →+* S)
    {x : I → Blocks J Z R} {y : I → Blocks J Z S}
    (h : ∀ i j k, (x i j k).map f = y i j k) :
    (thread x).map f = thread y := by
  refine part_ext fun j k => ?_
  change (part (thread x) j k).map f = _
  rw [part_thread, part_thread]
  apply run_rel (fun (a : Matrix Z Z R) b => a.map f = b)
  · simp
  · rintro a b _ _ rfl rfl
    exact Matrix.map_mul
  · exact fun i => h i _ _

end Blocks

variable {K : IntermediateField ℚ ℂ} {I B : Type} [Fintype B] [DecidableEq B]
  {n m : ℕ}

/-! ### Register translations -/

section

variable (A : AffRep I B) (c : Config) {R S : Type} [CommRing R] [CommRing S]

def shiftReg (x : I → R) : Matrix (Joint B c) (Joint B c) R :=
  registerMat c (A.mat 1 x)

theorem reg_zero : shiftReg A c (0 : I → R) = 1 := by
  simp [shiftReg, registerMat]

theorem reg_add (x y : I → R) :
    shiftReg A c (x+y) = shiftReg A c x * shiftReg A c y := by
  unfold shiftReg registerMat
  rw [← PolyAction.affMat_mul_linear, fromBlocks_multiply, A.mul_mat]
  simp

theorem map_reg (f : R →+* S) (x : I → R) :
    (shiftReg A c x).map f = shiftReg A c (f ∘ x) := by
  unfold shiftReg registerMat
  rw [PolyAction.map_affMat_linear, fromBlocks_map, A.map_mat]
  simp [Function.comp_def]

theorem reg_commute (x y : I → R) : Commute (shiftReg A c x) (shiftReg A c y) := by
  unfold Commute SemiconjBy
  rw [← reg_add, ← reg_add, add_comm]

variable [DecidableEq I]

def flow (i : I) : Flow (Joint B c) where
  step x := shiftReg A c (Pi.single i x)
  step_zero := by simp [reg_zero]
  step_add x y := by rw [Pi.single_add, reg_add]
  map_step f x := by
    rw [map_reg]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]

theorem run_step [Fintype I] (x : I → R) :
    (run fun i => (flow A c i).step (x i)) = shiftReg A c x := by
  suffices ∀ l : List I,
      (l.map fun i => (flow A c i).step (x i)).prod =
      shiftReg A c ((l.map fun i => Pi.single i (x i)).sum) by
    rw [run, this, Finset.sum_map_toList, Finset.univ_sum_single]
  intro l
  induction l with
  | nil => simp [reg_zero]
  | cons _ _ ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, reg_add]
    rfl

end

/-! ### Crossing data -/

section

/-- Use a vector (of logarithms or remarking shifts) at base, zero at probe. -/
def vertex {R : Type} [Zero R] (x : I → R) (v : Bool) : I → R :=
  if v then 0 else x

/-- Difference along the move out of `v`. -/
def edge {R : Type} [Neg R] (x : I → R) (v : Bool) : I → R :=
  if v then x else -x

theorem edge_sub {R : Type} [AddGroup R] (x : I → R) (v : Bool) :
    edge x v = vertex x (!v) - vertex x v := by
  cases v <;> simp [vertex, edge]

variable (L : LogData K I)

def alpha (v : Bool) (i : I) : qbar := if v then L.alpha i else (L.alpha i)⁻¹

def beta (n : ℕ) (v : Bool) (i : I) : qbar := if v then L.root n i else (L.root n i)⁻¹

def twist (v : Bool) (i : I) (j k : ZMod n) : qbar :=
  beta L n v i * tateChar n (j-k)

theorem ref_alpha (v : Bool) (i : I) :
    refHom (alpha L v i) = Complex.exp (edge L.ell v i) := by
  cases v <;> simp [alpha, edge, Complex.exp_neg, refHom]

theorem ref_beta (n : ℕ) (v : Bool) (i : I) :
    refHom (beta L n v i) = Complex.exp (edge L.ell v i / n) := by
  cases v <;> simp [beta, edge, LogData.coe_root, neg_div, Complex.exp_neg, refHom]

theorem twist_pow [NeZero n] (v : Bool) (i : I) (j k : ZMod n) :
    twist L v i j k ^ n = alpha L v i := by
  rw [twist, mul_pow, tateChar_pow, mul_one]
  cases v <;> simp [alpha, beta]

theorem gal_alpha (σ : GK K) (v : Bool) (i : I) :
    (σ : GQ) (alpha L v i) = alpha L v i := by
  cases v <;> simp [alpha]

theorem gal_beta (σ : GK K) (n : ℕ) (v : Bool) (i : I) :
    (σ : GQ) (beta L n v i) =
      beta L n v i * tateChar n (edge (L.kum n σ) v i) := by
  cases v <;> simp [beta, LogData.gal_root, edge, mul_comm, AddChar.map_neg_eq_inv]

@[simp] theorem zero_alpha (K : IntermediateField ℚ ℂ) (v : Bool) (i : I) :
    alpha (LogData.zero K I) v i = 1 := by simp [alpha]

@[simp] theorem zero_beta (K : IntermediateField ℚ ℂ) (n : ℕ) (v : Bool) (i : I) :
    beta (LogData.zero K I) n v i = 1 := by simp [beta]

end

/-! ### World -/

abbrev Slot (n m : ℕ) := ZMod n × Fin m
abbrev Pos (I : Type) (n m : ℕ) := I → Slot n m

def mark (j : Pos I n m) : I → ZMod n := fun i => (j i).1

/-- Tunables of the torus simulation. `d` will clear denominators of α⁻¹. -/
structure Model (A : AffRep I B) (L : LogData K I) (c : Config) (m : ℕ) where
  t : ℕ
  d : ℕ
  H : ℝ

variable {A : AffRep I B} {L : LogData K I} {c : Config}

namespace Model

variable (M : Model A L c m) {R : Type} [Field R] [CharZero R]

def factor : ℕ := scale c.n m M.t (Fintype.card (Joint B c)) M.d

theorem factor_pos [NeZero c.n] (hd : 0 < M.d) : 0 < M.factor :=
  scale_pos (NeZero.pos _) hd ..

abbrev Param := Bool × B × I × Fin M.t

def Q (u : M.Param → R) (v : Bool) (a : B) (i : I) : Polynomial R :=
  param M.factor fun j => u (v, a, i, j)

theorem exists_Q (hf : 0 < M.factor) (P : Bool → B → I → Polynomial R)
    (h : ∀ v a i, (P v a i).natDegree < M.t) :
    ∃ u, ∀ v a i, M.Q u v a i = P v a i := by
  choose p hp using fun v a i => exists_param hf (h v a i)
  exact ⟨fun (v,a,i,j) => p v a i j, hp⟩

variable [DecidableEq I]

def oneMove (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B) (i : I) :
    Blocks (Slot c.n m) (Joint B c) R := fun j k =>
  block (flow A c i) c.n (σ (alpha L v i)) (M.Q u v a i)
    (σ (twist L v i j.1 k.1)) j.2 k.2

theorem oneMove_commute (x : I → R) (σ : qbar →+* R) (u : M.Param → R)
    (v : Bool) (a : B) (i : I) (j k : Slot c.n m) :
    Commute (shiftReg A c x) (M.oneMove σ u v a i j k) :=
  Kernel.block_commute _ (fun _ => reg_commute ..) ..

variable [Fintype I]

def world : World B c (Pos I c.n m) where
  P v := A.gl tatePeriodUnit (vertex L.ell v)
  r := A.reader
  handle _ j := A.gl 1 (mark j)
  Param := M.Param
  move v a := thread fun i j k =>
    symbolic (flow A c i) c.n M.factor (alpha L v i) (fun l => (v,a,i,l))
      (twist L v i j.1 k.1) j.2 k.2
  H := M.H

theorem atPlace (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B) :
    M.world.atPlace σ u v a = thread (M.oneMove σ u v a) := by
  simp only [World.atPlace, world]
  apply map_thread
  exact fun i j k => eval_symbolic ..

theorem reg_commute_part (x : I → R) (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B)
    (j k : Pos I c.n m) :
    Commute (shiftReg A c x) (part (M.world.atPlace σ u v a) j k) := by
  rw [M.atPlace, part_thread]
  exact commute_run (fun i => M.oneMove_commute ..)

end Model

/-! ### Reindexing -/

section

variable (d : (ZMod n)ˣ)

def rot (b : ZMod n) : Equiv.Perm (Slot n m) where
  toFun j := (b + d * j.1, j.2)
  invFun j := ((d⁻¹).val * (j.1 - b), j.2)
  left_inv _ := by simp
  right_inv _ := by simp

def rotate (b : I → ZMod n) : Equiv.Perm (Pos I n m) :=
  Equiv.piCongrRight fun i => rot d (b i)

theorem mark_rotate (b : I → ZMod n) (j : Pos I n m) :
    mark (rotate d b j) = b + d.val • mark j := rfl

theorem rotate_symm (b : I → ZMod n) :
    (rotate 1 b : Equiv.Perm (Pos I n m)).symm = rotate 1 (-b) := by
  refine Equiv.ext fun j => funext fun i => Prod.ext ?_ rfl
  change (1⁻¹ : (ZMod n)ˣ).val * ((j i).1 - b i) = -b i + 1 * (j i).1
  simp [sub_eq_add_neg, add_comm]

/-- Affine reindexing in crossing data, vector shift only at base. -/
def relabel (b : I → ZMod n) (v : Bool) := rotate (m := m) d (vertex b v)

def newSlot (b : I → ZMod n) (v : Bool) (i : I) := rot (m := m) d (vertex b v i)

theorem twist_new (L : LogData K I) (b : I → ZMod n) (v : Bool) (i : I) (j k : Slot n m) :
    twist L v i (newSlot d b (!v) i j).1 (newSlot d b v i k).1 =
    beta L n v i * tateChar n (edge b v i) * tateChar n (d * (j.1 - k.1)) := by
  rw [twist, mul_assoc, ← AddChar.map_add_eq_mul, edge_sub]
  congr 2
  change vertex b (!v) i + d * j.1 - (vertex b v i + d * k.1) = _
  rw [Pi.sub_apply]; ring

theorem twist_gal (L : LogData K I) (σ : GK K) (v : Bool) (i : I) (j k : ZMod n) :
    (σ : GQ) (twist L v i j k) =
    beta L n v i * tateChar n (edge (L.kum n σ) v i) * tateChar n (modCyc n σ * (j - k)) := by
  rw [twist, map_mul, gal_beta, gal_tateChar]

omit [DecidableEq B] in
theorem part_reindexed {J R : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (M : Big J (Joint B c) R) (i j : J) :
    part (reindexed p v M) i j = part M (p (!v) i) (p v j) := rfl

end

namespace Model

variable [DecidableEq I] (M : Model A L c m)

theorem handleMatch [Fintype I] {L' : LogData K I} (M' : Model A L' c m)
    (d : (ZMod c.n)ˣ) (b : I → ZMod c.n) :
    HandleMatch M.world M'.world (A.gl d b) (relabel d b) := by
  refine ⟨A.gl d 0, A.gl d 0, ?_, ?_, A.read_mat _⟩
  all_goals simp [world, AffRep.mul_gl, relabel, mark_rotate, vertex]

theorem remarks_one (σ : GK K) (u : M.Param → ℂ) (v : Bool) (a : B) (i : I)
    (j k : Slot c.n m) :
    let p := newSlot (m := m) (modCyc c.n σ) (L.kum c.n σ)
    M.oneMove (conjHom σ) u v a i j k = M.oneMove refHom u v a i (p (!v) i j) (p v i k) := by
  simp only [oneMove, conjHom, RingHom.comp_apply, twist_new]
  rw [show ⇑((σ : GQ).toRingEquiv.toRingHom) = ⇑(σ : GQ) from rfl, twist_gal, gal_alpha]
  rfl

lemma relabel_apply (d : (ZMod c.n)ˣ) (b : I → ZMod c.n) (v : Bool) (j : Pos I c.n m) (i : I) :
    relabel d b v j i = newSlot d b v i (j i) := rfl

set_option maxHeartbeats 800000 in
theorem remarks [Fintype I] (σ : GK K) :
    M.world.Remarks σ (A.gal L c.n σ) := by
  rw [AffRep.gal_apply]
  refine ⟨_, M.handleMatch M _ _, fun u hu => ⟨u, hu, fun v a => ?_⟩⟩
  refine (M.atPlace (conjHom σ) u v a).trans ?_
  refine Eq.trans ?_ (congrArg (reindexed (relabel (modCyc c.n σ) (L.kum c.n σ)) v)
    (M.atPlace refHom u v a).symm)
  apply part_ext
  intro j k
  rw [part_reindexed, part_thread, part_thread]
  apply congrArg run
  funext i
  rw [relabel_apply, relabel_apply]
  exact M.remarks_one σ u v a i (j i) (k i)

end Model

/-! ### Nonarchimedean integrality -/

section

variable {R Z : Type} [Fintype Z] [DecidableEq Z] [NormedField R] [IsUltrametricDist R]

theorem run_pCong [Fintype I] {x y : I → Matrix Z Z R} {t : ℕ}
    (h : ∀ i, PCong.Mat t (x i) (y i)) : PCong.Mat t (run x) (run y) :=
  run_rel _ (PCong.Mat.refl (by simp [Matrix.one_apply]; intros; split <;> simp))
    (fun _ _ _ _ => PCong.Mat.mul) h

theorem integral_reg (A : AffRep I B) (c : Config) {x : I → R} (hx : UnitBound x)
    (i j : Joint B c) :
    ‖shiftReg A c x i j‖ ≤ 1 := by
  let y : I → integers R := fun k => ⟨x k, hx k⟩
  change shiftReg A c ((integers R).subtype ∘ y) i j ∈ integers R
  rw [← map_reg]
  exact (shiftReg A c y i j).property

theorem integral_mat (A : AffRep I B) {x : I → R} (hx : UnitBound x) (i j : B) :
    ‖A.mat 1 x i j‖ ≤ 1 := by
  let y : I → integers R := fun k => ⟨x k, hx k⟩
  have h := A.map_mat_apply (integers R).subtype 1 y i j
  rw [map_one] at h
  change _ = A.mat 1 x i j at h
  rw [← h]
  exact (A.mat 1 y i j).property

theorem integral_gl (A : AffRep I B) {x : I → R} (hx : UnitBound x)
    {h : ℝ} (hh : 0 ≤ h) : GLBound h (A.gl 1 x) := by
  have h' := Real.one_le_exp hh
  constructor
  · exact fun _ _ => (integral_mat _ hx ..).trans h'
  · rw [A.inv_gl, inv_one, Units.val_one, one_smul]
    have hx' : UnitBound (-x) := fun i => (norm_neg _).trans_le (hx i)
    exact fun _ _ => (integral_mat _ hx' ..).trans h'

theorem Model.integral [DecidableEq I] [Fintype I] [CharZero R] [NeZero c.n]
    (M : Model A L c m) (σ : qbar →+* R) {u : M.Param → R} (hu : UnitBound u)
    (v : Bool) (a : B)
    (h : ∀ i, Cleared (integers R) M.d (σ (alpha L v i))⁻¹) :
    MatrixApprox.MatSmall 0 (M.world.atPlace σ u v a) := by
  rintro ⟨j,j'⟩ ⟨k,k'⟩
  change ‖part (M.world.atPlace σ u v a) j k j' k'‖ ≤ _
  rw [Real.exp_zero, M.atPlace, part_thread]
  let x (i : I) := M.oneMove σ u v a i (j i) (k i)
  have hx (i : I) : PCong.Mat 0 (x i) (x i) := by
    refine PCong.Mat.refl ?_
    exact Kernel.block_mem _ of_pow_mem_integers (fun _ => hu _) (h i)
      (by rw [← map_pow, twist_pow]) _ _
  exact (run_pCong hx j' k').1

end

/-! ### Splitting at a prime -/

namespace Split

open PBridge
open NormedSpace (exp)

variable {p : ℕ} [Fact p.Prime]

section
variable (s : L.Split p n) (σ : GK K)

def inc : qbar →+* ℂ_[p] := s.tau.comp (σ : GQ).toRingEquiv.toRingHom

def delta : I → ZMod n := s.shift + L.kum n σ

theorem ell_small (i : I) : Small (s.ell i) := Small.of_bound (s.small i).le

theorem edge_small (v : Bool) (i : I) : Small (edge s.ell v i) := by
  cases v
  · exact (ell_small ..).neg
  · exact ell_small ..

include s in
theorem n_unit : ‖(n : ℂ_[p])⁻¹‖ ≤ 1 := by
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff.mpr s.coprime.symm, inv_one]

theorem inc_alpha (v : Bool) (i : I) :
    inc s σ (alpha L v i) = exp (edge s.ell v i) := by
  change s.tau ((σ : GQ) _) = _
  rw [gal_alpha]
  cases v <;> simp [alpha, edge, (ell_small s i).exp_neg, s.exp_ell]

theorem beta_eq (v : Bool) (i : I) :
    s.tau (beta L n v i) =
      exp (edge s.ell v i / n) * s.tau (tateChar n (edge s.shift v i)) := by
  have h : PBridge.Small (s.ell i / (n : ℂ_[p])) := by
    rw [div_eq_mul_inv]
    exact (ell_small s i).mul_right (n_unit s)
  cases v <;> simp [edge, beta, s.root, neg_div, h.exp_neg, AddChar.map_neg_eq_inv, mul_comm]

def new := newSlot (m := m) (modCyc n σ) (delta s σ)

def relab := relabel (m := m) (modCyc n σ) (delta s σ)

theorem inc_twist (v : Bool) (i : I) (j k : Slot n m) :
    inc s σ (twist L v i j.1 k.1) =
      s.tau (twist (LogData.zero K I) v i (new s σ (!v) i j).1 (new s σ v i k).1)
      * exp (edge s.ell v i / n) := by
  have he : edge (delta s σ) v i = edge s.shift v i + edge (L.kum n σ) v i := by
    cases v <;> simp [edge, delta, add_comm]
  change s.tau ((σ : GQ) _) = _
  unfold new
  rw [twist_gal, twist_new, zero_beta, one_mul, he, AddChar.map_add_eq_mul]
  simp only [map_mul, beta_eq]
  ac_rfl

def splitGauge (v : Bool) : I → ℂ_[p] := -(vertex s.ell v)

theorem splitGauge_bound (v : Bool) : UnitBound (splitGauge s v) := by
  intro i
  cases v
  · exact (ell_small s i).neg.le_one
  · simp [splitGauge, vertex]

theorem splitGauge_step (v : Bool) :
    splitGauge s (!v) = splitGauge s v + -edge s.ell v := by
  rw [edge_sub, splitGauge, splitGauge]
  abel

end

variable (s : L.Split p c.n) (σ : GK K)

def Target (M : Model A L c m) (N : Model A (LogData.zero K I) c m)
    (t : ℕ) (u : M.Param → ℂ_[p]) (u' : N.Param → ℂ_[p]) : Prop :=
  ∀ v a i, N.Q u' v a i = expPoly t (-edge s.ell v i) * M.Q u v a i

variable {M : Model A L c m} {N : Model A (LogData.zero K I) c m}
  {t : ℕ} [NeZero c.n]

theorem exists_target (ht : 0 < t) (hM : 0 < M.t) (hd : 0 < N.d) (h : t + M.t ≤ N.t)
    (u : M.Param → ℂ_[p]) :
    ∃ u', Target s M N t u u' := by
  apply N.exists_Q (N.factor_pos hd)
  intro v a i
  refine (Polynomial.natDegree_mul_le.trans_lt ?_).trans_le h
  exact Nat.add_lt_add (natDegree_pref _ ht) (natDegree_param _ hM _)

variable [DecidableEq I] {s : L.Split p c.n} {u : M.Param → ℂ_[p]} {u' : N.Param → ℂ_[p]}

theorem split_one (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (i : I) (j k : Slot c.n m) :
    PCong.Mat t
      ((flow A c i).step (-edge s.ell v i) * M.oneMove (inc s σ) u v a i j k)
      (N.oneMove s.tau u' v a i (new s σ (!v) i j) (new s σ v i k)) := by
  rw [Model.oneMove, Model.oneMove, inc_alpha, zero_alpha, map_one, h]
  exact split_block (T := M.t) _ (n_unit s) (edge_small s v i) M.d t
    (fun _ => hu _) (inc_twist s σ v i j k)
    (by rw [← map_pow, twist_pow, inc_alpha]) j.2 k.2

variable [Fintype I]

theorem split_run (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (j k : Pos I c.n m) :
    PCong.Mat t
      (shiftReg A c (-edge s.ell v) * part (M.world.atPlace (inc s σ) u v a) j k)
      (part (N.world.atPlace s.tau u' v a) (relab s σ (!v) j) (relab s σ v k)) := by
  rw [M.atPlace, N.atPlace, part_thread, part_thread, ← run_step, ← run_mul]
  · exact run_pCong fun i => split_one σ hu h v a i (j i) (k i)
  · exact fun _ _ => M.oneMove_commute ..

theorem split_with_gauge (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (j k : Pos I c.n m) :
    PCong.Mat t
      (shiftReg A c (splitGauge s (!v)) * part (M.world.atPlace (inc s σ) u v a) j k)
      (part (reindexed (relab s σ) v (N.world.atPlace s.tau u' v a)) j k *
        shiftReg A c (splitGauge s v)) := by
  rw [splitGauge_step, reg_add, mul_assoc, part_reindexed, ← (N.reg_commute_part ..).eq]
  exact PCong.Mat.mul (PCong.Mat.refl (integral_reg A c (splitGauge_bound s v)))
    (split_run σ hu h v a j k)

end Split

open Split MatrixApprox

theorem small_parts {R J Z : Type} [Norm R] {t : ℝ} {M : Big J Z R}
    (h : ∀ j k, MatSmall t (part M j k)) : MatSmall t M := fun _ _ => h ..

theorem part_sub {R J Z : Type} [Sub R] (M N : Big J Z R) (j k : J) :
    part (M - N) j k = part M j k - part N j k := rfl

theorem Model.splits [NeZero c.n] [Fintype I] [DecidableEq I]
    (M : Model A L c m) (N : Model A (LogData.zero K I) c m)
    {t : ℕ} (ht : 0 < t) (hM : 0 < M.t) (hd : 0 < N.d) (h : t + M.t ≤ N.t)
    (hℓ : 0 ≤ c.ℓ) (hp : c.stepPrec M.H ≤ t) :
    Splits A L M.world N.world := by
  intro p _ s σ
  have he : (fun v : Bool => if v then 1 else A.gl 1 (-s.ell)) =
      fun v => A.gl 1 (splitGauge s v) := by
    funext v
    cases v <;> simp [splitGauge, vertex]
  rw [he, AffRep.gal_apply, A.mul_gl, one_mul, Units.val_one, one_smul]
  refine ⟨fun v => integral_gl A (splitGauge_bound s v) hℓ, ?_, relab s σ,
    M.handleMatch N _ (delta s σ), fun u hu => ?_⟩
  · simp [splitGauge, vertex, world]
  obtain ⟨u',hu'⟩ := exists_target s ht hM hd h u
  refine ⟨u', fun v a => small_parts fun j k => ?_⟩
  rw [part_sub, part_kron_mul, part_mul_kron]
  intro z z'
  rw [Matrix.sub_apply]
  exact (split_with_gauge σ hu hu' v a j k z z').2.trans (Real.exp_le_exp.mpr (neg_le_neg hp))

/-! ### Betti paths and ideal action -/

def periodShift (l : ℂ) (b : ℤ) : ℂ := l + tatePeriod * b

theorem exp_periodShift (l : ℂ) (b : ℤ) :
    Complex.exp (periodShift l b) = Complex.exp l := by
  rw [periodShift, Complex.exp_add, mul_comm tatePeriod, Complex.exp_int_mul, exp_tatePeriod]
  simp

def path (A : AffRep I B) (b : I → ℤ) : GL B ℤ := A.gl 1 b

theorem path_inv (A : AffRep I B) (b : I → ℤ) :
    (path A b)⁻¹ = path A (-b) := by simp [path, A.inv_gl]

theorem cast_path (A : AffRep I B) (b : I → ℤ) (R : Type) [CommRing R] :
    glCast R (path A b) = A.gl 1 (fun i => (b i : R)) := by
  rw [glCast, path, A.map_gl, map_one]
  rfl

def jump (m n : ℕ) (b : I → ℤ) : Equiv.Perm (Pos I n m) :=
  rotate 1 (fun i => b i)

theorem jump_symm (b : I → ℤ) : (jump m n b).symm = jump m n (-b) := by
  simp [jump, rotate_symm]
  rfl

variable {Z : Type} [Fintype Z] [DecidableEq Z]

def pureSlot (F : Flow Z) (l : ℂ) (b : ℤ) : Blocks (Slot n m) Z ℂ := fun j k =>
  (if j = rot 1 b k then (1:ℂ) else 0) • F.step (periodShift l b)

def localSlot (F : Flow Z) (l : ℂ) (r : ZMod n → ℤ) (U : Matrix (Slot n m) (Slot n m) ℂ) :
    Blocks (Slot n m) Z ℂ := fun j k =>
  U j k • F.step (periodShift l (r j.1 - r k.1))

def coherent (r : ZMod n → ℤ) (U : Matrix (Slot n m) (Slot n m) ℂ) : Prop :=
  ∀ j k, U j k ≠ 0 → (r j.1 : ZMod n) - r k.1 = j.1 - k.1

def frame (A : AffRep I B) (r : ZMod n → ℤ) (_ : Bool) (j : Pos I n m) : GL B ℤ :=
  path A (r ∘ mark j)

theorem frame_diff (A : AffRep I B) (r : ZMod n → ℤ) (v : Bool) (j k : Pos I n m) :
    frame A r (!v) j * (frame A r v k)⁻¹ = path A (r ∘ mark j - r ∘ mark k) := by
  rw [frame, frame, path_inv]
  simp [path, AffRep.mul_gl, sub_eq_add_neg]

namespace Model

variable [Fintype I] [DecidableEq I] (M : Model A L c m)

theorem path_handle (b : I → ℤ) (j : Pos I c.n m) :
    M.world.handle true (jump m c.n b j) =
      glCast _ (path A b) * M.world.handle false j := by
  rw [cast_path]
  simp [world, jump, mark_rotate, AffRep.mul_gl]

theorem action (v : Bool) (b : I → ℤ) :
    M.world.action v (path A b) =
      A.gl 1 (fun i => periodShift (edge L.ell v i) (b i)) := by
  rw [World.action, cast_path, mul_inv_eq_iff_eq_mul]
  simp only [world, A.mul_gl, mul_one, one_mul, Units.val_one, one_smul,
    val_tatePeriodUnit, edge_sub]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodShift, Pi.sub_apply]
  abel

theorem path_reg (v : Bool) (b : I → ℤ) :
    registerMat c (M.world.action v (path A b)).val =
      run (fun i => (flow A c i).step (periodShift (edge L.ell v i) (b i))) := by
  rw [M.action, run_step]
  rfl

theorem ideal (v : Bool) (b : I → ℤ) :
    M.world.ideal v (path A b) (jump m c.n b) =
      thread (fun i => pureSlot (flow A c i) (edge L.ell v i) (b i)) := by
  refine part_ext fun j k => ?_
  rw [part_thread]
  unfold pureSlot
  rw [run_smul, ← M.path_reg]
  change _ = (∏ i, if j i = jump m c.n b k i then (1:ℂ) else 0) • _
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_true_left, Finset.prod_const_one]
  simp only [← funext_iff]
  ext
  by_cases h : j = jump m c.n b k <;> simp [part, World.ideal, h]

theorem frames (v : Bool) (r : ZMod c.n → ℤ)
    (U : I → Matrix (Slot c.n m) (Slot c.n m) ℂ) (hU : ∀ i, coherent r (U i)) :
    ∃ V : Matrix (Pos I c.n m) (Pos I c.n m) ℂ,
    (∀ j k, V j k ≠ 0 →
      glCast _ (frame A r (!v) j * (frame A r v k)⁻¹) =
        M.world.handle (!v) j * (M.world.handle v k)⁻¹) ∧
    M.world.fromFrames v (frame A r) V =
      thread (fun i => localSlot (flow A c i) (edge L.ell v i) r (U i)) := by
  refine ⟨.of fun j k => ∏ i, U i (j i) (k i), ?_, ?_⟩
  · intro j k h
    rw [Matrix.of_apply, Finset.prod_ne_zero_iff] at h
    rw [frame_diff, cast_path]
    simp only [world, AffRep.inv_gl, AffRep.mul_gl, inv_one, mul_one, Units.val_one, one_smul]
    congr 1
    funext i
    rw [Pi.sub_apply, Int.cast_sub, ← sub_eq_add_neg, Pi.sub_apply]
    exact hU i _ _ (h i (Finset.mem_univ _))
  · refine part_ext fun j k => ?_
    rw [part_thread]
    unfold localSlot
    rw [run_smul]
    ext
    simp only [part, World.fromFrames, Matrix.of_apply, frame_diff, M.path_reg]
    rfl

end Model
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

end
end
end
