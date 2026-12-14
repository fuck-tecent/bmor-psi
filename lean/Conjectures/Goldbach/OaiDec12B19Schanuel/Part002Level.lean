import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Order.Filter.Curry

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.SL
section

/-!
# Lifting determinant-one matrices

Lift first after column operations making the (0,1) entry zero via Euclidean
algorithm; from there the diagonal entries are units and another operation
makes (0,1) equal to 1, so (1,0) can be recovered from determinant.
-/

open Matrix SpecialLinearGroup MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (hs : Function.Surjective φ)

-- It suffices to lift after acting on the right by the image of some element.
private theorem lift_mul {A : SL(2, S)} (B : SL(2, R))
    (h : ∃ C, SpecialLinearGroup.map φ C = A * SpecialLinearGroup.map φ B) :
    ∃ C, SpecialLinearGroup.map φ C = A := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C * B⁻¹, by rw [map_mul, map_inv, hC, mul_inv_cancel_right]⟩

-- Lifting is easy when a fixed entry equals 1.
include hs in
private theorem lift_one (A : SL(2, S)) (hA : A 0 1 = 1) :
    ∃ C, SpecialLinearGroup.map φ C = A := by
  obtain ⟨x, hx⟩ := hs (A 0 0)
  obtain ⟨y, hy⟩ := hs (A 1 1)
  have hdet := A.2
  rw [Matrix.det_fin_two, hA, one_mul] at hdet
  refine ⟨⟨!![x, 1; x * y - 1, y], by simp⟩, ?_⟩
  ext i j
  change φ (!![x, 1; x * y - 1, y] i j) = _
  fin_cases i <;> fin_cases j <;> simp [hx, hy, hA, sub_eq_iff_eq_add.mpr
    (sub_eq_iff_eq_add'.mp hdet)]

include hs in
private theorem lift_zero (A : SL(2, S)) (hA : A 0 1 = 0) :
    ∃ C, SpecialLinearGroup.map φ C = A := by
  obtain ⟨y, hy⟩ := hs (A 1 1)
  have hdet := A.2
  rw [Matrix.det_fin_two, hA, zero_mul, sub_zero] at hdet
  apply lift_mul φ ⟨!![1, y; 0, 1], by simp⟩
  apply lift_one φ hs
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, zero_mul, add_zero]
  change A 0 0 * φ y = 1
  rw [hy, hdet]

theorem SL2_surjective {T : Type*} [EuclideanDomain T]
    (f : T →+* S) (hf : Function.Surjective f) :
    Function.Surjective (SpecialLinearGroup.map (n := Fin 2) f) := by
  intro A
  obtain ⟨y, hy⟩ := hf (A 0 1)
  induction y using (EuclideanDomain.r_wellFounded (R := T)).induction generalizing A with
  | h y ih =>
    by_cases he : y = 0
    · apply lift_zero f hf A
      rw [← hy, he, map_zero]
    obtain ⟨x, hx⟩ := hf (A 0 0)
    apply lift_mul f ⟨!![0, 1; -1, -(x / y)], by simp⟩
    apply ih (x % y) (EuclideanDomain.mod_lt _ he)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change f (x % y) = A 0 0 * f 1 + A 0 1 * f (-(x / y))
    rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, hx, hy, map_one, map_neg, mul_one,
      mul_neg, sub_eq_add_neg]

theorem SL2_surjective_mod (N : ℕ) :
    Function.Surjective
      (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))) :=
  SL2_surjective _ (ZMod.ringHom_surjective _)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD
section

/-!
# Finite dimensionality of modular form spaces

Evaluation at enough points is injective by taking the norm to level one.
-/

open UpperHalfPlane ModularForm MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ)

noncomputable def sample (s : Finset ℍ) : ModularForm Γ k →ₗ[ℂ] (s → ℂ) where
  toFun f z := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_one : ∃ s : Finset ℍ,
    ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ s, f z = 0) → f = 0 := by
  classical
  let K (s : Finset ℍ) := LinearMap.ker (sample 𝒮ℒ k s)
  have mem (s : Finset ℍ) (f : ModularForm 𝒮ℒ k) : f ∈ K s ↔ ∀ z ∈ s, f z = 0 := by
    unfold K
    rw [LinearMap.mem_ker, funext_iff, Subtype.forall]
    rfl
  let d (s : Finset ℍ) := Module.finrank ℂ (K s)
  obtain ⟨s, hs⟩ := Nat.sInf_mem (Set.range_nonempty d)
  refine ⟨s, fun f hf => ?_⟩
  ext z
  have he : K (insert z s) = K s := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro g hg
      rw [mem] at hg ⊢
      exact fun v hv => hg v (Finset.mem_insert_of_mem hv)
    · change d s ≤ d _
      rw [hs]
      exact Nat.sInf_le (Set.mem_range_self _)
  have hh := (mem s f).mpr hf
  rw [← he, mem] at hh
  exact hh z (Finset.mem_insert_self ..)

theorem finiteDim_ModularForm [Γ.IsArithmetic] :
    FiniteDimensional ℂ (ModularForm Γ k) := by
  obtain ⟨s, hs⟩ := sample_one (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  apply FiniteDimensional.of_injective (sample Γ k s)
  rw [injective_iff_map_eq_zero]
  intro f hf
  suffices ModularForm.norm 𝒮ℒ f = 0 by simpa [ModularForm.norm_eq_zero_iff]
  apply hs
  intro z hz
  -- Identity factor in norm product, as in Mathlib NormTrace.
  have h : f z = 0 := congrFun hf ⟨z, hz⟩
  simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa⟩

theorem finiteDim_CuspForm [Γ.IsArithmetic] :
    FiniteDimensional ℂ (CuspForm Γ k) :=
  letI := finiteDim_ModularForm Γ k
  FiniteDimensional.of_injective CuspForm.toModularFormₗ CuspForm.toModularFormₗ_injective

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end

-- OAI.NumberTheory.Transcendence.Exponential.ME.Columns
section

/-! # Interpolation columns for ME
In papers 3 and 4 we need the multiplicative (binomial) exclusions of
“Multiplicative independence of e and π via elliptic interpolation”
(ME). This file specifies shared ingredients of that argument: columns
made out of Eisenstein series, periods, and (jets of) exponentials.

We work at modular weight `12*k`, clearing poles compared with ME.
In a cusp chart we evaluate the columns on
* q in the unit disk;
* a pair X,Y of complex numbers, corresponding to frame coordinates;
* additionally, the exponential variable, via the test coefficients below.

No period geometry needed for these definitions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

/-- Fourier coefficients of E₂, E₄, E₆, parameterized by power and multiplier. -/
def eisCoeff (p : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1 else c * ArithmeticFunction.sigma p n

def eis (p : ℕ) (c : ℤ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, eisCoeff p c n * q ^ n

abbrev eq2 := eis 1 (-24)
abbrev eq4 := eis 3 240
abbrev eq6 := eis 5 (-504)

/-- Column indices: fibre degree index, second-coordinate exponent
index, modular power index. There are `d*d*k` such columns. -/
abbrev Col (k d : ℕ) := Fin d × Fin d × Fin k

section

variable {k d L : ℕ}

/-- Total degree after including the exponential factor. -/
def total (d : ℕ) := 8 * d

def fiberDegree (i : Fin d) := 4 * (d + i.val)
def frequency (i : Fin d) := total d - fiberDegree i

lemma fiber_degree_add (i : Fin d) :
    fiberDegree i + frequency i = total d := by
  unfold frequency total fiberDegree
  omega

lemma frequency_injective : Function.Injective (frequency (d := d)) := by
  intro i j h
  have hi := fiber_degree_add i
  have hj := fiber_degree_add j
  unfold fiberDegree at hi hj
  exact Fin.ext (by omega)

namespace Col

variable (c : Col k d)

def e := 2 * c.2.1.val
def x := fiberDegree c.1 - c.e
def a := 2 * c.2.2.val
def b := 3 * (k - c.2.2.val) + (d + c.1.val - c.2.1.val)

lemma fiber_degree : c.x + c.e = fiberDegree c.1 := by
  unfold x e fiberDegree
  omega

/-- Modular weight equation. -/
lemma weight : 4 * c.b + 6 * c.a + c.e = 12 * k + c.x := by
  have := c.fiber_degree
  unfold fiberDegree e at this
  unfold b a e
  omega

/-- The column before including the exponential-polynomial factor. -/
def val {R : Type*} [CommSemiring R] (E4 E6 X B : R) : R :=
  E4 ^ c.b * E6 ^ c.a * X ^ c.x * B ^ c.e

def cusp (q X Y : ℂ) : ℂ :=
  c.val (eq4 q) (eq6 q) X (eq2 q * X + 12 * Y)

end Col

/-- `r`-th derivative at zero of `t^i exp(nt)`. -/
def jet (r n i : ℕ) : ℕ :=
  r.descFactorial i * n ^ (r - i)

/-- Coefficients specifying an auxiliary function. -/
abbrev ArrayCoeff (k d L : ℕ) := (Col k d × Fin L) → ℤ

namespace ArrayCoeff

/-- Coefficients in the test corresponding to derivative index `r`. -/
def test (P : ArrayCoeff k d L) (r : ℕ) (c : Col k d) : ℤ :=
  ∑ i : Fin L, P (c, i) * (jet r (frequency c.1) i.val : ℤ)

def testCusp (P : ArrayCoeff k d L) (r : ℕ) (q X Y : ℂ) : ℂ :=
  ∑ c : Col k d, (P.test r c : ℂ) * c.cusp q X Y

end ArrayCoeff

end

open Filter

/-! Parameters with iterated limits. The depth and fibre degree
depend on the first, slow, parameter; weight and length on the second. -/

abbrev Param := ℕ × ℕ
abbrev large : Filter Param := atTop.curry atTop

namespace Param

variable (p : Param)

def depth : ℕ := p.1 ^ 40
def d : ℕ := p.1 ^ 53

def L : ℕ := 2 ^ p.2
def k : ℕ := p.2 * p.L

/-- Number of endpoint tests. -/
def tests : ℕ := p.depth * p.L

abbrev ArrayCoeff := ME.ArrayCoeff p.k p.d p.L

/-- Nonzero certificate, tests small throughout a deep cusp chart. -/
structure Deep (c V : ℝ) (θ : ℂ) (P : p.ArrayCoeff) : Prop where
  nz : P ≠ 0
  coefficients (r : ℕ) (hr : r < p.tests) (j : Col p.k p.d) :
    |(P.test r j : ℝ)| ≤ Real.exp ((p.1 : ℝ) ^ 2 * p.k)
  small (r : ℕ) (hr : r < p.tests) (q X : ℂ)
    (hq : ‖q‖ ≤ Real.exp (-c * p.depth)) (hX : ‖X‖ ≤ V) :
    ‖P.testCusp r q X θ‖ ≤ Real.exp (-((p.1 : ℝ) ^ 43 * p.k))

end Param

/-- Propagation objective. For a target ratio θ, no nonzero certificate
can have all of its tests small even on this restricted chart. -/
def Obstruction (θ : ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ V : ℕ → ℝ,
    ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff, ¬ p.Deep c (V p.1) θ P

end OAI.NumberTheory.Transcendence.Exponential.ME

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform
section

/-!
# Newforms

Definitions for the weight-two modular L-values in Papers 4 and 6,
and the interfaces for elementary newform theory used here.

We use Mathlib's `CuspForm`, the Hecke eigenform condition in its
q-expansion formulation (all Hecke operators and diamonds) and the
trace kernel formulation of the new subspace.
-/

section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

abbrev Forms (N : ℕ) := CuspForm (Gamma1 N) 2

/-- Coefficients using width one. -/
def coeff (f : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

abbrev G := GL (Fin 2) ℚ
abbrev toReal : G →* GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)

/-- Rational matrix if invertible; one otherwise. -/
def gl (m : Matrix (Fin 2) (Fin 2) ℚ) : G :=
  if h : m.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero m h else 1

def W (N : ℕ) : G := gl !![0, -1; N, 0]

/-- Fricke transform at level `N`: the slash includes determinant. -/
def fricke (N : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := f ∣[(2:ℤ)] toReal (W N)

/-- A convenient way to say trace to Γ₁(K) is zero: some nonempty finite
sum of translates under this group vanishes. (One can take coset representatives
for the level of `f`.) -/
def TraceZero (K : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (γ : Fin r → SL(2, ℤ)), (∀ i, γ i ∈ Gamma1 K) ∧
    ∑ i, f ∣[(2:ℤ)] γ i = 0

/-- New subspace via the two trace kernels at each prime dividing the level. -/
def IsNew (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N →
    TraceZero (N / p) f ∧ TraceZero (N / p) (fricke N f)

/-- Diamond eigenform. -/
def HasCharacter {N : ℕ} (f : ℍ → ℂ) (ε : DirichletCharacter ℂ N) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[(2:ℤ)] γ = ε (γ 1 1) • f

/-- Eigenform condition for all the Hecke operators, stated for normalized
forms via q-expansion. -/
def Hecke {N : ℕ} (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
    ∑ d ∈ (m.gcd n).divisors, (d : ℂ) * ε d * a (m / d * (n / d))

/-- Normalized cuspidal weight-two newform (arbitrary level and nebentypus).
We include all, not orbit representatives. -/
structure Newform where
  level : ℕ
  positive : 0 < level
  form : Forms level
  eps : DirichletCharacter ℂ level
  normalized : coeff form 1 = 1
  diamond : HasCharacter form eps
  hecke : Hecke eps (coeff form)
  isNew : IsNew level form

namespace Newform

instance (f : Newform) : NeZero f.level := ⟨f.positive.ne'⟩
instance : CoeFun Newform (fun _ => ℍ → ℂ) := ⟨fun f => f.form⟩

/-- Coefficients. -/
abbrev a (f : Newform) : ℕ → ℂ := coeff f

/-- Value at an integer in the absolutely convergent range (`n ≥ 2`).
Classical, not unitary, normalization. -/
def L (f : Newform) (n : ℕ) : ℂ := LSeries f.a n

/-- Root number via the Fricke scalar. -/
def w (f : Newform) : ℂ := -coeff (fricke f.level f) 1

/-- Relation defining coefficient orbits. -/
def Related (f g : Newform) : Prop :=
  f.level = g.level ∧ ∃ σ : Gal(ℂ/ℚ), ∀ n, σ (f.a n) = g.a n

/-- Galois action, characterized by `GaloisTheory.gal_a` and injectivity of
q-expansion on newforms. -/
def gal (σ : Gal(ℂ/ℚ)) (f : Newform) : Newform :=
  letI : Nonempty Newform := ⟨f⟩
  Classical.epsilon fun g => f.level = g.level ∧ ∀ n, σ (f.a n) = g.a n

abbrev conjQ : Gal(ℂ/ℚ) := Complex.conjAe.restrictScalars ℚ

/-- Coefficient conjugate. -/
def bar (f : Newform) : Newform := gal conjQ f

def setoid : Setoid Newform where
  r := Related
  iseqv := by
    refine ⟨fun f => ⟨rfl, 1, fun _ => rfl⟩, ?_, ?_⟩
    · rintro f g ⟨l, σ, e⟩
      exact ⟨l.symm, σ.symm, fun n => by rw [← e, σ.symm_apply_apply]⟩
    · rintro f g h ⟨l, σ, e⟩ ⟨l', σ', e'⟩
      exact ⟨l.trans l', σ' * σ, fun n => by rw [AlgEquiv.mul_apply, e, e']⟩

end Newform

/-- A coefficient orbit. -/
def Orbit := Quotient Newform.setoid
def Newform.orbit (f : Newform) : Orbit := Quotient.mk _ f

theorem orbit_eq {f g : Newform} : f.orbit = g.orbit ↔ f.Related g :=
  ⟨Quotient.exact, @Quotient.sound _ Newform.setoid f g⟩

/-- The type of embeddings, realized as forms in the orbit. -/
structure Orbit.Member (O : Orbit) where
  val : Newform
  property : val.orbit = O

lemma Orbit.Member.ext {O : Orbit} {x y : Orbit.Member O} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr
instance : CoeSort Orbit Type := ⟨Orbit.Member⟩

namespace Orbit

variable (O : Orbit)

def rep : O := ⟨Quotient.out O, Quotient.out_eq O⟩

instance : Nonempty O := ⟨O.rep⟩

def level : ℕ := Quotient.lift (s := Newform.setoid) Newform.level (fun _ _ h => h.1) O

variable {O}

@[simp] theorem level_orbit (f : Newform) : f.orbit.level = f.level := rfl

theorem level_eq (f : O) : f.val.level = O.level :=
  (level_orbit f.val).symm.trans (congrArg level f.property)

instance : NeZero O.level := by
  rw [← level_eq O.rep]
  infer_instance

end Orbit

/-! ### Interfaces -/

class GaloisTheory : Prop where
  /-- Equality as functions or of the q-expansions suffices, without a level condition. -/
  a_injective : Function.Injective Newform.a
  level_ge_two (f : Newform) : 2 ≤ f.level
  gal_level (σ : Gal(ℂ/ℚ)) (f : Newform) : (f.gal σ).level = f.level
  gal_a (σ : Gal(ℂ/ℚ)) (f : Newform) (n : ℕ) : (f.gal σ).a n = σ (f.a n)
  gal_eps (σ : Gal(ℂ/ℚ)) (f : Newform) (d : ℤ) : (f.gal σ).eps d = σ (f.eps d)
  algebraic (f : Newform) (n : ℕ) : f.a n ∈ qbar

namespace Newform
open GaloisTheory

variable [GaloisTheory] (σ σ' : Gal(ℂ/ℚ)) (f : Newform)

theorem gal_orbit : (f.gal σ).orbit = f.orbit :=
  (orbit_eq.mpr ⟨(gal_level σ f).symm, σ, fun n => (gal_a σ f n).symm⟩).symm

theorem gal_mul : f.gal (σ * σ') = (f.gal σ').gal σ := by
  apply a_injective
  funext n
  rw [gal_a, gal_a, gal_a, AlgEquiv.mul_apply]

theorem gal_one : f.gal 1 = f :=
  a_injective (funext (gal_a 1 f))

theorem bar_a (n : ℕ) : f.bar.a n = conj (f.a n) := gal_a _ f n

theorem bar_bar : f.bar.bar = f := by
  apply a_injective
  funext n
  rw [bar_a, bar_a, starRingEnd_self_apply]

theorem bar_L (n : ℕ) : f.bar.L n = conj (f.L n) := by
  simp only [L, LSeries, LSeries.term, bar_a, Complex.conj_tsum, apply_ite (starRingEnd ℂ),
    map_zero, Complex.cpow_natCast, map_div₀, map_pow, map_natCast]

end Newform

namespace Orbit

variable (O : Orbit)

/-- Galois action on an orbit. -/
def gal (σ : Gal(ℂ/ℚ)) : Equiv.Perm O :=
  Classical.epsilon fun g => ∀ f, (g f).val = f.val.gal σ

def bar : Equiv.Perm O := O.gal Newform.conjQ

variable [GaloisTheory] (σ σ' : Gal(ℂ/ℚ))

theorem gal_val (f : O) : (O.gal σ f).val = f.val.gal σ := by
  refine Classical.epsilon_spec (p := fun g : Equiv.Perm O =>
    ∀ f, (g f).val = f.val.gal σ) ?_ f
  let g (σ : Gal(ℂ/ℚ)) (f : O) : O :=
    ⟨f.val.gal σ, (f.val.gal_orbit σ).trans f.property⟩
  have h (σ σ' : Gal(ℂ/ℚ)) (h : σ' * σ = 1) (f : O) : g σ' (g σ f) = f := by
    apply Member.ext
    change (f.val.gal σ).gal σ' = _
    rw [← Newform.gal_mul, h, Newform.gal_one]
  exact ⟨⟨g σ, g σ⁻¹, h _ _ (inv_mul_cancel _), h _ _ (mul_inv_cancel _)⟩, fun _ => rfl⟩

theorem bar_val (f : O) : (O.bar f).val = f.val.bar := gal_val O _ f

theorem bar_bar (f : O) : O.bar (O.bar f) = f := by
  apply Member.ext
  rw [bar_val, bar_val, Newform.bar_bar]

theorem gal_mul (f : O) : O.gal (σ * σ') f = O.gal σ (O.gal σ' f) := by
  apply Member.ext
  rw [gal_val, gal_val, gal_val, Newform.gal_mul]

theorem gal_one (f : O) : O.gal 1 f = f := by
  apply Member.ext
  rw [gal_val, Newform.gal_one]

theorem transitive (f g : O) : ∃ σ : Gal(ℂ/ℚ), O.gal σ f = g := by
  obtain ⟨-, σ, h⟩ := orbit_eq.mp (f.property.trans g.property.symm)
  refine ⟨σ, Member.ext ?_⟩
  rw [gal_val]
  exact GaloisTheory.a_injective (funext fun n => (GaloisTheory.gal_a σ f.val n).trans (h n))

end Orbit

class FrickeTheory : Prop where
  w_ne_zero (f : Newform) : f.w ≠ 0
  w_alg (f : Newform) : f.w ∈ qbar
  scalar (f : Newform) : fricke f.level f = (-f.w) • (f.bar : ℍ → ℂ)
  transform (f : Newform) (z : ℍ) :
    f (ofComplex (-1 / (f.level * (z : ℂ)))) = -f.w * f.level * (z : ℂ)^2 * f.bar z
  gal_bar (σ : Gal(ℂ/ℚ)) (f : Newform) : f.bar.gal σ = (f.gal σ).bar
  gal_w (σ : Gal(ℂ/ℚ)) (f : Newform) (u : ℕ)
    (hu : ∀ z : ℂ, z ^ f.level = 1 → σ z = z ^ u) :
    σ f.w = ((f.gal σ).eps u)⁻¹ * (f.gal σ).w

/-! ### Eichler integrals at cusps -/

open Filter Topology

namespace Newform

/-- Primitive of τ f, zero at infinity, for τ = 2πi. -/
def eichler (f : Newform) (z : ℂ) : ℂ :=
  ∑' d : ℕ, f.a d / d * Complex.exp (2 * Real.pi * Complex.I * z * d)

/-- Modular symbol, from infinity to `r/M`. -/
def J (f : Newform) {M : ℕ} (r : ZMod M) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun y => f.eichler (r.val / (M : ℂ) + y * Complex.I))

/-- Integral of `2πi f dz` on the path from i to γ i in ℍ. -/
def period (f : Newform) (γ : SL(2, ℤ)) : ℂ :=
  f.eichler ((γ • I : ℍ) : ℂ) - f.eichler I

end Newform

class EichlerTheory : Prop where
  summable (f : Newform) {z : ℂ} (hz : 0 < z.im) :
    Summable fun d : ℕ => f.a d / d * Complex.exp (2 * Real.pi * Complex.I * z * d)
  deriv (f : Newform) (z : ℍ) :
    HasDerivAt f.eichler (2 * Real.pi * Complex.I * f z) z
  infinity (f : Newform) : Tendsto (fun z : ℍ => f.eichler z) atImInfty (𝓝 0)
  cusp (f : Newform) {M : ℕ} [NeZero M] (a : ℤ) :
    Tendsto (fun y : ℝ => f.eichler (a / (M : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (f.J (a : ZMod M)))

/-! ### Basic q-expansion API -/

open Function.Periodic ModularFormClass

section Expansion

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h : ℝ}

theorem qSum (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (f : CuspForm Γ k) (z : ℍ) :
    HasSum (fun m : ℕ => (qExpansion h f).coeff m * qParam h z ^ m) (f z) :=
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  hasSum_qExpansion hh (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
    (holo f) (bdd_at_infty f) z

def qLinear [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (n : ℕ) :
    CuspForm Γ k →ₗ[ℂ] ℂ where
  toFun f := (qExpansion h f).coeff n
  map_add' f g := by rw [FunLike.coe_add, ModularForm.qExpansion_add hh hΓ, map_add]
  map_smul' z f := by
    change (qExpansion h (z • (f : ℍ → ℂ))).coeff n = z • _
    rw [ModularForm.qExpansion_smul hh hΓ, map_smul]

theorem q_ext (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {f g : CuspForm Γ k}
    (he : ∀ m, (qExpansion h f).coeff m = (qExpansion h g).coeff m) : f = g := by
  refine CuspForm.ext (fun z => (qSum hh hΓ f z).unique ?_)
  simp_rw [he]
  exact qSum hh hΓ g z

end Expansion

theorem one_period (N : ℕ) :
    1 ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

def coeffLinear (N n : ℕ) : Forms N →ₗ[ℂ] ℂ := qLinear one_pos (one_period N) n

variable {N : ℕ}

theorem coeff_zero (f : Forms N) : coeff f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos (one_period N)

theorem coeff_ext {f g : Forms N} (he : ∀ n, 0 < n → coeff f n = coeff g n) : f = g := by
  apply q_ext one_pos (one_period N)
  rintro (_ | n)
  · exact (coeff_zero f).trans (coeff_zero g).symm
  · exact he _ (Nat.succ_pos n)

namespace Newform

theorem a_zero (f : Newform) : f.a 0 = 0 := coeff_zero _
theorem a_one (f : Newform) : f.a 1 = 1 := f.normalized

theorem hasSum (f : Newform) (z : ℍ) :
    HasSum (fun m : ℕ => f.a m * qParam 1 z ^ m) (f z) :=
  qSum one_pos (one_period _) f.form z

theorem ne_zero (f : Newform) : (f : ℍ → ℂ) ≠ 0 := by
  intro h
  have : coeff f 1 = 0 := by rw [h, coeff, qExpansion_zero, map_zero]
  exact one_ne_zero (f.normalized.symm.trans this)

end Newform

/-! ### Uniqueness at a given level -/

open Matrix

theorem diamond_lift (d : ZMod N) (hd : IsUnit d) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧ (γ 1 1 : ZMod N) = d := by
  obtain ⟨u, rfl⟩ := hd
  let s : SL(2, ZMod N) := ⟨!![↑u⁻¹, 0; 0, ↑u], by simp⟩
  obtain ⟨γ, hγ⟩ := Elliptic.SL2_surjective_mod N s
  exact ⟨γ, Gamma0_mem.mpr (congrArg (fun t : SL(2, ZMod N) => t 1 0) hγ),
    congrArg (fun t : SL(2, ZMod N) => t 1 1) hγ⟩

theorem HasCharacter.unique {f : ℍ → ℂ} {ε ε' : DirichletCharacter ℂ N} (h : HasCharacter f ε)
    (hf : f ≠ 0) (h' : HasCharacter f ε') : ε = ε' := by
  ext u
  obtain ⟨γ, hγ, e⟩ := diamond_lift (u : ZMod N) u.isUnit
  apply smul_left_injective ℂ hf
  rw [← e]
  exact (h γ hγ).symm.trans (h' γ hγ)

theorem Newform.ext {f g : Newform} (hl : f.level = g.level)
    (he : ∀ n, 0 < n → f.a n = g.a n) : f = g := by
  have h := f.diamond
  have h' := g.diamond
  have hf := f.ne_zero
  rcases f with ⟨N, hN, f, ε, _⟩
  rcases g with ⟨M, hM, g, ε', _⟩
  change N = M at hl
  subst M
  have : f = g := coeff_ext he
  subst g
  have : ε = ε' := h.unique hf h'
  subst ε'
  rfl

/-! ### Linear independence and finiteness -/

/-- Independence via separating Hecke eigenvalues, using just stability of
the relation module. -/
theorem linearIndependent_of_scaling
    {ι α V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : ι → V) (hv : ∀ i, v i ≠ 0) (a : ι → α → ℂ) (ha : Function.Injective a)
    (h : ∀ (s : Finset ι) (b : ι → ℂ), ∑ i ∈ s, b i • v i = 0 →
      ∀ t, ∑ i ∈ s, (b i * a i t) • v i = 0) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro b hb
    have aux (j) (hj : j ∈ s) : b j = 0 := by
      have : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨t, ht⟩ := Function.ne_iff.mp (ha.ne this)
      let c k := b k * (a k t - a i t)
      have ci : c i = 0 := by simp [c]
      have hc : ∑ k ∈ insert i s, c k • v k = 0 := by
        simp only [c, mul_sub, sub_smul, Finset.sum_sub_distrib, h _ _ hb]
        simp_rw [mul_comm _ (a i t), mul_smul]
        rw [← Finset.smul_sum, hb, smul_zero, sub_self]
      rw [Finset.sum_insert hi, ci, zero_smul, zero_add] at hc
      exact (mul_eq_zero.mp (ih c hc j hj)).resolve_right (sub_ne_zero.mpr ht)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Finset.sum_insert hi, Finset.sum_eq_zero (fun k hk => by rw [aux k hk, zero_smul]), add_zero] at hb

      exact (smul_eq_zero.mp hb).resolve_right (hv _)
    · exact aux j hj

def coeLinear (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ) :
    CuspForm Γ k →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Stable

variable {ι : Type*} (f : ι → Forms N) (ε : ι → DirichletCharacter ℂ N)
    (s : Finset ι) (b : ι → ℂ) (hb : ∑ i ∈ s, b i • f i = 0)

include hb

theorem sum_coeff_eq_zero (n : ℕ) :
    ∑ i ∈ s, b i * coeff (f i) n = 0 := by
  have h := congrArg (coeffLinear N n) hb
  simp only [map_sum, map_smul, map_zero] at h
  exact h

theorem sum_eps_eq_zero (hε : ∀ i, HasCharacter (f i) (ε i)) (d : ZMod N) :
    ∑ i ∈ s, (b i * ε i d) • f i = 0 := by
  by_cases hd : IsUnit d
  · obtain ⟨γ, hγ, rfl⟩ := diamond_lift d hd
    let L := coeLinear (Gamma1 N) 2
    have linj : Function.Injective L := DFunLike.coe_injective
    apply linj
    have h := congrArg (fun v => L v ∣[(2:ℤ)] γ) hb
    beta_reduce at h
    simp only [map_sum, map_smul, map_zero, SlashAction.sum_slash, SL_smul_slash,
      SlashAction.zero_slash] at h ⊢
    have h' (i) : L (f i) ∣[(2:ℤ)] γ = ε i _ • L (f i) := hε i γ hγ
    simpa only [h', ← mul_smul] using h
  · simp [MulChar.map_nonunit _ hd]

theorem sum_hecke_eq_zero (hε : ∀ i, HasCharacter (f i) (ε i))
    (h : ∀ i, Hecke (ε i) (coeff (f i))) (m : ℕ) :
    ∑ i ∈ s, (b i * coeff (f i) m) • f i = 0 := by
  obtain rfl|hm := Nat.eq_zero_or_pos m
  · simp [coeff_zero]
  refine coeff_ext (fun n hn => ?_)
  change coeffLinear N n _ = coeffLinear N n 0
  simp only [map_sum, map_zero, map_smul]
  change ∑ i ∈ s, b i * coeff (f i) m * coeff (f i) n = 0
  simp only [mul_assoc, fun i => h i m n hm hn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  have h' := sum_eps_eq_zero f ε s b hb hε d
  have h'' := sum_coeff_eq_zero f s _ h' (m / d * (n / d))
  rw [← mul_zero (d : ℂ), ← h'', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

end Stable

namespace Newform

/-- With a level equality, the same function bundled at that level. -/
def atLevel (f : Newform) (e : f.level = N) : Forms N :=
  Eq.mp (congrArg Forms e) f.form

theorem coe_atLevel (f : Newform) (e : f.level = N) : ⇑(f.atLevel e) = ⇑f := by subst N; rfl

variable {ι : Type*} (f : ι → Newform) (hf : Function.Injective f)
    (e : ∀ i, (f i).level = N)

include hf

theorem linearIndependent_atLevel :
    LinearIndependent ℂ (fun i => (f i).atLevel (e i)) := by
  have aux (g : Newform) (eg : g.level = N) :
      ∃ ε : DirichletCharacter ℂ N, HasCharacter (g.atLevel eg) ε ∧ Hecke ε (coeff (g.atLevel eg)) := by
    subst N
    exact ⟨_, g.diamond, g.hecke⟩
  choose ε hε h using fun i => aux (f i) (e i)
  refine linearIndependent_of_scaling _ ?_ (fun i => coeff ((f i).atLevel (e i))) ?_
    (fun s b hb => sum_hecke_eq_zero _ ε s b hb hε h)
  · exact fun i h => (f i).ne_zero (((f i).coe_atLevel (e i)).symm.trans (congrArg DFunLike.coe h))
  · intro i j h
    refine hf (Newform.ext ((e i).trans (e j).symm) ?_)
    beta_reduce at h
    rw [coe_atLevel, coe_atLevel] at h
    exact fun n _ => congrFun h n

include e

theorem linearIndependent :
    LinearIndependent ℂ (fun i => (f i : ℍ → ℂ)) := by
  have h := (linearIndependent_atLevel f hf e).map' (coeLinear _ _)
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  change LinearIndependent ℂ (fun i => ⇑((f i).atLevel (e i))) at h
  simpa only [coe_atLevel] using h

end Newform

namespace Orbit

theorem val_injective {O : Orbit} : Function.Injective (fun f : O => f.val) :=
  fun _ _ => Member.ext

theorem linearIndependent (O : Orbit) :
    LinearIndependent ℂ (fun f : O => (f.val : ℍ → ℂ)) :=
  Newform.linearIndependent _ val_injective level_eq

theorem finite (O : Orbit) : Finite O :=
  have : FiniteDimensional ℂ (Forms O.level) := Elliptic.finiteDim_CuspForm _ _
  (Newform.linearIndependent_atLevel _ val_injective level_eq).finite

instance (O : Orbit) : Fintype O :=
  have := finite O
  Fintype.ofFinite O

end Orbit

end OAI.NumberTheory.Transcendence.MixedTate.Modular

end
end
end

-- OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan
section

/-! # Eisenstein series and Ramanujan's differential equations

Connect our ME disk functions to Mathlib modular forms. Prove Ramanujan's equations
by observing that the differences would be level-one cusp forms of small weight.
Also some preliminaries on analytic functions on the upper half-plane expressed via q.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

/-- The period-one Fourier parameter. -/
def qmap : ℂ → ℂ := Function.Periodic.qParam 1

lemma qmap_apply (z : ℂ) : qmap z = exp ((2 * π * I) * z) := by
  simp [qmap, Function.Periodic.qParam]

lemma norm_qmap_lt (z : ℍ) : ‖qmap z‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.im_pos

lemma exists_qmap {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : ∃ z : ℍ, qmap z = q :=
  ⟨⟨_, Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩,
    Function.Periodic.qParam_right_inv one_ne_zero hq0⟩

lemma hasDerivAt_qmap (z : ℂ) : HasDerivAt qmap ((2 * π * I) * qmap z) z := by
  rw [funext qmap_apply]
  simpa [mul_comm ((2 * π * I))] using ((hasDerivAt_id' z).const_mul ((2 * π * I))).cexp

lemma tendsto_qmap : Tendsto (fun z : ℍ => qmap z) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty one_pos

/-- A function expressed via an analytic disk function. -/
structure InQ (f : ℍ → ℂ) (g : ℂ → ℂ) : Prop where
  an {q : ℂ} : ‖q‖ < 1 → AnalyticAt ℂ g q
  eq (z : ℍ) : f z = g (qmap z)

namespace InQ

variable {f : ℍ → ℂ} {g : ℂ → ℂ}

lemma tendsto (h : InQ f g) : Tendsto f atImInfty (𝓝 (g 0)) := by
  rw [funext h.eq]
  exact (h.an (by simp)).continuousAt.tendsto.comp tendsto_qmap

lemma diff (h : InQ f g) : InQ (D f) (fun q => q * deriv g q) := by
  refine ⟨fun hq => analyticAt_id.mul (h.an hq).deriv, fun z => ?_⟩
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq,
    ((h.an (norm_qmap_lt z)).differentiableAt.hasDerivAt.comp _ (hasDerivAt_qmap z)).deriv]
  rw [← div_eq_inv_mul, div_eq_iff two_pi_I_ne_zero]
  ring

lemma tendsto_diff (h : InQ f g) : Tendsto (D f) atImInfty (𝓝 0) := by
  simpa only [zero_mul] using h.diff.tendsto

end InQ

lemma inQ_ofHasSum {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)) :
    InQ f (fun q => ∑' n, a n * q ^ n) := by
  refine ⟨?_, fun z => (h z).tsum_eq.symm⟩
  intro q hq
  simp only [← smul_eq_mul, ← FormalMultilinearSeries.ofScalars_sum_eq]
  apply FormalMultilinearSeries.analyticOnNhd
  obtain ⟨r,hqr,hr⟩ := exists_between hq
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  obtain ⟨z,hz⟩ := exists_qmap (q := (r : ℂ)) (by simpa [abs_of_pos hr0]) (by exact_mod_cast hr0.ne')
  have hed : edist q 0 < (r.toNNReal : ENNReal) := by
    change edist q 0 < ENNReal.ofReal r
    rwa [edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hr0]
  refine lt_of_lt_of_le hed (FormalMultilinearSeries.le_radius_of_summable _ ?_)
  simpa [hz, norm_mul, abs_of_pos hr0, hr0.le, FormalMultilinearSeries.ofScalars_norm]
    using (h z).summable.norm

lemma sum_E2 (z : ℍ) :
    HasSum (fun n => (eisCoeff 1 (-24) n : ℂ) * qmap z ^ n) (E2 z) := by
  simpa [qmap_apply, eisCoeff] using hasSum_qExpansion_E2 z

lemma sum_modular {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    HasSum (fun n => (qExpansion 1 f).coeff n * qmap z ^ n) (f z) :=
  UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) z

lemma qexp_E4 (n : ℕ) :
    (qExpansion 1 E₄).coeff n = (eisCoeff 3 240 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨2,rfl⟩]
  norm_num [eisCoeff, show bernoulli 4 = -1 / 30 by decide +kernel]

lemma qexp_E6 (n : ℕ) :
    (qExpansion 1 E₆).coeff n = (eisCoeff 5 (-504) n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨3,rfl⟩]
  norm_num [eisCoeff, show bernoulli 6 = 1 / 42 by decide +kernel]

lemma sum_E4 (z : ℍ) :
    HasSum (fun n => (eisCoeff 3 240 n : ℂ) * qmap z ^ n) (E₄ z) := by
  simpa only [qexp_E4] using sum_modular E₄ z

lemma sum_E6 (z : ℍ) :
    HasSum (fun n => (eisCoeff 5 (-504) n : ℂ) * qmap z ^ n) (E₆ z) := by
  simpa only [qexp_E6] using sum_modular E₆ z

lemma eis_zero (p : ℕ) (c : ℤ) : eis p c 0 = 1 := by
  rw [eis, tsum_eq_single 0 (by intros; rw [zero_pow (by assumption), mul_zero])]
  simp [eisCoeff]

lemma inQ_E2 : InQ E2 eq2 := inQ_ofHasSum sum_E2
lemma tendsto_E2 : Tendsto E2 atImInfty (𝓝 1) := by
  simpa only [eq2, eis_zero] using inQ_E2.tendsto

lemma inQ_E4 : InQ E₄ eq4 := inQ_ofHasSum sum_E4
lemma tendsto_E4 : Tendsto E₄ atImInfty (𝓝 1) := by
  simpa only [eq4, eis_zero] using inQ_E4.tendsto

lemma inQ_E6 : InQ E₆ eq6 := inQ_ofHasSum sum_E6
lemma tendsto_E6 : Tendsto E₆ atImInfty (𝓝 1) := by
  simpa only [eq6, eis_zero] using inQ_E6.tendsto

lemma modular_slash {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2,ℤ)) :
    ⇑f ∣[k] γ = ⇑f :=
  SlashInvariantForm.slash_action_eqn f _ ⟨γ,rfl⟩

lemma sub_slash (k : ℤ) (γ : SL(2,ℤ)) (f g : ℍ → ℂ) :
    (f - g) ∣[k] γ = f ∣[k] γ - g ∣[k] γ := by
  ext z
  simp [SL_slash_apply, sub_mul]

private lemma low {k : ℤ} (hk : k < 12) {f : ℍ → ℂ} {a : ℂ}
    (g : ModularForm 𝒮ℒ k) (hg : Tendsto g atImInfty (𝓝 1))
    (hf : MDiff f) (hs : ∀ γ : SL(2,ℤ), f ∣[k] γ = f)
    (ha : Tendsto f atImInfty (𝓝 a)) (z : ℍ) : f z = a * g z := by
  have s (γ : SL(2,ℤ)) : (f - a • ⇑g) ∣[k] γ = f - a • ⇑g := by
    rw [sub_slash, hs, SL_smul_slash, modular_slash]
  let F : CuspForm 𝒮ℒ k :=
    { toFun := f - a • ⇑g
      slash_action_eq' := fun _ ⟨γ,hγ⟩ => hγ ▸ s γ
      holo' := hf.sub ((ModularFormClass.holo g).const_smul _)
      zero_at_cusps' := by
        intro _ hc
        apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
        intro γ _
        rw [s]
        change Tendsto _ atImInfty (𝓝 (0 : ℂ))
        simpa using! ha.sub (hg.const_mul a) }
  apply sub_eq_zero.mp
  change F z = 0
  rw [rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) F]
  rfl

private lemma low_serre {k : ℤ} (hk : k + 2 < 12)
    (f : ModularForm 𝒮ℒ k) (hf : Tendsto f atImInfty (𝓝 1))
    (hf' : Tendsto (D f) atImInfty (𝓝 0))
    (g : ModularForm 𝒮ℒ (k + 2)) (hg : Tendsto g atImInfty (𝓝 1))
    (z : ℍ) :
    serreDerivative k f z = (-(k : ℂ) * 12⁻¹) * g z := by
  have hd := ModularFormClass.holo f
  refine low hk g hg (serreDerivative_mdifferentiable _ hd)
    (fun γ => serreDerivative_slash_invariant hd (modular_slash f γ)) ?_ z
  rw [serreDerivative_eq]
  simpa using hf'.sub ((tendsto_E2.const_mul ((k : ℂ) * 12⁻¹)).mul hf)

theorem diff_E4 (z : ℍ) : D E₄ z = (E2 z * E₄ z - E₆ z) / 3 := by
  have h := low_serre (k := 4) (by decide) E₄ tendsto_E4 inQ_E4.tendsto_diff E₆ tendsto_E6 z
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h

theorem diff_E6 (z : ℍ) : D E₆ z = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  have hg : Tendsto (fun z => E₄ z * E₄ z) atImInfty (𝓝 1) := by simpa using tendsto_E4.mul tendsto_E4
  have h := low_serre (k := 6) (by decide) E₆ tendsto_E6 inQ_E6.tendsto_diff (E₄.mul E₄) hg z
  change _ = _ * (E₄ z * E₄ z) at h
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h

lemma denom_SL (γ : SL(2,ℤ)) (z : ℂ) :
    denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [denom]

lemma E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    (E2 ∣[(2 : ℤ)] γ) z = E2 z + 12 * ((2 * Real.pi * Complex.I))⁻¹ * ((γ 1 0 : ℂ) / denom γ z) := by
  rw [E2_slash_action, riemannZeta_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [denom_ne_zero, hπ, I_ne_zero]
  ring_nf
  rw [I_sq]
  ring

private lemma diff_E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    D (E2 ∣[(2 : ℤ)] γ) z = D E2 z - 12 * (((2 * Real.pi * Complex.I))⁻¹ * ((γ 1 0 : ℂ) / denom γ z)) ^ 2 := by
  have he : (E2 ∣[(2 : ℤ)] γ) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun w => (E2 ∘ ofComplex) w + 12 * ((2 * Real.pi * Complex.I))⁻¹ * ((γ 1 0 : ℂ) / denom γ w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, E2_slash, Function.comp_apply, ofComplex_apply_of_im_pos hw]
  have hd : HasDerivAt (denom γ) (γ 1 0 : ℂ) z := by
    rw [funext (denom_SL γ)]
    simpa using ((hasDerivAt_id' (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  have he2 := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
  rw [normalizedDerivOfComplex, normalizedDerivOfComplex, he.deriv_eq,
    (he2.fun_add (((hasDerivAt_const _ (γ 1 0 : ℂ)).fun_div hd (denom_ne_zero γ z)).const_mul _)).deriv]
  ring

theorem diff_E2 (z : ℍ) : D E2 z = (E2 z ^ 2 - E₄ z) / 12 := by
  have hd := E2_mdifferentiable
  let f := D E2 - ((12 : ℂ)⁻¹) • (E2 * E2)
  have hfd : MDiff f :=
    (normalizedDerivOfComplex_mdifferentiable hd).sub ((hd.mul hd).const_smul _)
  have hs (γ : SL(2,ℤ)) : f ∣[(4 : ℤ)] γ = f := by
    funext w
    have h := diff_E2_slash γ w
    rw [normalizedDerivOfComplex_SL_slash hd, Pi.sub_apply, E2_slash] at h
    push_cast at h
    change (f ∣[(2 + 2 : ℤ)] γ) w = f w
    dsimp only [f]
    rw [sub_slash, SL_smul_slash, mul_slash_SL2]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, E2_slash]
    rw [show (2 + 2 : ℤ) = 4 by decide]
    linear_combination h
  have ht : Tendsto f atImInfty (𝓝 (-(12 : ℂ)⁻¹)) := by
    simpa using! inQ_E2.tendsto_diff.sub ((tendsto_E2.mul tendsto_E2).const_mul (12 : ℂ)⁻¹)
  have h := low (by decide) E₄ tendsto_E4 hfd hs ht z
  change D E2 z - 12⁻¹ * (E2 z * E2 z) = _ at h
  linear_combination h

lemma hasDerivAt_normalized {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    HasDerivAt (f ∘ ofComplex) ((2 * Real.pi * Complex.I) * D f z) z := by
  rw [normalizedDerivOfComplex, mul_inv_cancel_left₀ two_pi_I_ne_zero]
  exact (mdifferentiableAt_iff.mp (hf z)).hasDerivAt

theorem hasDerivAt_E2 (z : ℍ) :
    HasDerivAt (E2 ∘ ofComplex) ((2 * Real.pi * Complex.I) * ((E2 z ^ 2 - E₄ z) / 12)) z := by
  rw [← diff_E2]
  exact hasDerivAt_normalized E2_mdifferentiable _

theorem hasDerivAt_E4 (z : ℍ) :
    HasDerivAt (E₄ ∘ ofComplex) ((2 * Real.pi * Complex.I) * ((E2 z * E₄ z - E₆ z) / 3)) z := by
  rw [← diff_E4]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _

theorem hasDerivAt_E6 (z : ℍ) :
    HasDerivAt (E₆ ∘ ofComplex) ((2 * Real.pi * Complex.I) * ((E2 z * E₆ z - E₄ z ^ 2) / 2)) z := by
  rw [← diff_E6]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash
section

/-!
# Variable-level cusp forms and slash

We give conveniences for re-leveling and slashing cusp forms; congruence level
always, but otherwise no newform or weight restriction. `Global k f` will mean
cuspidal of weight k at some congruence level, and `InvAt k Γ f` will separately
record slash invariance. This makes it easy to use arbitrary rational slashes
(the `SlashAction` on `G` here is scoped).
-/

section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

variable {N M : ℕ}

/-! ### Level -/

theorem gamma_le (h : N ∣ M) : Γ(M) ≤ Γ(N) := by
  intro γ hγ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Gamma_mem.mp hγ
  apply Gamma_mem.mpr
  let r := ZMod.castHom h (ZMod N)
  simpa using And.intro (congrArg r h₁) <|
    And.intro (congrArg r h₂) <| And.intro (congrArg r h₃) (congrArg r h₄)

theorem gamma1_le (h : N ∣ M) : Gamma1 M ≤ Gamma1 N := by
  intro γ hγ
  obtain ⟨h₁, h₂, h₃⟩ := (Gamma1_mem ..).mp hγ
  apply (Gamma1_mem ..).mpr
  let r := ZMod.castHom h (ZMod N)
  simpa using And.intro (congrArg r h₁) <|
    And.intro (congrArg r h₂) (congrArg r h₃)

theorem gamma0_le (h : N ∣ M) : Gamma0 M ≤ Gamma0 N := by
  intro γ hγ
  exact Gamma0_mem.mpr <| by
    simpa using congrArg (ZMod.castHom h (ZMod N)) (Gamma0_mem.mp hγ)

theorem gamma_le_gamma1 (N : ℕ) : Γ(N) ≤ Gamma1 N := by
  intro γ hγ
  obtain ⟨h₁, -, h₃, h₄⟩ := Gamma_mem.mp hγ
  exact (Gamma1_mem ..).mpr ⟨h₁, h₄, h₃⟩

/-- Testing congruence modulo N. -/
abbrev red (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

theorem red_apply (N : ℕ) (γ : SL(2, ℤ)) (i j : Fin 2) :
    red N γ i j = (γ i j : ZMod N) := rfl

theorem gamma_of_red_eq {γ δ : SL(2, ℤ)} (h : red N γ = red N δ) :
    γ * δ⁻¹ ∈ Γ(N) := by
  change red N _ = 1
  rw [map_mul, map_inv, h, mul_inv_cancel]

/-! ### Slash by rational matrices -/

abbrev qsl : SL(2, ℤ) →* G :=
  Matrix.SpecialLinearGroup.mapGL ℚ

theorem qsl_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    (qsl γ).val i j = γ i j := rfl

theorem toReal_apply (A : G) (i j : Fin 2) :
    (toReal A).val i j = A.val i j := by
  change algebraMap ℚ ℝ _ = _
  exact eq_ratCast _ _

theorem toReal_qsl (γ : SL(2, ℤ)) :
    toReal (qsl γ) = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  ext i j
  rw [toReal_apply, qsl_apply, Rat.cast_intCast]
  rfl

theorem toReal_det (A : G) : (toReal A).det.val = (A.det.val : ℝ) := by
  simp [Matrix.det_fin_two]

theorem qsl_det (γ : SL(2, ℤ)) : (qsl γ).det.val = 1 := by
  simp [qsl]

scoped instance : SlashAction ℤ G (ℍ → ℂ) :=
  monoidHomSlashAction toReal

variable {k : ℤ} {A : G} {f g : ℍ → ℂ}

theorem slash_qsl (k : ℤ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    f ∣[k] qsl γ = f ∣[k] γ := by
  change f ∣[k] toReal (qsl γ) = _
  rw [toReal_qsl]
  rfl

theorem slash_rat (k : ℤ) (f : ℍ → ℂ) (A : G) : f ∣[k] A = f ∣[k] toReal A := rfl

theorem toReal_pos (hA : 0 < A.det.val) : 0 < (toReal A).det.val := by
  rwa [toReal_det, Rat.cast_pos]

theorem sigma_apply (hA : 0 < A.det.val) (z : ℂ) : σ (toReal A) z = z := by
  rw [σ, ite_eq_left (toReal_pos hA)]
  rfl

theorem rat_smul_slash (hA : 0 < A.det.val) (k : ℤ) (f : ℍ → ℂ) (c : ℂ) :
    (c • f) ∣[k] A = c • f ∣[k] A := by
  rw [slash_rat, slash_rat, smul_slash, sigma_apply hA]

theorem num_toReal (A : G) (z : ℂ) :
    num (toReal A) z = A.val 0 0 * z + A.val 0 1 := by
  simp only [num, toReal_apply, Complex.ofReal_ratCast]

theorem denom_toReal (A : G) (z : ℂ) :
    denom (toReal A) z = A.val 1 0 * z + A.val 1 1 := by
  simp only [denom, toReal_apply, Complex.ofReal_ratCast]

theorem rat_slash_apply (hA : 0 < A.det.val) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] A) z = f (toReal A • z) * (A.det.val : ℂ) ^ (k - 1) *
      denom (toReal A) z ^ (-k) := by
  rw [slash_rat, slash_apply, sigma_apply hA, abs_of_pos (toReal_pos hA),
    toReal_det, Complex.ofReal_ratCast]

/-! ### Slash levels -/

def Deeper (M N : ℕ) (A : G) : Prop :=
  ∀ γ ∈ Γ(M), ∃ δ ∈ Γ(N), A * qsl γ = qsl δ * A

theorem exists_deeper (N : ℕ) [NeZero N] (A : G) :
    ∃ M : ℕ, NeZero M ∧ Deeper M N A := by
  obtain ⟨M, hM, h⟩ := exists_Gamma_le_conj A N
  refine ⟨M, ⟨hM⟩, fun γ hγ => ?_⟩
  obtain ⟨δ, hδ, e⟩ := h γ hγ
  exact ⟨δ, hδ, mul_inv_eq_iff_eq_mul.mp e.symm⟩

/-- A common deeper level (simultaneously for finitely many rational matrices). -/
theorem deepen {ι : Type*} [Finite ι] (N : ℕ) [NeZero N] (A : ι → G) :
    ∃ M : ℕ, NeZero M ∧ ∀ i, Deeper M N (A i) := by
  choose M hM h using fun i => exists_deeper N (A i)
  let := Fintype.ofFinite ι
  refine ⟨∏ i, M i, ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hM i).out⟩, ?_⟩
  exact fun i γ hγ => h i γ (gamma_le (Finset.dvd_prod_of_mem M (Finset.mem_univ _)) hγ)

def InvAt (k : ℤ) (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ, f ∣[k] γ = f

variable {Γ Δ : Subgroup SL(2, ℤ)}

theorem invAt (f : CuspForm Γ k) : InvAt k Γ f :=
  fun γ hγ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩

namespace InvAt

theorem mono (h : InvAt k Γ f) (hΓ : Δ ≤ Γ) : InvAt k Δ f :=
  fun γ hγ => h γ (hΓ hγ)

theorem qsl_slash (h : InvAt k Γ f) (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) :
    f ∣[k] qsl γ = f := (slash_qsl ..).trans (h γ hγ)

theorem congr (h : InvAt k Γ f) {γ δ : SL(2, ℤ)} (hγ : γ * δ⁻¹ ∈ Γ) :
    f ∣[k] γ = f ∣[k] δ := by
  symm
  calc
    _ = (f ∣[k] (γ * δ⁻¹)) ∣[k] δ := by rw [h _ hγ]
    _ = _ := by rw [← SlashAction.slash_mul, inv_mul_cancel_right]

theorem congr_red (h : InvAt k Γ(N) f) {γ δ : SL(2, ℤ)} (e : red N γ = red N δ) :
    f ∣[k] γ = f ∣[k] δ :=
  h.congr (gamma_of_red_eq e)

theorem zero : InvAt k Γ 0 :=
  fun _ _ => SlashAction.zero_slash _ _

theorem add (hf : InvAt k Γ f) (hg : InvAt k Γ g) : InvAt k Γ (f + g) :=
  fun γ hγ => by rw [SlashAction.add_slash, hf γ hγ, hg γ hγ]

theorem smul (hf : InvAt k Γ f) (a : ℂ) : InvAt k Γ (a • f) :=
  fun γ hγ => by rw [SL_smul_slash, hf γ hγ]

theorem neg (hf : InvAt k Γ f) : InvAt k Γ (-f) := by simpa using hf.smul (-1)
theorem sub (hf : InvAt k Γ f) (hg : InvAt k Γ g) : InvAt k Γ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, InvAt k Γ (f i)) : InvAt k Γ (∑ i ∈ s, f i) :=
  fun γ hγ => by
    rw [SlashAction.sum_slash]
    exact Finset.sum_congr rfl (fun i hi => h i hi γ hγ)

theorem slash (hf : InvAt k Γ f)
    (h : ∀ γ ∈ Δ, ∃ δ ∈ Γ, A * qsl γ = qsl δ * A) :
    InvAt k Δ (f ∣[k] A) := by
  intro γ hγ
  obtain ⟨δ, hδ, e⟩ := h γ hγ
  rw [← slash_qsl, ← SlashAction.slash_mul, e, SlashAction.slash_mul, hf.qsl_slash δ hδ]

theorem slash_SL (hf : InvAt k Γ(N) f) (δ : SL(2, ℤ)) : InvAt k Γ(N) (f ∣[k] δ) := by
  rw [← slash_qsl]
  apply hf.slash
  intro γ hγ
  refine ⟨δ*γ*δ⁻¹, (Gamma_normal N).conj_mem γ hγ δ, ?_⟩
  rw [map_mul, map_mul, map_inv, inv_mul_cancel_right]

end InvAt

/-! ### Cuspidality -/

open scoped ModularGroup Manifold

/-- A cusp form (variable congruence level). -/
structure Global (k : ℤ) (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  cusp {c : OnePoint ℝ} : IsCusp c 𝒮ℒ → c.IsZeroAt f k
  inv : ∃ N : ℕ, NeZero N ∧ InvAt k Γ(N) f

open Subgroup.IsArithmetic

theorem of_arithmetic {H : Subgroup (GL (Fin 2) ℝ)} [H.IsArithmetic]
    (f : CuspForm H k) (h : ∃ N : ℕ, NeZero N ∧ InvAt k Γ(N) f) :
    Global k f where
  holo := f.holo'
  cusp hc := f.zero_at_cusps' ((isCusp_iff_isCusp_SL2Z H).mpr hc)
  inv := h

theorem of_cusp (hΓ : IsCongruenceSubgroup Γ) (f : CuspForm Γ k) : Global k f := by
  have := hΓ.finiteIndex
  obtain ⟨N, hN, h⟩ := hΓ
  exact of_arithmetic f ⟨N, ⟨hN⟩, (invAt f).mono h⟩

theorem of_gamma [NeZero N] (f : CuspForm Γ(N) k) : Global k f :=
  of_cusp (Gamma_is_cong_sub N) f

theorem of_gamma1 [NeZero N] (f : CuspForm (Gamma1 N) k) : Global k f :=
  of_cusp (Gamma1_is_congruence N) f

namespace Global

/-- Bundle as a cusp form at a level at which it is invariant. -/
def bundle (h : Global k f) (hΓ : InvAt k Γ f) : CuspForm Γ k where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact hΓ γ hγ
  holo' := h.holo
  zero_at_cusps' hc := h.cusp <| hc.mono <| by
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨γ, rfl⟩

theorem coe_bundle (h : Global k f) (hΓ : InvAt k Γ f) :
    ⇑(h.bundle hΓ) = f := rfl

theorem common {ι : Type*} [Finite ι] {F : ι → ℍ → ℂ}
    (h : ∀ i, Global k (F i)) : ∃ N : ℕ, NeZero N ∧ ∀ i, InvAt k Γ(N) (F i) := by
  choose M hM hi using fun i => (h i).inv
  let := Fintype.ofFinite ι
  refine ⟨∏ i, M i, ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hM i).out⟩, ?_⟩
  exact fun i => (hi i).mono (gamma_le (Finset.dvd_prod_of_mem M (Finset.mem_univ _)))

theorem common₂ (hf : Global k f) (hg : Global k g) :
    ∃ N : ℕ, NeZero N ∧ InvAt k Γ(N) f ∧ InvAt k Γ(N) g := by
  obtain ⟨N, hN, h⟩ := common (k := k) (F := fun b => cond b f g) (by rintro (_|_) <;> assumption)
  exact ⟨N, hN, h true, h false⟩

theorem zero : Global k 0 := of_gamma (N := 1) (k := k) 0

theorem add (hf : Global k f) (hg : Global k g) : Global k (f + g) := by
  obtain ⟨N, hN, hf', hg'⟩ := hf.common₂ hg
  exact of_gamma (hf.bundle hf' + hg.bundle hg')

theorem smul (hf : Global k f) (a : ℂ) : Global k (a • f) := by
  obtain ⟨N, hN, hf'⟩ := hf.inv
  exact of_gamma (a • hf.bundle hf')

theorem neg (hf : Global k f) : Global k (-f) := by simpa using hf.smul (-1)
theorem sub (hf : Global k f) (hg : Global k g) : Global k (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, Global k (f i)) : Global k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

open ConjAct
open scoped Pointwise in
theorem slash (hf : Global k f) (A : G) : Global k (f ∣[k] A) := by
  obtain ⟨N, hN, h⟩ := hf.inv
  obtain ⟨M, hM, d⟩ := exists_deeper N A
  have ar : (toConjAct (toReal A)⁻¹ • (Γ(N) : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
    rw [← map_inv]
    exact Subgroup.IsArithmetic.conj _ A⁻¹
  exact of_arithmetic (CuspForm.translate (hf.bundle h) (toReal A)) ⟨M, hM, h.slash d⟩

theorem slash_SL (hf : Global k f) (γ : SL(2, ℤ)) : Global k (f ∣[k] γ) := by
  rw [← slash_qsl]
  exact hf.slash _

end Global

/-! ### Changing level -/

/-- Forget invariance. -/
def forgetLevel (h : Δ ≤ Γ) : CuspForm Γ k →ₗ[ℂ] CuspForm Δ k where
  toFun f := {
    toFun := f
    slash_action_eq' γ hγ := SlashInvariantFormClass.slash_action_eq f γ
      (Subgroup.map_mono h hγ)
    holo' := f.holo'
    zero_at_cusps' hc := f.zero_at_cusps' (hc.mono (Subgroup.map_mono h))
  }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Increase Γ₁ level. -/
def raise (h : N ∣ M) : CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm (Gamma1 M) k :=
  forgetLevel (gamma1_le h)

theorem coe_raise (h : N ∣ M) (f : CuspForm (Gamma1 N) k) :
    ⇑(raise h f) = ⇑f := rfl

/-- At principal level. -/
def atGamma : CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm Γ(N) k :=
  forgetLevel (gamma_le_gamma1 N)

theorem coe_atGamma (f : CuspForm (Gamma1 N) k) : ⇑(atGamma f) = ⇑f := rfl

/-- Bundled slash on a deeper level. -/
def Deeper.slash [NeZero N] (h : Deeper M N A) (f : CuspForm Γ(N) k) :
    CuspForm Γ(M) k :=
  ((of_gamma f).slash A).bundle ((invAt f).slash h)

theorem Deeper.coe_slash [NeZero N] (h : Deeper M N A) (f : CuspForm Γ(N) k) :
    ⇑(h.slash f) = (f : ℍ → ℂ) ∣[k] A := rfl

/-- Bundled slash at principal level. -/
def slashSL [NeZero N] (γ : SL(2, ℤ)) : CuspForm Γ(N) k →ₗ[ℂ] CuspForm Γ(N) k where
  toFun f := ((of_gamma f).slash_SL γ).bundle ((invAt f).slash_SL γ)
  map_add' f g := DFunLike.coe_injective (SlashAction.add_slash k γ (⇑f) (⇑g))
  map_smul' a f := DFunLike.coe_injective (SL_smul_slash k γ f a)

theorem coe_slashSL [NeZero N] (γ : SL(2, ℤ)) (f : CuspForm Γ(N) k) :
    ⇑(slashSL γ f) = (f : ℍ → ℂ) ∣[k] γ := rfl

/-! ### Explicit matrices -/

open Matrix

theorem gl_val {m : Matrix (Fin 2) (Fin 2) ℚ} (h : m.det ≠ 0) :
    (gl m).val = m := by
  rw [gl, dite_eq_left h]
  rfl

theorem val_qsl (γ : SL(2, ℤ)) :
    (qsl γ).val = !![(γ 0 0 : ℚ), γ 0 1; γ 1 0, γ 1 1] :=
  Matrix.eta_fin_two _

theorem congr_two {α : Type*} {a b c d a' b' c' d' : α}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [ha, hb, hc, hd]

def Bmat (a b d : ℚ) := gl !![a, b; 0, d]
def Umat (b : ℚ) := Bmat 1 b 1
def Vmat (n : ℕ) := Bmat n 0 1
def Zmat (a : ℚ) := Bmat a 0 a

section Upper
variable {a d : ℚ}

theorem val_B (h : 0 < a * d) (b : ℚ) : (Bmat a b d).val = !![a, b; 0, d] :=
  gl_val (by simpa using h.ne')

theorem det_B (h : 0 < a * d) (b : ℚ) : (Bmat a b d).det.val = a * d := by
  simp [val_B h]

theorem pos_B (h : 0 < a * d) (b : ℚ) : 0 < (Bmat a b d).det.val := by rwa [det_B h]

theorem smul_B (h : 0 < a * d) (b : ℚ) (z : ℍ) :
    ((toReal (Bmat a b d) • z : ℍ) : ℂ) = (a * (z : ℂ) + b) / d := by
  rw [coe_smul_of_det_pos (toReal_pos (pos_B h b)), num_toReal, denom_toReal, val_B h]
  simp

theorem slash_B (h : 0 < a * d) (k : ℤ) (f : ℍ → ℂ) (b : ℚ) (z : ℍ) :
    (f ∣[k] Bmat a b d) z = f (toReal (Bmat a b d) • z) * (a : ℂ) ^ (k-1) / d := by
  rw [rat_slash_apply (pos_B h b), denom_toReal, det_B h, val_B h]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (right_ne_zero_of_mul h.ne')
  simp only [of_apply, cons_val_zero, cons_val_one,
    Rat.cast_zero, zero_mul, zero_add, Rat.cast_mul]
  rw [mul_zpow, ← mul_assoc, mul_assoc _ ((d : ℂ) ^ _), ← zpow_add₀ hd,
    show k-1 + -k = -1 by omega, show ∀ z : ℂ, z ^ (-1 : ℤ) = z⁻¹ from fun z => by simp, div_eq_mul_inv]

end Upper

theorem val_Z {a : ℚ} (ha : a ≠ 0) : (Zmat a).val = !![a, 0; 0, a] :=
  val_B (mul_self_pos.mpr ha) _

theorem smul_Z {a : ℚ} (ha : a ≠ 0) (z : ℍ) : toReal (Zmat a) • z = z := by
  apply UpperHalfPlane.ext
  rw [Zmat, smul_B (mul_self_pos.mpr ha), Rat.cast_zero, add_zero]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast ha)

theorem slash_Z {a : ℚ} (ha : a ≠ 0) (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] Zmat a = ((a : ℂ) ^ (k - 2)) • f := by
  funext z
  rw [Zmat, slash_B (mul_self_pos.mpr ha), ← Zmat, smul_Z ha,
    Pi.smul_apply, smul_eq_mul]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [show k-2 = (k-1)-1 by omega, zpow_sub₀ ha' (k-1), zpow_one]
  ring

theorem val_U (b : ℚ) : (Umat b).val = !![1, b; 0, 1] :=
  val_B (by simp) _

theorem det_U (b : ℚ) : (Umat b).det.val = 1 := by simp [val_U]
theorem pos_U (b : ℚ) : 0 < (Umat b).det.val := by rw [det_U]; exact one_pos

theorem smul_U (b : ℚ) (z : ℍ) :
    ((toReal (Umat b) • z : ℍ) : ℂ) = (z : ℂ) + b := by
  rw [Umat, smul_B (by simp)]
  simp

theorem slash_U (k : ℤ) (f : ℍ → ℂ) (b : ℚ) (z : ℍ) :
    (f ∣[k] Umat b) z = f (toReal (Umat b) • z) := by
  rw [Umat, slash_B (by simp)]
  simp

theorem U_zero : Umat 0 = 1 := by
  apply Units.ext
  rw [val_U, Units.val_one, one_fin_two]

theorem U_add (a b : ℚ) : Umat (a+b) = Umat a * Umat b := by
  apply Units.ext
  rw [Units.val_mul, val_U, val_U, val_U, mul_fin_two]
  simp [add_comm]

theorem U_neg (a : ℚ) : Umat (-a) = (Umat a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← U_add, neg_add_cancel, U_zero])

theorem qsl_T_zpow (n : ℤ) : qsl (ModularGroup.T ^ n) = Umat n := by
  apply Units.ext
  rw [val_qsl, ModularGroup.coe_T_zpow, val_U]
  simp

theorem T_zpow_mem (N : ℕ) (n : ℤ) : ModularGroup.T ^ n ∈ Gamma1 N := by
  simp [ModularGroup.coe_T_zpow]

theorem InvAt.slash_U_int (h : InvAt k (Gamma1 N) f) (n : ℤ) :
    f ∣[k] Umat n = f := by
  rw [← qsl_T_zpow]
  exact h.qsl_slash _ (T_zpow_mem ..)

section V
variable {n : ℕ}

private theorem vpos (hn : 0 < n) : 0 < (n : ℚ) * 1 := by positivity

theorem val_V (hn : 0 < n) : (Vmat n).val = !![(n:ℚ), 0; 0, 1] :=
  val_B (vpos hn) _

theorem det_V (hn : 0 < n) : (Vmat n).det.val = n := by simp [val_V hn]
theorem pos_V (hn : 0 < n) : 0 < (Vmat n).det.val := by rw [det_V hn]; positivity

theorem smul_V (hn : 0 < n) (z : ℍ) :
    ((toReal (Vmat n) • z : ℍ) : ℂ) = n * (z : ℂ) := by
  rw [Vmat, smul_B (vpos hn)]
  simp

theorem slash_V (hn : 0 < n) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] Vmat n) z = f (toReal (Vmat n) • z) * (n : ℂ)^(k - 1) := by
  rw [Vmat, slash_B (vpos hn)]
  simp

end V

section Fricke

theorem val_W (h : 0 < N) : (W N).val = !![(0:ℚ), -1; N, 0] :=
  gl_val (by simpa using h.ne')

theorem det_W (h : 0 < N) : (W N).det.val = N := by simp [val_W h]
theorem pos_W (h : 0 < N) : 0 < (W N).det.val := by rw [det_W h]; positivity

theorem smul_W (h : 0 < N) (z : ℍ) :
    ((toReal (W N) • z : ℍ) : ℂ) = -1 / (N * (z : ℂ)) := by
  rw [coe_smul_of_det_pos (toReal_pos (pos_W h)), num_toReal, denom_toReal, val_W h]
  simp

theorem W_eq (h : 0 < N) : W N = qsl ModularGroup.S * Vmat N := by
  apply Units.ext
  rw [val_W h, Units.val_mul, val_V h, val_qsl, ModularGroup.coe_S, mul_fin_two]
  simp

theorem W_mulV (hN : 0 < N) (hM : 0 < M) : W N * Vmat M = W (N*M) := by
  apply Units.ext
  rw [Units.val_mul, val_W hN, val_V hM, val_W (by positivity), mul_fin_two]
  simp

theorem W_mul_self (h : 0 < N) : W N * W N = Zmat (-N) := by
  apply Units.ext
  rw [Units.val_mul, val_W h, val_Z (neg_ne_zero.mpr (by positivity)), mul_fin_two]
  simp

theorem slash_W_twice (h : 0 < N) (k : ℤ) (f : ℍ → ℂ) :
    (f ∣[k] W N) ∣[k] W N = ((-N : ℂ) ^ (k - 2)) • f := by
  rw [← SlashAction.slash_mul, W_mul_self h, slash_Z (neg_ne_zero.mpr (by positivity)),
    Rat.cast_neg, Rat.cast_natCast]

/-- To exhibit `A = δ B` for `δ : SL` with specified entries, check
determinants of A and B agree, and the product identity. -/
theorem factor_qsl (a b c d : ℤ) {A B : G}
    (h : A.det.val = B.det.val)
    (e : A.val = !![(a:ℚ), b; c, d] * B.val) :
    ∃ δ : SL(2, ℤ), A = qsl δ * B ∧ δ.val = !![a, b; c, d] := by
  change A.val.det = B.val.det at h
  rw [e, Matrix.det_mul] at h
  let m := !![a, b; c, d]
  have em : m.map Int.cast = !![(a:ℚ), b; c, d] := Matrix.eta_fin_two _
  have md : (m.det : ℚ) = 1 := by
    rw [Int.cast_det, em]
    exact mul_right_cancel₀ B.det_ne_zero (h.trans (one_mul _).symm)
  let δ : SL(2, ℤ) := ⟨m, by exact_mod_cast md⟩
  refine ⟨δ, Units.ext ?_, rfl⟩
  rw [Units.val_mul, show (qsl δ).val = _ from em]
  exact e

theorem gamma0_dvd {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : (N : ℤ) ∣ γ 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)

theorem gamma0_ad {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ 0 0 : ZMod N) * γ 1 1 = 1 := by
  have h := congrArg (fun t : ℤ => (t : ZMod N)) γ.property
  rw [Matrix.det_fin_two] at h
  simpa only [Int.cast_sub, Int.cast_mul, Gamma0_mem.mp hγ, mul_zero, sub_zero, Int.cast_one]
    using h

theorem gamma1_of_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (h : (γ 1 1 : ZMod N) = 1) : γ ∈ Gamma1 N := by
  exact (Gamma1_mem ..).mpr ⟨by simpa only [h, mul_one] using gamma0_ad hγ,
    h, Gamma0_mem.mp hγ⟩

theorem det_mul_qsl (A : G) (γ : SL(2, ℤ)) :
    (A * qsl γ).det.val = A.det.val := by
  rw [map_mul, Units.val_mul, qsl_det, mul_one]

theorem W_conj (h : 0 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ δ ∈ Gamma0 N, W N * qsl γ = qsl δ * W N ∧ δ 1 1 = γ 0 0 := by
  obtain ⟨x, hx⟩ := gamma0_dvd hγ
  obtain ⟨δ, e, d⟩ := factor_qsl (γ 1 1) (-x) (-N * γ 0 1) (γ 0 0) (det_mul_qsl (W N) γ) (by
    rw [Units.val_mul, val_W h, val_qsl, mul_fin_two, mul_fin_two, hx]
    push_cast
    apply congr_two <;> ring)
  refine ⟨δ, Gamma0_mem.mpr ?_, e, ?_⟩ <;> rw [d] <;> simp

theorem W_conj1 (h : 0 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    ∃ δ ∈ Gamma1 N, W N * qsl γ = qsl δ * W N := by
  obtain ⟨δ, hδ, e, d⟩ := W_conj h (Gamma1_in_Gamma0 N hγ)
  exact ⟨δ, gamma1_of_gamma0 hδ (by rw [d]; exact ((Gamma1_mem ..).mp hγ).1), e⟩

theorem InvAt.slash_W (hf : InvAt k (Gamma1 N) f) (h : 0 < N) :
    InvAt k (Gamma1 N) (f ∣[k] W N) :=
  hf.slash fun _ => W_conj1 h

/-- Fricke slash on cusp forms at level Γ₁(N). -/
def frickeSlash (N : ℕ) [NeZero N] (k : ℤ) :
    CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm (Gamma1 N) k where
  toFun f := ((of_gamma1 f).slash (W N)).bundle ((invAt f).slash_W (NeZero.pos N))
  map_add' _ _ := DFunLike.coe_injective (SlashAction.add_slash k (W N) _ _)
  map_smul' a f := DFunLike.coe_injective (rat_smul_slash (pos_W (NeZero.pos N)) k f a)

theorem coe_frickeSlash [NeZero N] (f : CuspForm (Gamma1 N) k) :
    ⇑(frickeSlash N k f) = (f : ℍ → ℂ) ∣[k] W N := rfl

theorem slash_W_preimage (h : 0 < N) (k : ℤ) (f : ℍ → ℂ) :
    (((-N : ℂ) ^ (k-2))⁻¹ • (f ∣[k] W N)) ∣[k] W N = f := by
  rw [rat_smul_slash (pos_W h), slash_W_twice h,
    inv_smul_smul₀ (zpow_ne_zero _ (neg_ne_zero.mpr (by exact_mod_cast h.ne' : (N : ℂ) ≠ 0)))]

theorem frickeSlash_surjective (N : ℕ) [NeZero N] (k : ℤ) :
    Function.Surjective (frickeSlash N k) :=
  fun f => ⟨((-N : ℂ) ^ (k-2))⁻¹ • frickeSlash N k f,
    DFunLike.coe_injective (slash_W_preimage (NeZero.pos N) k f)⟩

theorem InvAt.slash_V (hf : InvAt k (Gamma1 N) f) (hN : 0 < N) (hM : 0 < M) :
    InvAt k (Gamma1 (N*M)) (f ∣[k] Vmat M) := by
  rw [← slash_W_preimage hN k f, ← SlashAction.slash_mul, W_mulV hN hM]
  exact (((hf.slash_W hN).smul _).mono (gamma1_le (dvd_mul_right ..))).slash_W
    (Nat.mul_pos hN hM)

end Fricke

end OAI.NumberTheory.Transcendence.MixedTate.Modular

end
end
end

-- OAI.NumberTheory.Transcendence.Exponential.ME.Order
section

/-! # Vanishing on the upper half-plane and at infinity

* `ord z f`: ordinary analytic order.
* `LogQ n f`: polynomial in z with analytic coefficients in q vanishing to
  order ≥ n. In particular `LogQ 0` allows log growth. A periodic function
  of this sort descends holomorphically at q = 0 (with the same order bound).
* `Vanish v n f`: a unified notion at places v of ℍ ∪ {∞}. We work with
  scalar-valued functions. Pieces of an automorphic Wronskian can have log
  growth and need not be periodic.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

/-- Analytic order at an interior point. -/
def ord (z : ℍ) (f : ℍ → ℂ) : ℕ∞ := analyticOrderAt (f ∘ ofComplex) z

section

variable {f g : ℍ → ℂ}

lemma anOn (hf : MDiff f) : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet

lemma an (hf : MDiff f) (z : ℍ) : AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) := anOn hf _ z.im_pos

variable {z : ℍ}

lemma ord_eq_zero (hf : MDiff f) : ord z f = 0 ↔ f z ≠ 0 := by
  rw [ord, (an hf z).analyticOrderAt_eq_zero, Function.comp_apply, ofComplex_apply]

lemma ord_zero (z : ℍ) : ord z 0 = ⊤ := analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)

lemma ord_eq_top (hf : MDiff f) : ord z f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    have he := (anOn hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos (analyticOrderAt_eq_top.mp h)
    funext w
    simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using he w.im_pos
  · rintro rfl
    exact ord_zero z

lemma le_ord_add : min (ord z f) (ord z g) ≤ ord z (f + g) :=
  le_analyticOrderAt_add

lemma ord_add_of_lt (h : ord z f < ord z g) : ord z (f + g) = ord z f :=
  analyticOrderAt_add_eq_left_of_lt h

lemma ord_mul (hf : MDiff f) (hg : MDiff g) :
    ord z (f * g) = ord z f + ord z g :=
  analyticOrderAt_mul (an hf z) (an hg z)

lemma ord_pow (hf : MDiff f) (n : ℕ) : ord z (f ^ n) = n • ord z f :=
  analyticOrderAt_pow (an hf z) n

lemma D_germ (f : ℍ → ℂ) (z : ℍ) :
    D f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] (fun _ => ((2 * π * I))⁻¹) * deriv (f ∘ ofComplex) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [Function.comp_apply, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hw]
  rfl

lemma ord_D (hf : MDiff f) (hz : f z = 0) : ord z (D f) + 1 = ord z f := by
  have h₀ : (f ∘ ofComplex) z = 0 := by rw [Function.comp_apply, ofComplex_apply, hz]
  unfold ord
  rw [analyticOrderAt_congr (D_germ f z),
    analyticOrderAt_mul analyticAt_const (an hf z).deriv,
    analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero two_pi_I_ne_zero), zero_add]
  simpa only [h₀, sub_zero] using (an hf z).analyticOrderAt_deriv_add_one

lemma serre_zero (k : ℂ) : serreDerivative k 0 = 0 := by
  rw [serreDerivative_eq,
    show D 0 = 0 from normalizedDerivOfComplex_const 0]
  ext
  simp

lemma serre_as_add (k : ℂ) (f : ℍ → ℂ) :
    serreDerivative k f = D f + ((fun _ => -(k * 12⁻¹)) * E2) * f := by
  ext
  simp [sub_eq_add_neg]

lemma ord_serre (k : ℂ) (hf : MDiff f) (hz : f z = 0) :
    ord z (serreDerivative k f) + 1 = ord z f := by
  have h := ord_D hf hz
  by_cases htop : ord z (D f) = ⊤
  · have h0 : f = 0 := (ord_eq_top (z := z) hf).mp (by rw [← h, htop]; rfl)
    rw [h0, serre_zero, ord_zero]
    rfl
  rw [serre_as_add, ord_add_of_lt, h]
  rw [ord_mul (mdifferentiable_const.mul E2_mdifferentiable) hf, ← h]
  exact ((ENat.lt_add_one_iff htop).mpr le_rfl).trans_le le_add_self

end

namespace InQ

variable {f f' : ℍ → ℂ} {g g' : ℂ → ℂ}

lemma holo (h : InQ f g) : MDiff f := by
  intro z
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  exact ((h.an (norm_qmap_lt z)).differentiableAt.comp _
    (hasDerivAt_qmap z).differentiableAt).congr_of_eventuallyEq he

lemma const (c : ℂ) : InQ (fun _ => c) (fun _ => c) :=
  ⟨fun _ => analyticAt_const, fun _ => rfl⟩

lemma add (h : InQ f g) (h' : InQ f' g') : InQ (f + f') (g + g') :=
  ⟨fun hq => (h.an hq).add (h'.an hq), fun z => congrArg₂ (· + ·) (h.eq z) (h'.eq z)⟩

lemma mul (h : InQ f g) (h' : InQ f' g') : InQ (f * f') (g * g') :=
  ⟨fun hq => (h.an hq).mul (h'.an hq), fun z => congrArg₂ (· * ·) (h.eq z) (h'.eq z)⟩

lemma pow (h : InQ f g) (n : ℕ) : InQ (f ^ n) (g ^ n) :=
  ⟨fun hq => (h.an hq).pow n, fun z => congrArg (· ^ n) (h.eq z)⟩

end InQ

lemma D_coe : D (UpperHalfPlane.coe) = fun _ => ((2 * Real.pi * Complex.I))⁻¹ := by
  ext z
  have he : (UpperHalfPlane.coe) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq, deriv_id, mul_one]

/-- Generated from disk functions of order ≥ n by addition and
multiplication by z (or, equivalently, by the universal-cover log q). -/
inductive LogQ (n : ℕ) : (ℍ → ℂ) → Prop
| base {f : ℍ → ℂ} {g : ℂ → ℂ} (h : InQ f g) (ho : n ≤ analyticOrderAt g 0) : LogQ n f
| add {f g : ℍ → ℂ} (hf : LogQ n f) (hg : LogQ n g) : LogQ n (f + g)
| logMul {f : ℍ → ℂ} (hf : LogQ n f) : LogQ n ((UpperHalfPlane.coe) * f)

namespace LogQ

variable {f g : ℍ → ℂ} {m n : ℕ}

lemma holo (h : LogQ n f) : MDiff f := by
  induction h with
  | base h _ => exact h.holo
  | add _ _ ih ih' => exact ih.add ih'
  | logMul _ ih => exact mdifferentiable_coe.mul ih

lemma of_le (hmn : m ≤ n) (h : LogQ n f) : LogQ m f := by
  induction h with
  | base h ho => exact .base h (le_trans (by exact_mod_cast hmn) ho)
  | add _ _ ih ih' => exact ih.add ih'
  | logMul _ ih => exact ih.logMul

lemma of_inQ {a : ℂ → ℂ} (h : InQ f a) : LogQ 0 f := .base h (by simp)

lemma const (c : ℂ) : LogQ 0 (fun _ => c) := of_inQ (.const c)

lemma coe : LogQ 0 (UpperHalfPlane.coe) := by
  simpa only [mul_one] using (show LogQ 0 ((UpperHalfPlane.coe) * 1) from (const 1).logMul)

lemma zero : LogQ n 0 :=
  .base (.const 0) (by rw [analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)]; exact le_top)

lemma mul (h : LogQ m f) (h' : LogQ n g) : LogQ (m + n) (f * g) := by
  induction h with
  | base h ho =>
    induction h' with
    | base h' ho' =>
      refine .base (h.mul h') ?_
      rw [analyticOrderAt_mul (h.an (by simp)) (h'.an (by simp)), Nat.cast_add]
      exact add_le_add ho ho'
    | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
    | logMul _ ih => rw [mul_left_comm]; exact ih.logMul
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | logMul _ ih => rw [mul_assoc]; exact ih.logMul

lemma mul' (h : LogQ 0 f) (h' : LogQ n g) : LogQ n (f * g) := by
  simpa only [zero_add] using h.mul h'

lemma diff (h : LogQ n f) : LogQ n (D f) := by
  induction h with
  | @base f a h ho =>
    refine .base h.diff ?_
    change _ ≤ analyticOrderAt (id * deriv a) 0
    have ha := h.an (by simp : ‖(0 : ℂ)‖ < 1)
    rw [analyticOrderAt_mul analyticAt_id ha.deriv, analyticOrderAt_id]
    apply le_trans ho
    by_cases haz : a 0 = 0
    · rw [add_comm, ha.analyticOrderAt_deriv_add_one]
      simp [haz]
    · rw [ha.analyticOrderAt_eq_zero.mpr haz]
      exact zero_le
  | add hf hg ih ih' =>
    rw [normalizedDerivOfComplex_add _ _ hf.holo hg.holo]
    exact ih.add ih'
  | logMul hf ih =>
    rw [normalizedDerivOfComplex_mul _ _ mdifferentiable_coe hf.holo, D_coe]
    exact ((const _).mul' hf).add ih.logMul

lemma serre (k : ℂ) (h : LogQ n f) : LogQ n (serreDerivative k f) := by
  rw [serre_as_add]
  exact h.diff.add (((const _).mul (of_inQ inQ_E2)).mul' h)

open Polynomial

/-- On each fibre we can interpolate a polynomial; its value at 0 remains analytic in q. -/
private lemma fiber (h : LogQ n f) :
    ∃ a : ℂ → ℂ, (∀ {q}, ‖q‖ < 1 → AnalyticAt ℂ a q) ∧ n ≤ analyticOrderAt a 0 ∧
      ∀ q, ∃ p : Polynomial ℂ, p.eval 0 = a q ∧ ∀ z : ℍ, qmap z = q → f z = p.eval (z : ℂ) := by
  induction h with
  | @base f a h ho =>
    refine ⟨a, fun hq => h.an hq, ho, fun q =>
      ⟨C (a q), eval_C, fun z hz => ?_⟩⟩
    rw [h.eq, hz, eval_C]
  | add _ _ ih ih' =>
    obtain ⟨a, ha, hao, hh⟩ := ih
    obtain ⟨b, hb, hbo, hh'⟩ := ih'
    refine ⟨a + b, fun hq => (ha hq).add (hb hq),
      (le_min hao hbo).trans le_analyticOrderAt_add, fun q => ?_⟩
    obtain ⟨p, hp, hpz⟩ := hh q
    obtain ⟨r, hr, hrz⟩ := hh' q
    exact ⟨p + r, by rw [eval_add, hp, hr, Pi.add_apply],
      fun z hz => by rw [eval_add, Pi.add_apply, hpz z hz, hrz z hz]⟩
  | logMul _ ih =>
    obtain ⟨_, _, _, hh⟩ := ih
    refine ⟨fun _ => 0, fun _ => analyticAt_const, ?_, fun q => ?_⟩
    · rw [analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)]
      exact le_top
    · obtain ⟨p, _, hp⟩ := hh q
      exact ⟨X * p, by simp, fun z hz => by rw [Pi.mul_apply, hp z hz, eval_mul, eval_X]⟩

lemma descend (h : LogQ n f) (hp : Function.Periodic (f ∘ ofComplex) 1) :
    ∃ a, InQ f a ∧ n ≤ analyticOrderAt a 0 := by
  have hq : Function.Periodic qmap 1 := by
    intro z
    rw [qmap_apply, qmap_apply, mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  obtain ⟨a, ha, hao, hh⟩ := h.fiber
  refine ⟨a, ⟨fun hq => ha hq, fun z => ?_⟩, hao⟩
  obtain ⟨p, hp0, he⟩ := hh (qmap z)
  suffices p = C (f z) by rw [← hp0, this, eval_C]
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
    (f := fun k : ℕ => (z : ℂ) + k)
    (fun _ _ he => by exact_mod_cast add_left_cancel he)).mono ?_)
  rintro _ ⟨k, rfl⟩
  change p.eval _ = (C _).eval _
  let w : ℍ := ⟨(z : ℂ) + k, by simpa using z.im_pos⟩
  have hw : qmap w = qmap z := by simpa using hq.nat_mul k z
  change p.eval (w : ℂ) = _
  rw [eval_C, ← he w hw]
  have hpe : (f ∘ ofComplex) w = (f ∘ ofComplex) z := by
    simpa only [mul_one] using hp.nat_mul k z
  simpa only [Function.comp_apply, ofComplex_apply] using hpe

end LogQ

/-- Vanishing of holomorphic functions. `none` stands for the cusp. -/
def Vanish (v : Option ℍ) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  match v with
  | none => LogQ n f
  | some z => MDiff f ∧ n ≤ ord z f

namespace Vanish

variable {v : Option ℍ} {m n : ℕ} {f g : ℍ → ℂ}

lemma of_le (hmn : m ≤ n) (h : Vanish v n f) : Vanish v m f := by
  cases v with
  | none => exact LogQ.of_le hmn h
  | some _ => exact ⟨h.1, le_trans (by exact_mod_cast hmn) h.2⟩

lemma of_log (v : Option ℍ) (h : LogQ 0 f) : Vanish v 0 f := by
  cases v
  · exact h
  · exact ⟨h.holo, by simp⟩

lemma const (c : ℂ) : Vanish v 0 (fun _ => c) := of_log _ (.const _)

lemma zero : Vanish v n 0 := by
  cases v
  · exact LogQ.zero
  · exact ⟨mdifferentiable_const, by rw [ord_zero]; exact le_top⟩

lemma add (h : Vanish v n f) (h' : Vanish v n g) : Vanish v n (f + g) := by
  cases v
  · exact LogQ.add h h'
  · exact ⟨h.1.add h'.1, (le_min h.2 h'.2).trans le_ord_add⟩

lemma mul (h : Vanish v m f) (h' : Vanish v n g) : Vanish v (m + n) (f * g) := by
  cases v
  · exact LogQ.mul h h'
  · refine ⟨h.1.mul h'.1, ?_⟩
    rw [ord_mul h.1 h'.1, Nat.cast_add]
    exact add_le_add h.2 h'.2

lemma smul (c : ℂ) (h : Vanish v n f) : Vanish v n (c • f) := by
  simpa only [zero_add] using! (const c).mul h

lemma pow (h : Vanish v n f) (k : ℕ) : Vanish v (n * k) (f ^ k) := by
  induction k with
  | zero => rw [mul_zero, pow_zero]; exact const 1
  | succ k ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul h

lemma serre (k : ℂ) (h : Vanish v n f) : Vanish v (n - 1) (serreDerivative k f) := by
  cases v with
  | none => exact LogQ.of_le (Nat.sub_le ..) (LogQ.serre k h)
  | some z =>
    refine ⟨serreDerivative_mdifferentiable _ h.1, ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      have hpos : 0 < ord z f := lt_of_lt_of_le (by simp) h.2
      have h0 : f z = 0 := by
        by_contra he
        exact hpos.ne' ((ord_eq_zero h.1).mpr he)
      have hh := h.2
      rw [← ord_serre k h.1 h0, Nat.cast_add, Nat.cast_one] at hh
      exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hh

variable {α : Type*}

lemma sum (s : Finset α) (F : α → ℍ → ℂ) (h : ∀ i, Vanish v n (F i)) :
    Vanish v n (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (v := v) (n := n))
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma prod (s : Finset α) (F : α → ℍ → ℂ) (N : α → ℕ)
    (h : ∀ i, Vanish v (N i) (F i)) :
    Vanish v (∑ i ∈ s, N i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact const 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma det [DecidableEq α] [Fintype α] (M : Matrix α α (ℍ → ℂ)) (N : α → ℕ)
    (h : ∀ i j, Vanish v (N j) (M i j)) :
    Vanish v (∑ j, N j) M.det := by
  rw [Matrix.det_apply']
  refine sum _ _ fun σ => ?_
  have hp := prod Finset.univ (fun j => M (σ j) j) N (fun j => h _ j)
  let a : ℤ := (Equiv.Perm.sign σ : ℤ)
  have ha : Vanish v 0 (a : ℍ → ℂ) := by
    simpa only [Pi.intCast_def] using (const (v := v) (a : ℂ))
  simpa only [zero_add] using ha.mul hp

end Vanish

section LevelOne

lemma periodic_one {f : ℍ → ℂ} {k : ℤ} (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    Function.Periodic (f ∘ ofComplex) 1 := by
  let F : SlashInvariantForm 𝒮ℒ k := ⟨f, fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ⟩
  simpa only [ofReal_one] using!
    SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL

def ofBounded (f : ℍ → ℂ) {k : ℤ} (hf : MDiff f) (hb : IsBoundedAtImInfty f)
    (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ
  holo' := hf
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ => by rwa [hs]

def ofLogQ (f : ℍ → ℂ) {k : ℤ} (h : LogQ 0 f)
    (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : ModularForm 𝒮ℒ k :=
  ofBounded f h.holo
    (by
      obtain ⟨_, ha, _⟩ := h.descend (periodic_one hs)
      exact ha.tendsto.isBigO_one ℝ)
    hs

lemma InQ.an_zero {f : ℍ → ℂ} {g : ℂ → ℂ} (h : InQ f g) :
    AnalyticAt ℂ g 0 := h.an (by simp)

lemma InQ.unique {f : ℍ → ℂ} {g g' : ℂ → ℂ}
    (h : InQ f g) (h' : InQ f g') : g =ᶠ[𝓝 0] g' := by
  apply (h.an_zero.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    h'.an_zero.continuousAt).mp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hq'
  obtain ⟨z, rfl⟩ := exists_qmap (mem_ball_zero_iff.mp hq') hq
  rw [← h.eq, ← h'.eq]

lemma inQ_cuspFunction {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    InQ F (cuspFunction 1 F) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL
  exact
    { an := fun hq =>
        (differentiableOn_cuspFunction_ball one_pos hp
            (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F)).analyticOnNhd
          Metric.isOpen_ball _ (mem_ball_zero_iff.mpr hq)
      eq := fun z => (eq_cuspFunction z one_ne_zero hp).symm }

lemma order_le {k : ℤ} (F : ModularForm 𝒮ℒ k) (hne : F ≠ 0)
    {n : ℕ} (h : LogQ n F) : n ≤ k.toNat / 12 := by
  obtain ⟨a, ha, hao⟩ := h.descend (periodic_one (modular_slash F))
  have hc := inQ_cuspFunction F
  rw [analyticOrderAt_congr (ha.unique hc),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hc.an_zero] at hao
  have ho : n ≤ (qExpansion 1 F).order := by
    refine PowerSeries.le_order _ _ fun i hi => ?_
    rw [qExpansion_coeff, hao i (by exact_mod_cast hi), mul_zero]
  by_contra! hn
  exact hne (sturm_bound_levelOne (lt_of_lt_of_le (by exact_mod_cast hn) ho))

end LevelOne

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular

end
end
end

-- OAI.NumberTheory.Transcendence.Exponential.ME.QOver
section

/-! # q-expansions over a subring

`QOver R f` means f (not necessarily modular) on ℍ admits a convergent
level-one q-expansion over R. For modular forms we give both directions
relating this to Mathlib's q-expansion. We also show the discriminant
has integer coefficients, by elementary congruences in its formula
in terms of E₄ and E₆.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

/-- Admitting a q-expansion over R. -/
def QOver (R : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, (∀ n, a n ∈ R) ∧
    ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)

namespace QOver

variable {R : Subring ℂ} {f g : ℍ → ℂ}

lemma iff_coeff {w : ℤ} (F : ModularForm 𝒮ℒ w) :
    QOver R F ↔ ∀ n, (qExpansion 1 F).coeff n ∈ R := by
  constructor
  · rintro ⟨a, ha, h⟩ n
    rw [← ModularFormClass.qExpansion_coeff_unique (f := F)
      one_pos one_mem_strictPeriods_SL h]
    exact ha _
  · exact fun h => ⟨_, h, sum_modular F⟩

lemma log (hf : QOver R f) : LogQ 0 f := by
  obtain ⟨_, _, h⟩ := hf
  exact LogQ.of_inQ (inQ_ofHasSum h)

private lemma const_sum (c : ℂ) (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then c else 0) * qmap z ^ n) c := by
  simpa using hasSum_single (f := fun n : ℕ => (if n = 0 then c else 0) * qmap z ^ n)
    0 (by simp +contextual)

lemma const {c : ℂ} (hc : c ∈ R) : QOver R (fun _ => c) :=
  ⟨_, (fun _ => by split; exact hc; exact R.zero_mem), const_sum c⟩

lemma add (hf : QOver R f) (hg : QOver R g) : QOver R (f + g) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  refine ⟨fun n => a n + b n, (fun n => R.add_mem (ha n) (hb n)), fun z => ?_⟩
  simp_rw [add_mul]
  exact (h z).add (h' z)

lemma mul (hf : QOver R f) (hg : QOver R g) : QOver R (f * g) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  refine ⟨fun n => ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2,
    (fun _ => R.sum_mem fun _ _ => R.mul_mem (ha _) (hb _)), fun z => ?_⟩
  have hs := (h z).summable.norm
  have hs' := (h' z).summable.norm
  rw [Pi.mul_apply, ← (h z).tsum_eq, ← (h' z).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs']
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs').of_norm.hasSum.congr_fun
    (fun n => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

lemma smul {c : ℂ} (hc : c ∈ R) (hf : QOver R f) : QOver R (c • f) :=
  (const hc).mul hf

lemma sub (hf : QOver R f) (hg : QOver R g) : QOver R (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ]
  exact hf.add (hg.smul (R.neg_mem R.one_mem))

lemma pow (hf : QOver R f) (n : ℕ) : QOver R (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const R.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ) (h : ∀ i, QOver R (f i)) :
    QOver R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const R.zero_mem
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable (R)

lemma eisen2 : QOver R E2 := ⟨_, (fun _ => intCast_mem R _), sum_E2⟩
lemma eisen4 : QOver R E₄ := ⟨_, (fun _ => intCast_mem R _), sum_E4⟩
lemma eisen6 : QOver R E₆ := ⟨_, (fun _ => intCast_mem R _), sum_E6⟩

open ArithmeticFunction

private lemma sum_sigma (p : ℕ) (c : ℤ) (hc : c ≠ 0) (z : ℍ) (E : ℂ)
    (h : HasSum (fun n => (eisCoeff p c n : ℂ) * qmap z ^ n) E) :
    HasSum (fun n => (sigma p n : ℂ) * qmap z ^ n) ((E - 1) / c) := by
  refine ((h.sub (const_sum 1 z)).div_const (c : ℂ)).congr_fun fun n => ?_
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  by_cases hn : n = 0
  · simp [hn, eisCoeff]
  · simp [hn, eisCoeff, mul_assoc, hc']

private lemma sigma_div (n : ℕ) : 12 ∣ 5 * sigma 3 n + 7 * sigma 5 n := by
  rw [sigma_apply, sigma_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => Nat.modEq_zero_iff_dvd.mp ?_
  have h := (Nat.mod_modEq d 12).symm
  refine (((h.pow 3).mul_left 5).add ((h.pow 5).mul_left 7)).trans ?_
  exact (by decide : ∀ i : Fin 12, 5 * (i : ℕ)^3 + 7 * (i : ℕ)^5 ≡ 0 [MOD 12])
    ⟨d % 12, Nat.mod_lt _ (by decide)⟩

/-- The normalized discriminant has integral q-expansion. -/
lemma discr : QOver R discriminant := by
  let a (z : ℍ) := (E₄ z - 1) / 240
  let b (z : ℍ) := (E₆ z - 1) / (-504)
  let c (z : ℍ) := (5 * a z + 7 * b z) / 12
  have ha (z : ℍ) : HasSum (fun n => (sigma 3 n : ℂ) * qmap z ^ n) (a z) := by
    simpa using sum_sigma _ _ (by decide : (240 : ℤ) ≠ 0) z _ (sum_E4 z)
  have hb (z : ℍ) : HasSum (fun n => (sigma 5 n : ℂ) * qmap z ^ n) (b z) := by
    simpa using sum_sigma _ _ (by decide : (-504 : ℤ) ≠ 0) z _ (sum_E6 z)

  have hqa : QOver R a := ⟨_, (fun _ => natCast_mem _ _), ha⟩
  have hqb : QOver R b := ⟨_, (fun _ => natCast_mem _ _), hb⟩
  have hqc : QOver R c := by
    choose k hk using sigma_div
    refine ⟨fun n => k n, (fun _ => natCast_mem _ _), fun z => ?_⟩
    refine ((((ha z).mul_left 5).add ((hb z).mul_left 7)).div_const 12).congr_fun fun n => ?_
    have h : 5 * (sigma 3 n : ℂ) + 7 * (sigma 5 n : ℂ) = 12 * k n := by exact_mod_cast hk n
    simp only [← mul_assoc, ← add_mul, h]
    ring
  have he : discriminant =
      c + (100 : ℂ) • a ^ 2 + (8000 : ℂ) • a ^ 3 - (147 : ℂ) • b ^ 2 := by
    ext z
    simp only [discriminant_eq_E₄_cube_sub_E₆_sq, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.pow_apply, smul_eq_mul, c, a, b]
    ring
  rw [he]
  refine ((hqc.add ((hqa.pow 2).smul ?_)).add ((hqa.pow 3).smul ?_)).sub
    ((hqb.pow 2).smul ?_)
  all_goals exact ofNat_mem _ _

end QOver
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular

end
end
end

-- OAI.NumberTheory.Transcendence.Exponential.ME.Level
section

/-! # Level one forms with coefficients in a subring

Give the structure theorem over any subring R of ℂ: if the q-expansion
has coefficients in R, the form is a linear combination over R of
monomials in E₄, E₆ (exponent 0 or 1), and the discriminant.
Use Mathlib's level-one theory, and integrality of Δ from QOver.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

/-- Linear combination of monomials of weight w. -/
inductive LevelPoly (R : Subring ℂ) (w : ℤ) : (ℍ → ℂ) → Prop
| zero : LevelPoly R w 0
| add {f g : ℍ → ℂ} (hf : LevelPoly R w f) (hg : LevelPoly R w g) :
    LevelPoly R w (f + g)
| term (a b c : ℕ) (hb : b ≤ 1) (hw : w = 4 * a + 6 * b + 12 * c)
    (t : ℂ) (ht : t ∈ R) : LevelPoly R w
      (fun z => t * E₄ z ^ a * E₆ z ^ b * discriminant z ^ c)

variable {R : Subring ℂ} {w : ℤ}

lemma LevelPoly.raise {f : ℍ → ℂ} (hf : LevelPoly R (w - 12) f) :
    LevelPoly R w (discriminant * f) := by
  induction hf with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
  | term a b c hb hw t ht =>
    convert LevelPoly.term (w := w) a b (c+1) hb (by omega) t ht using 1
    ext
    simp only [Pi.mul_apply, pow_succ]
    ring

open PowerSeries

private lemma divide (a b : PowerSeries ℂ)
    (h0 : a.coeff 0 = 0) (h1 : a.coeff 1 = 1)
    (ha : ∀ n, a.coeff n ∈ R) (hab : ∀ n, (a*b).coeff n ∈ R)
    (n : ℕ) : b.coeff n ∈ R := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hm : (1, n) ∈ Finset.antidiagonal (1+n) := Finset.mem_antidiagonal.mpr rfl
    specialize hab (1+n)
    rw [coeff_mul, ← Finset.sum_erase_add _ _ hm] at hab
    dsimp only at hab
    rw [h1, one_mul] at hab
    have hh {x y : ℂ} (h : x + y ∈ R) (hx : x ∈ R) : y ∈ R := by simpa using R.sub_mem h hx
    apply hh hab
    refine R.sum_mem ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨hne, he⟩ := Finset.mem_erase.mp hij
    have : i + j = 1 + n := Finset.mem_antidiagonal.mp he
    cases i with
    | zero => simp only [h0, zero_mul]; exact R.zero_mem
    | succ i =>
      simp only [Ne, Prod.mk.injEq] at hne
      exact R.mul_mem (ha _) (ih j (by omega))

private lemma divide_delta (F : ModularForm 𝒮ℒ w)
    (h0 : (qExpansion 1 F).coeff 0 = 0) (hF : QOver R F) :
    QOver R (CuspForm.discriminantEquiv (toCuspForm F h0)) := by
  rw [QOver.iff_coeff]
  rw [QOver.iff_coeff, qExpansion_eq_qExpansion_discriminant_mul F h0] at hF
  refine divide _ _ (CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL) discriminant_qExpansion_coeff_one ?_ hF
  exact (QOver.iff_coeff (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).mp (QOver.discr R)

private lemma decompose_weight (F : ModularForm 𝒮ℒ w) (hF : F ≠ 0) :
    ∃ a b : ℕ, b ≤ 1 ∧ w = a * 4 + b * 6 := by
  have hw : 0 ≤ w := by
    by_contra! hw
    exact hF (rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero hw) F)
  have hne : w ≠ 2 := by
    rintro rfl
    exact hF (rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero F)
  rcases Int.even_or_odd w with ⟨u, hu⟩|ho
  · by_cases h : w % 4 = 0
    · exact ⟨(w/4).toNat, 0, by omega⟩
    · exact ⟨((w-6)/4).toNat, 1, by omega⟩
  · exact (hF (levelOne_odd_weight_eq_zero ho F)).elim

private lemma lead_form (a b : ℕ) (hb : b ≤ 1) (hw : w = a * 4 + b * 6)
    (t : ℂ) (ht : t ∈ R) :
    ∃ G : ModularForm 𝒮ℒ w, LevelPoly R w G ∧ QOver R G ∧ (qExpansion 1 G).coeff 0 = t := by
  subst w
  refine ⟨t • ((E₄.pow a).mul (E₆.pow b)), ?_, ?_, ?_⟩
  · rw [FunLike.coe_smul, coe_mul, coe_pow, coe_pow]
    convert LevelPoly.term (w := a * 4 + b * 6) a b 0 hb (by omega) t ht using 1
    ext z
    change t * (E₄ z ^ a * E₆ z ^ b) = _
    ring
  · rw [FunLike.coe_smul, coe_mul, coe_pow, coe_pow]
    exact (((QOver.eisen4 R).pow a).mul ((QOver.eisen6 R).pow b)).smul ht
  · rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
      ← coeff_zero_eq_constantCoeff, qexp_E4, qexp_E6]
    simp [eisCoeff]

theorem level_poly (F : ModularForm 𝒮ℒ w) (hF : QOver R F) : LevelPoly R w F := by
  induction hn : (w + 1).toNat using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases h : F = 0
    · rw [h]; exact .zero
    obtain ⟨a, b, hb, hw⟩ := decompose_weight F h
    obtain ⟨G, hPG, hG, hg⟩ := lead_form a b hb hw _ ((QOver.iff_coeff F).mp hF 0)
    have hz : (qExpansion 1 ⇑(F - G)).coeff 0 = 0 := by
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        map_sub, hg, sub_self]
    have hdiv := divide_delta (F - G) hz (hF.sub hG)
    have hd := ih (w - 12 + 1).toNat (by omega) _ hdiv rfl
    have hp : LevelPoly R w (⇑F - ⇑G) := by
      change LevelPoly R w ⇑(toCuspForm (F - G) hz)
      rw [← discriminant_mul_discriminantEquiv]
      exact hd.raise
    simpa using hp.add hPG

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular

end
end
end
