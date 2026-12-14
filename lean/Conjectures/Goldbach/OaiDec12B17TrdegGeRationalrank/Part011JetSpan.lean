import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part022Barrier
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nilpotent.Exp

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.RingTheory.TruncatedJet
section

/-!
# Truncated jets over a commutative ring

The ring of multivariate Taylor polynomials modulo order r + 1 has
coefficient, evaluation and truncation maps. The construction generalizes
the complex jet algebra used for mixed Tate periods to arbitrary coefficient
rings.
-/

noncomputable section

open OAI.NumberTheory.Transcendence

namespace OAI.RingTheory

/-- Taylor polynomials modulo order `r+1` in variables indexed by `ι`. -/
def Jet (ι : Type*) (r : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1))

namespace Jet

variable {ι κ : Type*} {r s : ℕ}
variable {R S : Type*} [CommRing R] [CommRing S]

section Instances
variable {A : Type*} [CommSemiring A] [Algebra A R]

/-- Wrapper keeps the scalar action recognizable as an endofunction on jets,
and the wrapper itself doesn't mention the scalar ring (e.g., when
restricting scalars). -/
def wrapEndo (f : (MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1))) → (MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1)))) : Jet ι r R → Jet ι r R := f

instance : SMul A (Jet ι r R) :=
  ⟨fun a => wrapEndo (a • ·)⟩

/-- Shared constant-embedding function for the instances. -/
def embed (x : R) : Jet ι r R :=
  algebraMap R (MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1))) x

instance : CommRing (Jet ι r R) :=
  { (inferInstanceAs (CommRing (MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1)))) : CommRing (Jet ι r R)) with
    nsmul := (· • ·)
    zsmul := (· • ·)
    natCast := fun n => embed (n : R)
    intCast := fun n => embed (n : R) }

instance : Algebra A (Jet ι r R) :=
  { (inferInstanceAs (Algebra A (MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1)))) : Algebra A (Jet ι r R)) with
    toSMul := inferInstance
    algebraMap :=
      { (algebraMap A (MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1))) : A →+* Jet ι r R) with
        toFun := fun a => embed (algebraMap A R a) } }

instance {B : Type*} [CommSemiring B] [Algebra A B] [Algebra B R] [IsScalarTower A B R] :
    IsScalarTower A B (Jet ι r R) :=
  inferInstanceAs (IsScalarTower A B (MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1))))

end Instances

/-! ## Constructors and coefficients -/

def mk (r : ℕ) : MvPolynomial ι R →ₐ[R] Jet ι r R :=
  Ideal.Quotient.mkₐ R _

def X (r : ℕ) (i : ι) : Jet ι r R :=
  mk r (MvPolynomial.X i)

theorem mk_surjective (r : ℕ) : Function.Surjective (mk (ι := ι) (R := R) r) :=
  Ideal.Quotient.mkₐ_surjective _ _

@[simp] theorem mk_X (i : ι) : mk r (MvPolynomial.X i) = (X r i : Jet ι r R) := rfl

@[simp] theorem mk_C (c : R) :
    mk r (MvPolynomial.C c) = algebraMap R (Jet ι r R) c :=
  (mk _).commutes _

theorem mk_eq_zero {p : MvPolynomial ι R} :
    mk r p = 0 ↔ ∀ d : ι →₀ ℕ, d.degree ≤ r → p.coeff d = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
  simp only [MvPolynomial.mem_pow_idealOfVars_iff', Nat.lt_succ_iff]

theorem idealOfVars_pow_le_ker_lcoeff {d : ι →₀ ℕ} (hd : d.degree ≤ r) :
    ((MvPolynomial.idealOfVars ι R ^ (r + 1)).restrictScalars R) ≤
      (MvPolynomial.lcoeff R d).ker := by
  intro p hp
  exact LinearMap.mem_ker.mpr
    ((MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp d (Nat.lt_succ_iff.mpr hd))

def coeff (d : ι →₀ ℕ) : Jet ι r R →ₗ[R] R :=
  if hd : d.degree ≤ r then
    ((MvPolynomial.idealOfVars ι R ^ (r + 1)).restrictScalars R).liftQ (MvPolynomial.lcoeff R d)
      (idealOfVars_pow_le_ker_lcoeff hd)
  else 0

theorem coeff_mk {d : ι →₀ ℕ} (hd : d.degree ≤ r) (p : MvPolynomial ι R) :
    coeff d (mk r p) = p.coeff d := by
  unfold coeff
  erw [dite_eq_left hd]
  rfl

theorem coeff_eq_zero {d : ι →₀ ℕ} (hd : ¬d.degree ≤ r) (z : Jet ι r R) :
    coeff d z = 0 := by
  unfold coeff
  erw [dite_eq_right hd]
  rfl

theorem ext {x y : Jet ι r R}
    (h : ∀ d : ι →₀ ℕ, d.degree ≤ r → coeff d x = coeff d y) : x = y := by
  obtain ⟨p,rfl⟩ := mk_surjective r x
  obtain ⟨q,rfl⟩ := mk_surjective r y
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]
  intro d hd
  simpa [coeff_mk hd, sub_eq_zero] using h d hd

def constant : Jet ι r R →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval 0) (by
    intro p hp
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_zero]
    exact (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp 0 (by simp))

@[simp] theorem constant_mk (p : MvPolynomial ι R) :
    constant (mk r p) = MvPolynomial.constantCoeff p := by
  change MvPolynomial.aeval 0 p = _
  simp

@[simp] theorem constant_X (i : ι) :
    constant (X r i : Jet ι r R) = 0 := by simp [X, -mk_X]

@[simp] theorem coeff_zero (z : Jet ι r R) :
    coeff 0 z = constant z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [coeff_mk (by simp), constant_mk]; rfl

instance [Nontrivial R] : Nontrivial (Jet ι r R) := constant.toRingHom.domain_nontrivial

theorem coeff_mul [DecidableEq ι] {d : ι →₀ ℕ} (hd : d.degree ≤ r) (z w : Jet ι r R) :
    coeff d (z*w) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeff p.1 z * coeff p.2 w := by
  obtain ⟨f,rfl⟩ := mk_surjective r z
  obtain ⟨g,rfl⟩ := mk_surjective r w
  rw [← map_mul, coeff_mk hd]
  refine (MvPolynomial.coeff_mul f g d).trans ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add] at hd
  rw [coeff_mk (by omega), coeff_mk (by omega)]

theorem mk_eq_aeval : mk r = MvPolynomial.aeval (X (ι := ι) (R := R) r) := by
  ext; simp

theorem hom_ext {A : Type*} [CommRing A] [Algebra R A]
    {f g : Jet ι r R →ₐ[R] A}
    (h : ∀ i, f (X r i) = g (X r i)) : f = g := by
  have : f.comp (mk r) = g.comp (mk r) := by ext i; exact h i
  apply DFunLike.ext
  intro x
  obtain ⟨p,rfl⟩ := mk_surjective r x
  exact DFunLike.congr_fun this p

theorem constant_zero_injective : Function.Injective (constant (ι := ι) (R := R) (r := 0)) := by
  intro x y h
  apply Jet.ext; intro d hd
  rwa [d.degree_eq_zero_iff.mp (by omega), coeff_zero, coeff_zero]

/-! ## Nilpotence -/

theorem ker_constant_pow :
    RingHom.ker (constant (ι := ι) (R := R) (r := r)) ^ (r+1) = ⊥ := by
  have h : RingHom.ker constant ≤ (MvPolynomial.idealOfVars ι R).map (mk r) := by
    intro z hz
    obtain ⟨p,rfl⟩ := mk_surjective r z
    rw [RingHom.mem_ker, constant_mk] at hz
    apply Ideal.mem_map_of_mem
    rw [← pow_one (MvPolynomial.idealOfVars ι R), MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    rw [(d.degree_eq_zero_iff).mp (by omega)]
    exact hz
  refine bot_unique ((Ideal.pow_right_mono h _).trans ?_)
  rw [← Ideal.map_pow, le_bot_iff, Ideal.map_eq_bot_iff_le_ker]
  exact fun p hp => RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hp)

theorem pow_eq_zero {z : Jet ι r R} (hz : constant z = 0) : z^(r+1) = 0 := by
  have h : z ∈ RingHom.ker constant := hz
  simpa [ker_constant_pow] using Ideal.pow_mem_pow h (r+1)

theorem isNilpotent {z : Jet ι r R} (hz : constant z = 0) : IsNilpotent z :=
  ⟨_, pow_eq_zero hz⟩

instance : IsLocalHom (constant (ι := ι) (R := R) (r := r)) := by
  constructor
  intro z h
  have hnil : IsNilpotent (z - algebraMap R _ (constant z)) := isNilpotent (by simp)
  have := hnil.isUnit_add_right_of_commute (h.map (algebraMap R _)) (Commute.all _ _)
  rwa [sub_add_cancel] at this

theorem isUnit_iff {z : Jet ι r R} : IsUnit z ↔ IsUnit (constant z) :=
  (isUnit_map_iff constant _).symm

/-! ## Evaluation, substitution and truncation -/

def eval {A : Type*} [CommRing A] [Algebra R A] {I : Ideal A}
    (hI : I ^ (r+1) = ⊥) (x : ι → A) (hx : ∀ i, x i ∈ I) :
    Jet ι r R →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x) (by
    have h : (MvPolynomial.idealOfVars ι R).map (MvPolynomial.aeval x) ≤ I :=
      Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i => by
        change MvPolynomial.aeval x (MvPolynomial.X i) ∈ I
        simpa using hx i
    have := Ideal.pow_right_mono h (r+1)
    rw [hI, ← Ideal.map_pow, le_bot_iff, Ideal.map_eq_bot_iff_le_ker] at this
    exact fun _ hp => this hp)

@[simp] theorem eval_mk {A : Type*} [CommRing A] [Algebra R A] {I : Ideal A}
    (hI : I ^ (r+1) = ⊥) (x : ι → A) (hx : ∀ i, x i ∈ I) (p : MvPolynomial ι R) :
    eval hI x hx (mk r p) = MvPolynomial.aeval x p := rfl

def subst (x : ι → Jet κ r R) (hx : ∀ i, constant (x i) = 0) :
    Jet ι r R →ₐ[R] Jet κ r R :=
  eval ker_constant_pow x hx

@[simp] theorem subst_mk (x : ι → Jet κ r R) (hx) (p : MvPolynomial ι R) :
    subst x hx (mk r p) = MvPolynomial.aeval x p :=
  eval_mk _ _ _ _

@[simp] theorem subst_X (x : ι → Jet κ r R) (hx) (i : ι) :
    subst x hx (X r i) = x i := by rw [← mk_X, subst_mk, MvPolynomial.aeval_X]

def rename (f : ι → κ) : Jet ι r R →ₐ[R] Jet κ r R :=
  subst (fun i => X r (f i)) fun _ => constant_X _

@[simp] theorem rename_X (f : ι → κ) (i : ι) :
    rename f (X r i) = (X r (f i) : Jet κ r R) := subst_X ..

def trunc {s : ℕ} (h : s ≤ r) : Jet ι r R →ₐ[R] Jet ι s R :=
  Ideal.Quotient.liftₐ _ (mk s) fun _ hp => mk_eq_zero.mpr fun d hd =>
    (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp d (Nat.lt_succ_iff.mpr (hd.trans h))

@[simp] theorem trunc_mk {s : ℕ} (h : s ≤ r) (p : MvPolynomial ι R) :
    trunc h (mk r p) = mk s p := rfl

@[simp] theorem trunc_X (h : s ≤ r) (i : ι) : trunc h (X r i) = (X s i : Jet ι s R) := rfl

theorem coeff_trunc (h : s ≤ r) {d : ι →₀ ℕ} (hd : d.degree ≤ s) (z : Jet ι r R) :
    coeff d (trunc h z) = coeff d z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [trunc_mk, coeff_mk hd, coeff_mk (hd.trans h)]

@[simp] theorem constant_trunc (h : s ≤ r) (z : Jet ι r R) : constant (trunc h z) = constant z := by
  rw [← coeff_zero, ← coeff_zero z, coeff_trunc h (by simp)]

@[simp] theorem trunc_refl (z : Jet ι r R) : trunc le_rfl z = z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  exact trunc_mk le_rfl p

theorem trunc_trunc {t : ℕ} (h₁ : t ≤ s) (h₂ : s ≤ r) (z : Jet ι r R) :
    trunc h₁ (trunc h₂ z) = trunc (h₁.trans h₂) z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [trunc_mk, trunc_mk, trunc_mk]

section
variable (x : ι → Jet κ r R) (hx : ∀ i, constant (x i) = 0)

@[simp] theorem constant_subst (z : Jet ι r R) :
    constant (subst x hx z) = constant z := by
  have : constant.comp (subst x hx) = constant := hom_ext (by simp [hx])
  exact DFunLike.congr_fun this z

theorem trunc_subst (h : s ≤ r) (z : Jet ι r R) :
    trunc h (subst x hx z) =
      subst (fun i => trunc h (x i)) (fun i => by simp [hx]) (trunc h z) := by
  let S := subst (fun i => trunc h (x i)) (fun i => by simp [hx])
  have : (trunc h).comp (subst x hx) = S.comp (trunc h) :=
    hom_ext (by simp [S])
  exact DFunLike.congr_fun this z

end

@[simp] theorem constant_rename (f : ι → κ) (z : Jet ι r R) :
    constant (rename f z) = constant z :=
  constant_subst ..

@[simp] theorem rename_mk (f : ι → κ) (p : MvPolynomial ι R) :
    rename f (mk r p) = mk r (MvPolynomial.rename f p) := by
  have : (rename f).comp (mk r) =
      (mk r).comp (MvPolynomial.rename (R := R) f) := by
    ext; simp
  exact DFunLike.congr_fun this p

theorem trunc_rename (h : s ≤ r) (f : ι → κ) (z : Jet ι r R) :
    trunc h (rename f z) = rename f (trunc h z) :=
  trunc_subst _ _ h z

/-! ## Coefficient vectors and representatives -/

open PolyAction

def vec : Jet ι r R →ₗ[R] (Mon ι r → R) := LinearMap.pi fun d => coeff d.val

theorem vec_apply (z : Jet ι r R) (d : Mon ι r) :
    vec z d = coeff d.val z := rfl

theorem vec_injective : Function.Injective (vec (ι := ι) (r := r) (R := R)) :=
  fun _ _ h => ext fun d hd => congrFun h ⟨d,hd⟩

theorem vec_mk (p : MvPolynomial ι R) :
    vec (mk r p) = coeffVec r p :=
  funext fun d => coeff_mk d.le p

section
variable [Finite ι]

@[simp] theorem vec_mk_fromCoeffs (c : Mon ι r → R) :
    vec (mk r (fromCoeffs c)) = c := by
  rw [vec_mk, coeffVec_fromCoeffs]

def repr : Jet ι r R →ₗ[R] MvPolynomial ι R :=
  fromCoeffs.comp vec

@[simp] theorem mk_repr (z : Jet ι r R) :
    mk r (repr z) = z :=
  vec_injective (vec_mk_fromCoeffs _)

theorem repr_mk {p : MvPolynomial ι R} (h : p.totalDegree ≤ r) :
    repr (mk r p) = p := by
  simp only [repr, LinearMap.comp_apply, vec_mk, fromCoeffs_coeffVec h]

theorem totalDegree_repr (z : Jet ι r R) : (repr z).totalDegree ≤ r :=
  totalDegree_fromCoeffs _

@[simp] theorem coeff_repr (z : Jet ι r R) (d : ι →₀ ℕ) :
    (repr z).coeff d = coeff d z := by
  by_cases hd : d.degree ≤ r
  · rw [← coeff_mk hd, mk_repr]
  · rw [coeff_eq_zero hd]
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      (lt_of_le_of_lt (totalDegree_repr z) (lt_of_not_ge hd))

@[simp] theorem mk_fromCoeffs_vec (z : Jet ι r R) :
    mk r (fromCoeffs (vec z)) = z :=
  mk_repr _

theorem vec_bijective : Function.Bijective (vec (ι := ι) (r := r) (R := R)) :=
  ⟨vec_injective, fun c => ⟨_, vec_mk_fromCoeffs c⟩⟩

def linearEquiv : Jet ι r R ≃ₗ[R] (Mon ι r → R) where
  __ := vec
  invFun c := mk r (fromCoeffs c)
  left_inv := mk_fromCoeffs_vec
  right_inv := vec_mk_fromCoeffs

theorem linearEquiv_apply (z : Jet ι r R) : linearEquiv z = vec z := rfl

theorem linearEquiv_symm_apply (c : Mon ι r → R) :
    linearEquiv.symm c = mk r (fromCoeffs c) := rfl

instance : Module.Finite R (Jet ι r R) :=
  Module.Finite.equiv linearEquiv.symm

end

/-! ## Functoriality in coefficients -/

variable (f : R →+* S)

def map : Jet ι r R →+* Jet ι r S :=
  Ideal.Quotient.lift _ ((mk r).toRingHom.comp (MvPolynomial.map f)) (by
    intro p hp
    refine mk_eq_zero.mpr fun d hd => ?_
    have hcoeff := (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp d (Nat.lt_succ_iff.mpr hd)
    exact (MvPolynomial.coeff_map f p d).trans ((congrArg f hcoeff).trans (map_zero f)))

theorem map_mk (p : MvPolynomial ι R) :
    map f (mk r p) = mk r (MvPolynomial.map f p) := rfl

@[simp] theorem coeff_map (d : ι →₀ ℕ) (z : Jet ι r R) :
    coeff d (map f z) = f (coeff d z) := by
  by_cases hd : d.degree ≤ r
  · obtain ⟨p,rfl⟩ := mk_surjective r z
    rw [map_mk, coeff_mk hd, coeff_mk hd]
    exact MvPolynomial.coeff_map f p d
  · rw [coeff_eq_zero hd, coeff_eq_zero hd, map_zero]

@[simp] theorem constant_map (z : Jet ι r R) :
    constant (map f z) = f (constant z) := by
  rw [← coeff_zero, coeff_map, coeff_zero]

@[simp] theorem map_X (i : ι) : map f (X r i) = X r i := by
  rw [← mk_X, map_mk]
  simp

@[simp] theorem map_algebraMap (c : R) :
    map f (algebraMap R (Jet ι r R) c) = algebraMap S _ (f c) := by
  rw [← mk_C, map_mk]
  simp

theorem map_smul_coeff (c : R) (z : Jet ι r R) :
    map f (c • z) = f c • map f z := by
  rw [Algebra.smul_def, map_mul, map_algebraMap, Algebra.smul_def]

theorem repr_map [Finite ι] (z : Jet ι r R) :
    repr (map f z) = MvPolynomial.map f (repr z) := by
  ext
  simp [MvPolynomial.coeff_map]

theorem map_algHom (p : Jet ι r R →ₐ[R] Jet κ s R)
    (q : Jet ι r S →ₐ[S] Jet κ s S)
    (h : ∀ i, map f (p (X r i)) = q (X r i)) (z : Jet ι r R) :
    map f (p z) = q (map f z) := by
  obtain ⟨u,rfl⟩ := mk_surjective r z
  induction u using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ i a => simp only [map_mul, mk_X, a, map_X, h]

theorem map_trunc (h : s ≤ r) (z : Jet ι r R) :
    map f (trunc h z) = trunc h (map f z) :=
  map_algHom f _ _ (by simp) z

theorem map_rename (v : ι → κ) (z : Jet ι r R) :
    map f (rename v z) = rename v (map f z) :=
  map_algHom f _ _ (by simp) z

theorem map_subst (u : ι → Jet κ r R) (hu : ∀ i, constant (u i) = 0) (z : Jet ι r R) :
    map f (subst u hu z) = subst (fun i => map f (u i)) (by simp [hu]) (map f z) :=
  map_algHom f _ _ (by simp) z

/-! ## Exponential coordinate -/

variable [Algebra ℚ R]

/-- Formal exponential coordinate with scale `τ` and initial value `x i`. -/
def expCoordinate (r : ℕ) (τ : R) (x : ι → R) (i : ι) : Jet ι r R :=
  x i • IsNilpotent.exp (τ • X r i)

theorem exp_eq_sum {z : Jet ι r R} (hz : constant z = 0) :
    IsNilpotent.exp z =
      ∑ i ∈ Finset.range (r+1), (i.factorial : ℚ)⁻¹ • z ^ i :=
  IsNilpotent.exp_eq_sum (pow_eq_zero hz)

theorem algHom_expCoordinate {A : Type*} [CommRing A] [Algebra R A] [Algebra ℚ A]
    (p : Jet ι r R →ₐ[R] A) (τ : R) (x : ι → R) (i : ι) :
    p (expCoordinate r τ x i) = x i • IsNilpotent.exp (τ • p (X r i)) := by
  rw [expCoordinate, map_smul, (isNilpotent (by simp)).map_exp, map_smul]

@[simp] theorem constant_expCoordinate (τ : R) (x : ι → R) (i : ι) :
    constant (expCoordinate r τ x i) = x i := by
  simp [algHom_expCoordinate]

@[simp] theorem trunc_expCoordinate (h : s ≤ r) (τ : R) (x : ι → R) (i : ι) :
    trunc h (expCoordinate r τ x i) = expCoordinate s τ x i := by
  rw [algHom_expCoordinate, trunc_X, expCoordinate]

theorem rename_expCoordinate (v : ι → κ) (τ : R) (x : κ → R) (i : ι) :
    rename v (expCoordinate r τ (fun i => x (v i)) i) = expCoordinate r τ x (v i) := by
  rw [algHom_expCoordinate, rename_X, expCoordinate]

theorem map_expCoordinate [Algebra ℚ S] (τ : R) (x : ι → R) (i : ι) :
    map f (expCoordinate r τ x i) = expCoordinate r (f τ) (fun j => f (x j)) i := by
  rw [expCoordinate, map_smul_coeff, (isNilpotent (by simp)).map_exp, map_smul_coeff, map_X, expCoordinate]

end Jet

end OAI.RingTheory

end
end

-- OAI.RingTheory.TruncatedJetNorm
section

/-!
# The coefficient norm of a truncated jet

The sum of the norms of the coefficients defines a ring norm. It bounds the
effects of truncation, renaming variables, and the exponential on nilpotent
jets.
-/

noncomputable section

open OAI.NumberTheory.Transcendence

namespace OAI.RingTheory

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {ι κ : Type*} [Finite ι] [Finite κ] {r : ℕ}
variable {R : Type*} [NormedCommRing R]

namespace JetNorm

open PolyAction

private theorem norm_repr_mk_le (p : MvPolynomial ι R) :
    ‖Jet.repr (Jet.mk r p)‖ ≤ ‖p‖ := by
  rw [Jet.repr, LinearMap.comp_apply, norm_fromCoeffs, Jet.vec_mk]
  exact sum_norm_coeffVec_le _ _

def ringNorm : RingNorm (Jet ι r R) := {
  toFun z := ‖Jet.repr z‖
  map_zero' := by simp
  , add_le' z w := by rw [map_add]; apply norm_add_le
  neg' _ := by simp
  eq_zero_of_map_eq_zero' z hz := by
    rw [← Jet.mk_repr z, norm_eq_zero.mp hz, map_zero]
  mul_le' z w := by
    have := (norm_repr_mk_le (r := r) (Jet.repr z * Jet.repr w)).trans (norm_mul_le ..)
    rwa [map_mul, Jet.mk_repr, Jet.mk_repr] at this }

scoped instance : NormedCommRing (Jet ι r R) where
  __ := (inferInstance : CommRing (Jet ι r R))
  __ := ringNorm.toNormedRing

end JetNorm

open scoped JetNorm

namespace Jet

theorem norm_repr (z : Jet ι r R) : ‖repr z‖ = ‖z‖ := rfl

theorem norm_mk_le (r : ℕ) (p : MvPolynomial ι R) : ‖mk r p‖ ≤ ‖p‖ :=
  JetNorm.norm_repr_mk_le p

theorem norm_eq_sum (z : Jet ι r R) :
    ‖z‖ = ∑ d : PolyAction.Mon ι r, ‖coeff d.val z‖ :=
  PolyAction.norm_fromCoeffs (vec z)

theorem norm_coeff_le (d : ι →₀ ℕ) (z : Jet ι r R) : ‖coeff d z‖ ≤ ‖z‖ := by
  rw [← coeff_repr, ← norm_repr]
  exact MvPolynomial.norm_coeff_le ..

theorem norm_constant_le (z : Jet ι r R) : ‖constant z‖ ≤ ‖z‖ := by
  rw [← coeff_zero]
  exact norm_coeff_le ..

theorem norm_trunc_le {s : ℕ} (h : s ≤ r) (z : Jet ι r R) : ‖trunc h z‖ ≤ ‖z‖ := by
  nth_rw 1 [← mk_repr z]
  rw [trunc_mk]
  exact (norm_mk_le ..).trans_eq (norm_repr z)

theorem norm_rename_le (f : ι → κ) (z : Jet ι r R) : ‖rename f z‖ ≤ ‖z‖ := by
  nth_rw 1 [← mk_repr z]
  rw [rename_mk]
  exact ((norm_mk_le ..).trans (MvPolynomial.norm_rename_le ..)).trans_eq (norm_repr z)

theorem norm_X_le [NormOneClass R] (r : ℕ) (i : ι) :
    ‖(X r i : Jet ι r R)‖ ≤ 1 := by
  rw [← mk_X]
  exact (norm_mk_le ..).trans_eq (MvPolynomial.norm_X _)

theorem norm_algebraMap (c : R) :
    ‖algebraMap R (Jet ι r R) c‖ = ‖c‖ := by
  apply le_antisymm
  · rw [← mk_C]
    exact (norm_mk_le ..).trans_eq (MvPolynomial.norm_C _)
  · simpa using norm_constant_le (algebraMap R (Jet ι r R) c)

end Jet

namespace JetNorm

scoped instance [NormOneClass R] : NormOneClass (Jet ι r R) :=
  ⟨by rw [← map_one (algebraMap R _), Jet.norm_algebraMap, norm_one]⟩

scoped instance {A : Type*} [SeminormedCommRing A] [Algebra A R] [IsBoundedSMul A R] :
    IsBoundedSMul A (Jet ι r R) :=
  .of_norm_smul_le fun c z => by
    rw [← Jet.norm_repr, ← Jet.norm_repr z, LinearMap.map_smul_of_tower]
    exact norm_smul_le ..

scoped instance {K : Type*} [NormedField K] [NormedAlgebra K R] :
    NormedAlgebra K (Jet ι r R) where
  norm_smul_le := norm_smul_le

scoped instance {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] :
    CompleteSpace (Jet ι r K) :=
  FiniteDimensional.complete K _

end JetNorm

/-! ## Exponentials -/

namespace Jet

theorem nilpotent_exp_eq_exp {A : Type*} [TopologicalSpace A] [Ring A] [IsTopologicalRing A]
    [Algebra ℚ A] {x : A} (hx : IsNilpotent x) :
    IsNilpotent.exp x = NormedSpace.exp x := by
  obtain ⟨n, hn⟩ := hx
  rw [Grid.exp_of_pow_zero ℚ hn, IsNilpotent.exp_eq_sum hn]

theorem norm_nilpotent_exp_le {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℚ A]
    {x : A} (hx : IsNilpotent x) :
    ‖IsNilpotent.exp x‖ ≤ Real.exp ‖x‖ := by
  obtain ⟨n, hn⟩ := hx
  rw [IsNilpotent.exp_eq_sum hn]
  refine ((norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)).trans
    (Real.sum_le_exp_of_nonneg (norm_nonneg x) n)
  rw [norm_smul, norm_inv, show ∀ q : ℚ, ‖q‖ = |(q : ℝ)| from fun _ => rfl,
    Rat.cast_natCast, abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le ..) (by positivity)

theorem expCoordinate_eq_smul_exp [Algebra ℚ R] (r : ℕ) (τ : R) (x : ι → R) (i : ι) :
    expCoordinate r τ x i = x i • NormedSpace.exp (τ • X r i) := by
  rw [expCoordinate, nilpotent_exp_eq_exp (isNilpotent (by simp))]

theorem norm_expCoordinate_le [NormedAlgebra ℚ R] [NormOneClass R]
    (r : ℕ) (τ : R) (x : ι → R) (i : ι) :
    ‖expCoordinate r τ x i‖ ≤ ‖x i‖ * Real.exp ‖τ‖ := by
  let v : Jet ι r R := τ • X r i
  have hv : IsNilpotent v := isNilpotent (by simp [v])
  rw [expCoordinate]
  refine (norm_smul_le (x i) (IsNilpotent.exp v)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_nilpotent_exp_le hv).trans (Real.exp_le_exp.mpr ?_)
  exact (norm_smul_le τ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_X_le ..))

end Jet
end OAI.RingTheory

end
end

-- OAI.RingTheory.JetDerivatives
section

/-!
# Linear coefficients of truncated jets

The linear coefficient map satisfies the Leibniz rule with the constant
coefficient map. For a polynomial evaluated in exponential coordinates,
its linear coefficients are the corresponding incomplete derivatives multiplied
by the coordinate and scale. The tangent corank bound is stable under
truncation.
-/

noncomputable section

namespace OAI.RingTheory.Jet

section TangentCorank

variable {ι J : Type*} {i : ℕ}

/-- The coefficients of the linear part of a jet. -/
def linearCoeffs {R : Type*} [CommRing R] : Jet ι i R →ₗ[R] (ι → R) :=
  LinearMap.pi fun c => coeff (Finsupp.single c 1)

theorem linearCoeffs_apply {R : Type*} [CommRing R] (z : Jet ι i R) (c : ι) :
    linearCoeffs z c = coeff (Finsupp.single c 1) z := rfl

variable [Fintype ι] {F : Type*} [Field F]

/-- Augmentation elements with tangent corank at most `g`. -/
structure HasTangentCorankBound (g : ℕ) (G : J → Jet ι i F) : Prop where
  vanish (j) : constant (G j) = 0
  dim : 0 < i →
    Fintype.card ι ≤ (Matrix.of fun j => linearCoeffs (G j)).rank + g

theorem HasTangentCorankBound.trunc {g} {G : J → Jet ι i F} (h : HasTangentCorankBound g G)
    {i'} (hi : i' ≤ i) :
    HasTangentCorankBound g (fun j => Jet.trunc hi (G j)) where
  vanish j := by simp [h.vanish]
  dim hi' := by
    have hlin j : linearCoeffs (Jet.trunc hi (G j)) = linearCoeffs (G j) := by
      funext c
      rw [linearCoeffs_apply, linearCoeffs_apply, coeff_trunc hi (by rw [Finsupp.degree_single]; exact hi')]
    simp_rw [hlin]
    exact h.dim (hi'.trans_le hi)

end TangentCorank

section Derivatives

open MvPolynomial

variable {ι R : Type*} [CommRing R] {r : ℕ}

theorem linearCoeffs_order_zero (z : Jet ι 0 R) : linearCoeffs z = 0 := by
  funext c
  simp only [linearCoeffs_apply, Pi.zero_apply]
  rw [coeff_eq_zero (by simp)]

theorem linearCoeffs_mk (h : 1 ≤ r) (p : MvPolynomial ι R) (c : ι) :
    linearCoeffs (mk r p) c = constantCoeff (pderiv c p) := by
  rw [linearCoeffs_apply, coeff_mk (by simpa using h)]
  simpa using! (MvPolynomial.coeff_pderiv (i := c) p 0).symm

@[simp] theorem linearCoeffs_algebraMap (a : R) : linearCoeffs (algebraMap R (Jet ι r R) a) = 0 := by
  cases r with
  | zero => exact linearCoeffs_order_zero _
  | succ _ =>
    funext c
    rw [← mk_C, linearCoeffs_mk (by simp)]
    simp

@[simp] theorem linearCoeffs_one : linearCoeffs (1 : Jet ι r R) = 0 := by
  rw [← map_one (algebraMap R _), linearCoeffs_algebraMap]

theorem linearCoeffs_mul (x y : Jet ι r R) (c : ι) :
    linearCoeffs (x * y) c = linearCoeffs x c * constant y + constant x * linearCoeffs y c := by
  cases r with
  | zero => simp [linearCoeffs_order_zero]
  | succ r =>
    obtain ⟨p,rfl⟩ := mk_surjective _ x
    obtain ⟨q,rfl⟩ := mk_surjective _ y
    have h : 1 ≤ r + 1 := by simp
    rw [← map_mul, linearCoeffs_mk h, linearCoeffs_mk h, linearCoeffs_mk h, constant_mk, constant_mk,
      pderiv_mul, map_add, map_mul, map_mul]

theorem linearCoeffs_X (h : 1 ≤ r) [DecidableEq ι] (i c : ι) :
    linearCoeffs (X r i : Jet ι r R) c = if i = c then 1 else 0 := by
  rw [← mk_X, linearCoeffs_mk h, pderiv_X]
  rw [Pi.single_apply]
  split <;> simp

variable [Algebra ℚ R] (τ : R) (x : ι → R)

theorem expCoordinate_order_one (i : ι) :
    expCoordinate 1 τ x i = x i • (1 + τ • X 1 i) := by
  rw [expCoordinate, exp_eq_sum (by simp)]
  simp [Finset.sum_range_succ]

theorem linearCoeffs_expCoordinate (h : 1 ≤ r) [DecidableEq ι] (i c : ι) :
    linearCoeffs (expCoordinate r τ x i) c = if i = c then x i * τ else 0 := by
  have e : linearCoeffs (expCoordinate r τ x i) c = linearCoeffs (expCoordinate 1 τ x i) c := by
    rw [linearCoeffs_apply, linearCoeffs_apply, ← coeff_trunc h (by simp), trunc_expCoordinate]
  rw [e, expCoordinate_order_one]
  simp [linearCoeffs_X le_rfl, mul_ite]

variable {A : Type*} [CommRing A] [Algebra A R]

theorem constant_aeval_expCoordinate (r : ℕ) (p : MvPolynomial ι A) :
    constant (aeval (expCoordinate r τ x) p) = aeval x p := by
  change ((constant.restrictScalars A).comp (aeval (expCoordinate r τ x))) p = _
  rw [MvPolynomial.comp_aeval]
  congr 2
  exact funext fun i => constant_expCoordinate ..

theorem linearCoeffs_aeval_expCoordinate (h : 1 ≤ r) (p : MvPolynomial ι A) (c : ι) :
    linearCoeffs (aeval (expCoordinate r τ x) p) c = aeval x (pderiv c p) * (x c * τ) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul]
    rw [IsScalarTower.algebraMap_apply A R (Jet ι r R), linearCoeffs_algebraMap]
    rfl
  | add _ _ hp hq => simp [hp, hq, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, linearCoeffs_mul, hp, constant_expCoordinate, constant_aeval_expCoordinate,
      linearCoeffs_expCoordinate τ x h, pderiv_mul, pderiv_X, Pi.single_apply]
    split
    · subst i
      simp only [map_add, map_mul, aeval_X, map_one]
      ring
    · simp only [mul_zero, add_zero, map_mul, aeval_X]
      ring

end Derivatives

end OAI.RingTheory.Jet

end
end

-- OAI.RingTheory.JetSpan
section

/-!
# Generation and dimension of truncated jet algebras

A subalgebra surjecting onto the linear coefficients generates the jet
algebra. Equations with bounded tangent corank yield a bound on the
dimension of the quotient. Exponential-coordinate monomials span the
jet algebra when the scale and center coordinates are nonzero.
-/

noncomputable section

open OAI.NumberTheory.Transcendence

namespace OAI.RingTheory.Jet

open PolyAction

section

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

theorem top_le_of_top_le_sup_nilpotent_sq (I : Ideal R) (hI : IsNilpotent I)
    (W : Submodule K R) (mul : ∀ a ∈ W, ∀ b ∈ W, a*b ∈ W)
    (h : ⊤ ≤ W ⊔ (I*I).restrictScalars K) : ⊤ ≤ W := by
  have lift (n : ℕ) (hn : 2 ≤ n) : ⊤ ≤ W ⊔ (I^n).restrictScalars K := by
    induction n, hn using Nat.le_induction with
    | base => rwa [pow_two]
    | succ n hn ih =>
      rw [pow_succ]
      apply h.trans
      refine sup_le le_sup_left ?_
      intro x (hx : x ∈ I*I)
      refine Submodule.mul_induction_on hx ?_ (fun _ _ ha hb => add_mem ha hb)
      intro a ha b hb
      obtain ⟨c,hc,u,hu,rfl⟩ := Submodule.mem_sup.mp (ih (Submodule.mem_top (x := a)))
      obtain ⟨d,hd,v,hv,rfl⟩ := Submodule.mem_sup.mp (ih (Submodule.mem_top (x := b)))
      have cI : c ∈ I := by
        simpa using I.sub_mem ha (Ideal.pow_le_self (n := n) (by omega) hu)
      refine Submodule.mem_sup.mpr
        ⟨_, mul c hc d hd, u * (d + v) + v * c, ?_, by ring⟩
      exact (I^n*I).add_mem (Ideal.mul_mem_mul hu hb) (Ideal.mul_mem_mul hv cI)
  obtain ⟨n,hn⟩ := hI
  simpa [pow_add, hn] using lift (n+2) (by omega)

end

variable {ι : Type*} [Finite ι] {r : ℕ}

section
variable {R : Type*} [CommRing R]

theorem mem_ker_constant_pow_of_coeff_eq_zero (z : Jet ι r R) (n : ℕ)
    (hz : ∀ d : ι →₀ ℕ, d.degree < n → coeff d z = 0) :
    z ∈ RingHom.ker constant ^ n := by
  have h : (MvPolynomial.idealOfVars ι R).map (mk r) ≤ RingHom.ker constant :=
    Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr <|
      Set.range_subset_iff.mpr fun i => show constant (mk r (MvPolynomial.X i)) = 0 from
        constant_X i
  apply Ideal.pow_right_mono h n
  rw [← Ideal.map_pow, ← mk_repr z]
  apply Ideal.mem_map_of_mem
  simpa only [MvPolynomial.mem_pow_idealOfVars_iff', coeff_repr] using hz

theorem mem_ker_constant_sq_of_linearCoeffs_eq_zero (z : Jet ι r R) (hc : constant z = 0) (hl : linearCoeffs z = 0) :
    z ∈ RingHom.ker constant * RingHom.ker constant := by
  rw [← pow_two]
  apply mem_ker_constant_pow_of_coeff_eq_zero
  intro d hd
  rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with h|h
  · rwa [d.degree_eq_zero_iff.mp h, coeff_zero]
  · have : d ∈ {d : ι →₀ ℕ | d.degree = 1} := h
    rw [← Finsupp.range_single_one] at this
    obtain ⟨i,rfl⟩ := this
    exact congrFun hl i

/-- Generation test on linear parts: if a subalgebra exhausts the space of linear
coefficients, it's the whole jet ring. No test needed at order zero. -/
theorem top_le_of_top_le_map_linearCoeffs (W : Submodule R (Jet ι r R))
    (one : 1 ∈ W) (mul : ∀ a ∈ W, ∀ b ∈ W, a*b ∈ W)
    (h : 0 < r → ⊤ ≤ W.map linearCoeffs) : ⊤ ≤ W := by
  apply top_le_of_top_le_sup_nilpotent_sq (RingHom.ker constant) ⟨_, ker_constant_pow⟩ W mul
  intro z _
  have hzl : linearCoeffs z ∈ W.map linearCoeffs := by
    cases r with
    | zero => rw [linearCoeffs_order_zero]; exact zero_mem _
    | succ _ => exact h (by omega) Submodule.mem_top
  obtain ⟨w,hw,e⟩ := hzl
  let c := constant z - constant w
  refine Submodule.mem_sup.mpr
    ⟨_, W.add_mem hw (W.smul_mem c one), z - (w + c • 1), ?_, by abel⟩
  exact mem_ker_constant_sq_of_linearCoeffs_eq_zero _ (by simp [c]) (by simp [e])

end

variable {K : Type*} [Field K]
open Module

theorem exists_top_le_sup_span_of_finrank_le {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (P : Submodule K M) {g : ℕ} (h : finrank K M ≤ finrank K P + g) :
    ∃ v : Fin g → M, ⊤ ≤ P ⊔ Submodule.span K (Set.range v) := by
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  have le : finrank K Q ≤ g := by
    rw [←Submodule.finrank_add_eq_of_isCompl hQ] at h
    exact Nat.le_of_add_le_add_left h
  have ex := Submodule.exists_fun_fin_finrank_span_eq K (Q : Set M)
  rw [Submodule.span_eq] at ex
  obtain ⟨f,-,hf,-⟩ := ex
  let v (j : Fin g) := if t : j.val < finrank K Q then f ⟨j,t⟩ else 0
  refine ⟨v, hQ.sup_eq_top.ge.trans (sup_le_sup_left ?_ _)⟩
  refine hf.ge.trans (Submodule.span_mono (Set.range_subset_iff.mpr ?_))
  exact fun i => ⟨i.castLE le, by simp [v]⟩

theorem exists_top_le_sup_range_of_linearCorank_le (I : Ideal (Jet ι r K)) {g : ℕ}
    (h : 0 < r → finrank K (ι → K) ≤
      finrank K ((I.restrictScalars K).map linearCoeffs) + g) :
    ∃ f : Jet (Fin g) r K →ₐ[K] Jet ι r K,
      ⊤ ≤ I.restrictScalars K ⊔ f.toLinearMap.range := by
  classical
  let W := I.restrictScalars K
  have hv : ∃ v : Fin g → ι → K, 0 < r →
      ⊤ ≤ W.map linearCoeffs ⊔ Submodule.span K (Set.range v) := by
    by_cases hr : 0 < r
    · simpa [hr] using exists_top_le_sup_span_of_finrank_le _ (h hr)
    · simp [hr]
  obtain ⟨v,hv⟩ := hv
  let := Fintype.ofFinite ι
  let z (j : Fin g) : Jet ι r K := ∑ c, v j c • X r c
  let f := subst z (by simp [z])
  refine ⟨f, top_le_of_top_le_map_linearCoeffs _ ?_ ?_ ?_⟩
  · exact Submodule.mem_sup_right ⟨1,map_one f⟩
  · intro a ha b hb
    obtain ⟨x,hx,_,⟨c,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨y,hy,_,⟨d,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hb
    change (x + f c) * (y + f d) ∈ _
    rw [add_mul, mul_add (f c)]
    exact add_mem (Submodule.mem_sup_left (I.mul_mem_right _ hx))
      (add_mem (Submodule.mem_sup_left (I.mul_mem_left _ hy))
        (Submodule.mem_sup_right ⟨_,map_mul f c d⟩))
  · intro hr
    refine (hv hr).trans (sup_le (Submodule.map_mono le_sup_left)
      (Submodule.span_le.mpr <| Set.range_subset_iff.mpr ?_))
    intro j
    refine ⟨z j,Submodule.mem_sup_right ⟨X r j,by simp [f]⟩,?_⟩
    funext c
    simp [z, Finset.sum_apply, linearCoeffs_X hr]

theorem finrank_eq : finrank K (Jet ι r K) = Fintype.card (Mon ι r) := by
  rw [linearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem finrank_unit : finrank K (Jet Unit r K) = r + 1 := by
  simp [finrank_eq, Mon.card]

/-- Dimension loss from equations with narrow common tangent. -/
theorem HasTangentCorankBound.finrank_le {σ J : Type*} [Fintype σ] [Fintype J] {g : ℕ}
    {G : J → Jet σ r K} (h : HasTangentCorankBound g G)
    (W : Submodule K (Jet σ r K)) (hW : ∀ j z, G j * z ∈ W) :
    finrank K (Jet σ r K) ≤ finrank K W + Fintype.card (Mon (Fin g) r) := by
  let I := Ideal.span (Set.range G)
  obtain ⟨f,hf⟩ := exists_top_le_sup_range_of_linearCorank_le I (g := g) (by
    intro hr
    rw [Module.finrank_fintype_fun_eq_card]
    apply (h.dim hr).trans
    rw [Matrix.rank_eq_finrank_span_row]
    refine Nat.add_le_add_right (Submodule.finrank_mono
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_))) _
    exact fun j => ⟨_,Ideal.subset_span ⟨j,rfl⟩,rfl⟩)
  have le : I.restrictScalars K ≤ W := by
    intro z hz
    obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
    exact W.sum_mem fun i _ => by rw [mul_comm]; exact hW _ _
  rw [← finrank_top, ← finrank_eq (K := K)]
  exact (Submodule.finrank_mono hf).trans
    ((Submodule.finrank_add_le_finrank_add_finrank ..).trans
      (Nat.add_le_add (Submodule.finrank_mono le) f.toLinearMap.finrank_range_le))

open MvPolynomial

/-- Spanning by monomials through the jet order. Variables needn't vanish at
the center: center them to get a surjective jet substitution, then translate. -/
theorem top_le_of_monomials_mem {σ : Type*} [Finite σ] (x : σ → Jet ι r K)
    (h : 0 < r → ⊤ ≤ Submodule.span K (Set.range (fun i => linearCoeffs (x i))))
    (W : Submodule K (Jet ι r K))
    (hW : ∀ d : Mon σ r, monoEval d.val x ∈ W) :
    ⊤ ≤ W := by
  let c i := -constant (x i)
  let y i := algebraMap K _ (c i) + x i
  let f := subst y (by simp [y,c])
  have wide : ⊤ ≤ f.toLinearMap.range := by
    refine top_le_of_top_le_map_linearCoeffs _ ⟨1,map_one f⟩ ?_ ?_
    · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      exact ⟨_,map_mul f a b⟩
    · intro hr
      refine (h hr).trans (Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_))
      exact fun i => ⟨y i,⟨X r i,by simp [f]⟩,by simp [y]⟩
  have e : aeval y = (aeval x).comp (translate c) := by
    ext i
    simp [y]
  apply wide.trans
  rintro _ ⟨z,rfl⟩
  change f z ∈ _
  rw [← mk_repr z]
  unfold f
  rw [subst_mk, e, AlgHom.comp_apply,
    ← fromCoeffs_coeffVec ((totalDegree_translate_le ..).trans (totalDegree_repr _)),
    aeval_fromCoeffs]
  apply W.sum_mem
  intro d _
  rw [← Algebra.smul_def]
  exact W.smul_mem _ (hW d)

variable [Algebra ℚ K]

/-- Wave monomials span. -/
theorem top_le_of_expCoordinate_monomials_mem {τ : K} {x : ι → K} (hτ : τ ≠ 0) (hx : ∀ i, x i ≠ 0)
    (W : Submodule K (Jet ι r K))
    (hW : ∀ d : Mon ι r, monoEval d.val (expCoordinate r τ x) ∈ W) :
    ⊤ ≤ W := by
  classical
  let := Fintype.ofFinite ι
  refine top_le_of_monomials_mem _ ?_ W hW
  intro hr v _
  have : v = ∑ i, (v i / (x i * τ)) • linearCoeffs (expCoordinate r τ x i) := by
    funext j
    simp [Finset.sum_apply, linearCoeffs_expCoordinate τ x hr, mul_ite, hτ, hx]
  rw [this]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem top_le_of_expCoordinate_pows_mem {τ t : K} (hτ : τ ≠ 0) (ht : t ≠ 0)
    (W : Submodule K (Jet Unit r K))
    (hW : ∀ j ≤ r, expCoordinate r τ (fun _ => t) () ^ j ∈ W) :
    ⊤ ≤ W := by
  refine top_le_of_expCoordinate_monomials_mem (x := fun _ => t) hτ (fun _ => ht) W ?_
  intro d
  simpa [monoEval_prod, Finsupp.degree_eq_sum] using hW d.val.degree d.le

end OAI.RingTheory.Jet

end
end
