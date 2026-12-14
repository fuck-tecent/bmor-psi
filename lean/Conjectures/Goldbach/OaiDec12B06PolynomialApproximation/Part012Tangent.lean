import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.RingHom.EssFiniteType
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangentDefs
section

/-! # Relative tangent vectors for rings

A spelling of `Derivation` with explicit ring maps. Works at arbitrary
ring-valued points. We'll use it in particular on stalks.
-/

section
noncomputable section

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]

/-- The `k`-module of relative tangent vectors for `f` at `x`. -/
def Tangent (f : R →+* A) (x : A →+* k) :=
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  Derivation R A k

namespace Tangent

variable {f : R →+* A} {x : A →+* k}

instance : FunLike (f.Tangent x) A k := by unfold Tangent; infer_instance
instance : AddMonoidHomClass (f.Tangent x) A k := by unfold Tangent; infer_instance
instance : AddCommGroup (f.Tangent x) := by unfold Tangent; infer_instance
instance : Module k (f.Tangent x) := by
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  change Module k (Derivation R A k)
  infer_instance

lemma ext {u v : f.Tangent x} (h : ∀ a, u a = v a) : u = v :=
  DFunLike.ext _ _ h

variable (v w : f.Tangent x)

@[simp] lemma zero_apply (a : A) : (0 : f.Tangent x) a = 0 := rfl
@[simp] lemma add_apply (a : A) : (v + w) a = v a + w a := rfl
@[simp] lemma neg_apply (a : A) : (-v) a = -v a := rfl
@[simp] lemma sub_apply (a : A) : (v - w) a = v a - w a := rfl
@[simp] lemma smul_apply (c : k) (a : A) : (c • v) a = c * v a := rfl

@[simp]
lemma base (r : R) : v (f r) = 0 := by
  let := f.toAlgebra
  let := x.toAlgebra
  let := (x.comp f).toAlgebra
  change Derivation R A k at v
  exact Derivation.map_algebraMap v r

lemma leibniz (a b : A) : v (a * b) = x a * v b + x b * v a := by
  let := f.toAlgebra
  let := x.toAlgebra
  let := (x.comp f).toAlgebra
  change Derivation R A k at v
  exact Derivation.leibniz v a b

@[simp]
lemma one : v 1 = 0 := by simpa using v.base 1

def mk (g : A → k) (add : ∀ a b, g (a + b) = g a + g b)
    (mul : ∀ a b, g (a * b) = x a * g b + x b * g a) (base : ∀ r, g (f r) = 0) :
    f.Tangent x := by
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  change Derivation R A k
  exact
    { toFun := g
      map_add' := add
      map_smul' := fun r a ↦ show g (f r * a) = x (f r) * g a by
        rw [mul, base, mul_zero, add_zero]
      leibniz' := mul
      map_one_eq_zero' := show g 1 = 0 by simpa using base 1 }

@[simp]
lemma mk_apply (g add mul base) (a : A) : (mk g add mul base : f.Tangent x) a = g a := rfl

def eval (a : A) : f.Tangent x →ₗ[k] k where
  toFun v := v a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma eval_apply (a : A) : eval a v = v a := rfl

variable (f x) in
def evalPi {ι : Type*} (z : ι → A) : f.Tangent x →ₗ[k] (ι → k) where
  toFun v i := v (z i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma evalPi_apply {ι : Type*} (z : ι → A) (i : ι) : evalPi f x z v i = v (z i) := rfl

@[simp]
lemma sum_apply {ι : Type*} (s : Finset ι) (g : ι → f.Tangent x) (a : A) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a :=
  map_sum (eval a) _ _

section

variable [Algebra R A] [Algebra A k] [Algebra R k] [IsScalarTower R A k]

variable (R A k) in
def derivationEquiv :
    (algebraMap R A).Tangent (algebraMap A k) ≃ₗ[k] Derivation R A k where
  toFun v :=
    { toFun := v
      map_add' := map_add v
      map_smul' := fun r a ↦ by
        rw [Algebra.smul_def, leibniz, base, mul_zero, add_zero]
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R A k]
      leibniz' := fun a b ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]; exact v.leibniz ..
      map_one_eq_zero' := v.one }
  invFun D := mk D (map_add D)
    (fun a b ↦ by simpa only [Algebra.smul_def] using D.leibniz a b) D.map_algebraMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma derivationEquiv_apply (v) (a : A) : derivationEquiv R A k v a = v a := rfl

@[simp]
lemma derivationEquiv_symm_apply (D) (a : A) : (derivationEquiv R A k).symm D a = D a := rfl

end

variable {ℓ : Type*} [CommRing ℓ]

/-- Map tangent vectors along change of coefficients. -/
def map (e : k →+* ℓ) : f.Tangent x →ₛₗ[e] f.Tangent (e.comp x) where
  toFun v := mk (e ∘ v) (by simp) (by simp [leibniz]) (by simp)
  map_add' u v := ext fun a ↦ map_add e (u a) (v a)
  map_smul' c u := ext fun a ↦ map_mul e c (u a)

@[simp]
lemma map_apply (e : k →+* ℓ) (a : A) : map e v a = e (v a) := rfl

variable {S B : Type*} [CommRing S] [CommRing B] {g : S →+* B} {y : B →+* k}

/-- Functoriality under morphisms. -/
def push (a : S →+* R) (b : B →+* A) (h : b.comp g = f.comp a)
    (he : x.comp b = y) : f.Tangent x →ₗ[k] g.Tangent y where
  toFun v := mk (v ∘ b) (by simp) (by simp [leibniz, ← he]) (fun s ↦ by
    change v (b (g s)) = _
    rw [show b (g s) = f (a s) from RingHom.congr_fun h _, base])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma push_apply (a b) (h) (he) (c : B) :
    push (g := g) (y := y) a b h he v c = v (b c) := rfl

end RingHom.Tangent
end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
section

/-! # Two descriptions of relative tangent vectors

Lifts to dual numbers, and the dual of the module of differentials
at the given point. Consequences including finite dimensionality and
compatibility with field extension in the essentially finite type case.
-/

section
noncomputable section

open Function

variable {R A k ℓ : Type*} [CommRing R] [CommRing A] [CommRing k] [CommRing ℓ]

section dualNumbers

open scoped DualNumber
open TrivSqZeroExt

namespace DualNumber

/-- Reduction modulo ε. -/
def red (k : Type*) [CommRing k] : k[ε] →+* k :=
  (fstHom k k k).toRingHom

lemma red_apply (a : k[ε]) : red k a = fst a := rfl

@[simp] lemma red_algebraMap (a : k) : red k (algebraMap k k[ε] a) = a :=
  (fstHom k k k).commutes _

lemma red_surjective : Surjective (red k) :=
  fun x ↦ ⟨_, red_algebraMap x⟩

lemma red_nilpotent : IsNilpotent (RingHom.ker (red k)) :=
  ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩

def mapCoeff (e : k →+* ℓ) : k[ε] →+* ℓ[ε] where
  toFun a := ⟨e (fst a), e (snd a)⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp <;> rfl

@[simp] lemma fst_mapCoeff (e : k →+* ℓ) (a : k[ε]) :
    fst (mapCoeff e a) = e (fst a) := rfl
@[simp] lemma snd_mapCoeff (e : k →+* ℓ) (a : k[ε]) :
    snd (mapCoeff e a) = e (snd a) := rfl

lemma red_comp_mapCoeff (e : k →+* ℓ) : (red ℓ).comp (mapCoeff e) = e.comp (red k) :=
  RingHom.ext fun _ ↦ rfl

@[simp] lemma fst_self_algebraMap (a : k) : fst (algebraMap k k[ε] a) = a := rfl
@[simp] lemma snd_self_algebraMap (a : k) : snd (algebraMap k k[ε] a) = 0 := rfl
lemma mapCoeff_comp_algebraMap (e : k →+* ℓ) :
    (mapCoeff e).comp (algebraMap k _) = (algebraMap ℓ _).comp e := by
  ext <;> simp

end DualNumber

namespace RingHom

variable {f : R →+* A} {x : A →+* k}

namespace Tangent

/-- The dual-numbers lift associated to a tangent vector. -/
def dualHom (v : f.Tangent x) : A →+* k[ε] where
  toFun a := ⟨x a, v a⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · exact map_mul x a b
    · change v (a * b) = x a * v b + v a * x b
      rw [leibniz, mul_comm (v a)]

variable (v : f.Tangent x)

@[simp] lemma fst_dualHom (a : A) : TrivSqZeroExt.fst (v.dualHom a) = x a := rfl
@[simp] lemma snd_dualHom (a : A) : TrivSqZeroExt.snd (v.dualHom a) = v a := rfl

lemma red_comp_dualHom : (DualNumber.red k).comp v.dualHom = x := RingHom.ext fun _ ↦ rfl

lemma dualHom_comp : v.dualHom.comp f = (algebraMap k _).comp (x.comp f) := by
  ext <;> simp

lemma dualHom_injective : Injective (dualHom : f.Tangent x → _) :=
  fun _ _ h ↦ ext fun a ↦ congrArg TrivSqZeroExt.snd (RingHom.congr_fun h a)

lemma exists_dualHom (g : A →+* k[ε]) (hg : (DualNumber.red k).comp g = x)
    (h : g.comp f = (algebraMap k _).comp (x.comp f)) :
    ∃ v : f.Tangent x, v.dualHom = g := by
  have h1 (a) : TrivSqZeroExt.fst (g a) = x a := RingHom.congr_fun hg _
  have h2 (r) : g (f r) = algebraMap k _ (x (f r)) := RingHom.congr_fun h _
  refine ⟨mk (fun a ↦ TrivSqZeroExt.snd (g a)) (by simp) (by simp [h1, mul_comm]) (by simp [h2]), ?_⟩
  ext <;> simp [h1]

end Tangent

variable {ι : Type*} {z : ι → A}

lemma FormalCoord.surjective_evalPi (hf : f.FormalCoord z) (x : A →+* k) :
    Surjective (Tangent.evalPi f x z) := by
  intro w
  obtain ⟨b, hb, hr, hz⟩ := hf.lift (p := DualNumber.red k)
    DualNumber.red_surjective DualNumber.red_nilpotent
    (r := (algebraMap k _).comp (x.comp f)) (a := x)
    (RingHom.ext fun _ ↦ DualNumber.red_algebraMap _)
    (fun i ↦ ⟨x (z i), w i⟩) (fun _ ↦ rfl)
  obtain ⟨v, rfl⟩ := Tangent.exists_dualHom b hb hr
  exact ⟨v, funext fun i ↦ congrArg TrivSqZeroExt.snd (hz i)⟩

lemma UnramCoord.ext_tangent (hf : f.UnramCoord z) {v w : f.Tangent x}
    (h : ∀ i, v (z i) = w (z i)) : v = w := by
  refine Tangent.dualHom_injective (hf.ext (p := DualNumber.red k)
    DualNumber.red_nilpotent
    (v.red_comp_dualHom.trans w.red_comp_dualHom.symm)
    (v.dualHom_comp.trans w.dualHom_comp.symm) (fun i ↦ ?_))
  ext <;> simp [h]

lemma FormalChart.bijective_evalPi (hf : f.FormalChart z) (x : A →+* k) :
    Bijective (Tangent.evalPi f x z) :=
  ⟨fun _ _ h ↦ hf.unramCoord.ext_tangent (congrFun h), hf.formalCoord.surjective_evalPi _⟩

end RingHom

end dualNumbers

open scoped KaehlerDifferential TensorProduct

namespace RingHom.Tangent

section Kaehler

variable [Algebra R A] [Algebra A k]

variable (R A k) in
/-- A tangent vector pairs with differentials. -/
def cotangentEquiv :
    (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) := by
  letI : Algebra R k := ((algebraMap A k).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A k := .of_algebraMap_eq' rfl
  let e := KaehlerDifferential.linearMapEquivDerivation R A (M := k)
  let e' : (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] Derivation R A k :=
    { e with
      map_smul' := fun c D ↦ Derivation.ext fun a ↦ rfl }
  exact e'.trans (derivationEquiv R A k).symm

lemma cotangentEquiv_apply (φ : Ω[A⁄R] →ₗ[A] k) (a : A) :
    cotangentEquiv R A k φ a = φ (KaehlerDifferential.D R A a) := rfl

variable (R A k) in
/-- Tangent vectors are dual to the fiber of the module of differentials. -/
def dualEquiv :
    Module.Dual k (k ⊗[A] Ω[A⁄R]) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) :=
  (LinearMap.liftBaseChangeEquiv k).symm.trans (cotangentEquiv R A k)

lemma dualEquiv_apply (φ : Module.Dual k (k ⊗[A] Ω[A⁄R])) (a : A) :
    dualEquiv R A k φ a = φ (1 ⊗ₜ[A] KaehlerDifferential.D R A a) := rfl

lemma finite_of_noetherian [IsNoetherianRing k] [Algebra.EssFiniteType R A] :
    Module.Finite k ((algebraMap R A).Tangent (algebraMap A k)) :=
  Module.Finite.equiv (dualEquiv R A k)

variable [Algebra A ℓ] [Algebra k ℓ] [IsScalarTower A k ℓ]

variable (R A k ℓ) in
lemma exists_baseChange_aux
    [Module.Free k (k ⊗[A] Ω[A⁄R])] [Module.Finite k (k ⊗[A] Ω[A⁄R])] :
    ∃ e : ℓ ⊗[k] (algebraMap R A).Tangent (algebraMap A k) ≃ₗ[ℓ]
          (algebraMap R A).Tangent (algebraMap A ℓ),
      ∀ c v a, e (c ⊗ₜ[k] v) a = c * algebraMap k ℓ (v a) := by
  let p : ℓ ⊗[k] (k ⊗[A] Ω[A⁄R]) ≃ₗ[ℓ] ℓ ⊗[A] Ω[A⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange ..
  let j : (k ⊗[A] Ω[A⁄R]) →ₗ[k] (ℓ ⊗[A] Ω[A⁄R]) :=
    (p.toLinearMap.restrictScalars k).comp (TensorProduct.mk k ℓ _ 1)
  have hj : IsBaseChange ℓ j := .of_equiv p (fun _ ↦ rfl)
  have jt (x : Ω[A⁄R]) : j (1 ⊗ₜ[A] x) = 1 ⊗ₜ[A] x := by
    change p (1 ⊗ₜ[k] (1 ⊗ₜ[A] x)) = _
    simp [p]
  refine ⟨(LinearEquiv.baseChange k ℓ _ _ (dualEquiv R A k).symm).trans
    (hj.toDualBaseChange.trans (dualEquiv R A ℓ)), fun c v a ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.trans_apply,
    dualEquiv_apply, ← jt, IsBaseChange.toDualBaseChange_tmul,
    ← dualEquiv_apply, LinearEquiv.apply_symm_apply]

end Kaehler

lemma finite {f : R →+* A} (hf : f.EssFiniteType)
    (x : A →+* k) [IsNoetherianRing k] :
    Module.Finite k (f.Tangent x) := by
  algebraize [f, x]
  exact finite_of_noetherian (R := R) (A := A) (k := k)

lemma exists_baseChange {k : Type*} [Field k] [Algebra k ℓ]
    {f : R →+* A} (hf : f.EssFiniteType) (x : A →+* k) :
    ∃ e : ℓ ⊗[k] f.Tangent x ≃ₗ[ℓ] f.Tangent ((algebraMap k ℓ).comp x),
      ∀ c v, e (c ⊗ₜ[k] v) = c • map (algebraMap k ℓ) v := by
  algebraize [f, x, (algebraMap k ℓ).comp x]
  obtain ⟨e, he⟩ := exists_baseChange_aux R A k ℓ
  exact ⟨e, fun c v ↦ ext (he c v)⟩

end RingHom.Tangent

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
section

/-! # Relative tangent vectors at points of a scheme

See `RingHom.Tangent` for the underlying derivations. Since we model
at a stalk, application to raw functions (`v.raw`) makes sense on the
nose. This is handy for functoriality and changing the point.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S T : Scheme.{u}} {k : Type u} [CommRing k] [IsLocalRing k]

/-- Relative tangent vectors to `f` at `x`. -/
abbrev Tangent (f : X ⟶ S) (x : X.pt k) :=
  (f.mapOs x.support).Tangent x.evalOs

variable {f : X ⟶ S} {g : Y ⟶ T} {x : X.pt k} {y : Y.pt k}

namespace Tangent

def raw (v : f.Tangent x) (s : X.Raw) : k :=
  v (s x.support)

lemma ext_regAt {v w : f.Tangent x}
    (h : ∀ s, X.RegAt x.support s → v.raw s = w.raw s) : v = w := by
  apply RingHom.Tangent.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact h s hs

lemma ext_raw {v w : f.Tangent x} (h : ∀ s, v.raw s = w.raw s) : v = w :=
  ext_regAt fun s _ ↦ h s

variable (v w : f.Tangent x)

lemma raw_apply (s : X.Raw) : v.raw s = v (s x.support) := rfl

@[simp] lemma zero_raw (s : X.Raw) : (0 : f.Tangent x).raw s = 0 := rfl
@[simp] lemma add_raw (s : X.Raw) : (v + w).raw s = v.raw s + w.raw s := rfl
@[simp] lemma sub_raw (s : X.Raw) : (v - w).raw s = v.raw s - w.raw s := rfl
@[simp] lemma neg_raw (s : X.Raw) : (-v).raw s = -v.raw s := rfl
@[simp] lemma smul_raw (c : k) (s : X.Raw) : (c • v).raw s = c * v.raw s := rfl

@[simp]
lemma raw_base (s : S.Raw) : v.raw (f.rawMap s) = 0 :=
  RingHom.Tangent.base v _

@[simp] lemma raw_zero : v.raw 0 = 0 := map_zero v
@[simp] lemma raw_one : v.raw 1 = 0 := RingHom.Tangent.one v
@[simp] lemma raw_add (s t : X.Raw) : v.raw (s + t) = v.raw s + v.raw t :=
  map_add v (s _) (t _)
@[simp] lemma raw_sub (s t : X.Raw) : v.raw (s - t) = v.raw s - v.raw t :=
  map_sub v (s _) (t _)
lemma raw_mul (s t : X.Raw) :
    v.raw (s * t) = x.eval s * v.raw t + x.eval t * v.raw s :=
  RingHom.Tangent.leibniz v (s _) (t _)

end Tangent

/-- Differential of `a`, relative to a base map `b`. -/
def dPt (a : X ⟶ Y) (b : S ⟶ T) {f : X ⟶ S} {g : Y ⟶ T}
    (h : a ≫ g = f ≫ b) (e : a.pt x = y) :
    f.Tangent x →ₗ[k] g.Tangent y := by
  subst y
  have eq : b (f x.support) = g (a x.support) :=
    congrArg (fun c : X ⟶ T ↦ c x.support) h.symm
  have sq : (a.mapOs x.support).comp (g.mapOs (a x.support)) =
      (f.mapOs x.support).comp (b.mapOs' _ _ eq) := by
    refine (a.comp_mapOs' g x.support _ _ rfl rfl).symm.trans
      (Eq.trans ?_ (f.comp_mapOs' b x.support _ _ rfl eq))
    simp only [h]
  exact RingHom.Tangent.push (b.mapOs' _ _ eq) (a.mapOs x.support) sq
    (Scheme.pt.evalOs_pt a x).symm

@[simp]
lemma dPt_raw (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = y) (v : f.Tangent x) (s : Y.Raw) :
    (a.dPt b h e v).raw s = v.raw (a.rawMap s) := by
  subst y
  rfl

lemma dPt_apply (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = y) (v : f.Tangent x) (s : Y.Os y.support) :
    a.dPt b h e v s =
      v (a.mapOs' _ _ (congrArg Scheme.pt.support e) s) := by
  subst y
  rfl

end AlgebraicGeometry.Scheme.Hom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.Lift
section

/-! # Smooth coordinates as a lifting property of local points

`Coord.lift` lifts points along nilpotent thickenings of local rings,
with prescribed values for coordinates. `Chart.ext` gives uniqueness.
The converses use the same universe of test local rings as the schemes.

As an application, stability of both `Coord` and `Chart` under base change.
-/

section
noncomputable section

open CategoryTheory Function

universe u

namespace RingHom

variable {R A : Type u} [CommRing R] [CommRing A]

lemma isLocalRing_of_thickening {D B : Type*} [CommRing D] [CommRing B]
    [IsLocalRing B] (p : D →+* B) (surj : Function.Surjective p) (h : IsNilpotent (ker p)) :
    IsLocalRing D := by
  have unit {x} (hx : IsUnit (p x)) : IsUnit x :=
    h.isUnit_quotient_mk_iff.mp ((isUnit_map_iff (quotientKerEquivOfSurjective surj) _).mp hx)
  have := p.domain_nontrivial
  exact ⟨fun {a b} hab ↦ (IsLocalRing.isUnit_or_isUnit_of_add_one
    (show p a + p b = 1 by rw [← map_add, hab, map_one])).imp unit unit⟩

lemma FormalCoord.of_lift_small [Nontrivial A] {ι : Type*} {z : ι → A} {f : R →+* A}
    (h : ∀ ⦃D : Type u⦄ [CommRing D] (p : D →+* A),
    Function.Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  have : Small.{u} ι := by
    classical
    refine small_of_injective (f := z) fun i j hij ↦ ?_
    let p := (TrivSqZeroExt.fstHom A A A).toRingHom
    let v (k : ι) : TrivSqZeroExt A A := ⟨z k, if i = k then 1 else 0⟩
    obtain ⟨b, _, _, hb⟩ := h p (fun x ↦ ⟨⟨x, 0⟩, rfl⟩) (TrivSqZeroExt.kerIdeal_sq ..)
      ((algebraMap A _).comp f) (by ext; simp [p]) v (fun _ ↦ rfl)
    have hv : v i = v j := by rw [← hb, ← hb, hij]
    by_contra hn
    have : (1 : A) = 0 := by simpa [v, hn] using congrArg TrivSqZeroExt.snd hv
    exact one_ne_zero this
  let e := equivShrink.{u} ι
  suffices f.FormalCoord (z ∘ e.symm) by
    simpa [Function.comp_def] using this.restrict e.injective
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq r hr (v ∘ e)
    (fun i ↦ by simpa using hv (e i))
  exact ⟨b, hp, hb, fun i ↦ by simpa using hz (e.symm i)⟩

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X} {ι : Type*} {z : ι → X.Raw}

open Scheme.pt
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

omit [IsLocalRing A] in
private lemma ptOs_pt_map (r : X.Os x →+* A) :
    f.pt ((X.ptOs x).map r) = (S.ptOs (f x)).map (r.comp (f.mapOs x)) := by
  rw [pt_map, pt_ptOs, map_map]

private lemma eval_ptOs_map (r : X.Os x →+* A)
    (h : ((X.ptOs x).map r).support = x) (s : X.Raw) :
    ((X.ptOs x).map r).eval s = r (s x) := by
  rw [eval_def' _ _ h, evalOs'_ptOs_map]

lemma Coord.lift (z : ι → X.Raw) (hf : f.Coord x (fun i ↦ z i x))
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a)
    (v : ι → B) (hv : ∀ i, p (v i) = a.eval (z i)) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i := by
  have := IsLocalHom.of_surjective p surj
  have hs : r.support = f x := by rw [← support_map r p, hr, support_pt, hx]
  have hc : p.comp (r.evalOs' _ hs) = (a.evalOs' x hx).comp (f.mapOs x) := by
    apply ptOs_map_injective
    rw [← ptOs_pt_map, ← map_map, ptOs_map_evalOs', ptOs_map_evalOs', hr]
  obtain ⟨b, hp, hb, hz⟩ := hf.formal.lift surj nilp hc v
    (fun i ↦ (hv i).trans (eval_def' a x hx (z i)))
  have hm : ((X.ptOs x).map b).map p = a := by rw [map_map, hp, ptOs_map_evalOs']
  have hs' : ((X.ptOs x).map b).support = x := by rw [← support_map _ p, hm, hx]
  exact ⟨_, hm, by rw [ptOs_pt_map, hb, ptOs_map_evalOs'],
    fun i ↦ (eval_ptOs_map b hs' (z i)).trans (hz i)⟩

lemma pt_ext_of_unramCoord (z : ι → X.Raw)
    (hf : (f.mapOs x).UnramCoord (fun i ↦ z i x))
    {p : B →+* A} [IsLocalHom p] (nilp : IsNilpotent (RingHom.ker p))
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b := by
  have hy : b.support = x := by rw [← support_map b p, ← hp, support_map, hx]
  apply eq_of_evalOs' _ _ x hx hy
  apply hf.ext nilp
  · apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', ← map_map, ptOs_map_evalOs', hp]
  · apply ptOs_map_injective
    rw [← ptOs_pt_map, ptOs_map_evalOs', ← ptOs_pt_map, ptOs_map_evalOs', he]
  · intro i
    simpa only [eval_def' a _ hx, eval_def' b _ hy] using hz i

lemma Chart.ext (z : ι → X.Raw) (hf : f.Chart x (fun i ↦ z i x))
    {p : B →+* A} [IsLocalHom p] (nilp : IsNilpotent (RingHom.ker p))
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b :=
  pt_ext_of_unramCoord z hf.formal.unramCoord nilp hx hp he hz

lemma Coord.of_lift (z : ι → X.Raw) (fp : f.FPAt x)
    (h : ∀ ⦃A B : Type u⦄ [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (p : B →+* A) [IsLocalHom p], Function.Surjective p → RingHom.ker p ^ 2 = ⊥ →
      ∀ (r : S.pt B) (a : X.pt A), a.support = x → r.map p = f.pt a →
      ∀ v : ι → B, (∀ i, p (v i) = a.eval (z i)) →
      ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i) :
    f.Coord x (fun i ↦ z i x) := by
  refine ⟨fp, .of_lift_small fun D _ p surj sq r hr v hv ↦ ?_⟩
  have := RingHom.isLocalRing_of_thickening _ surj ⟨2, sq⟩
  have := IsLocalHom.of_surjective p surj
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq ((S.ptOs (f x)).map r) (X.ptOs x)
    (support_ptOs _) (by rw [map_map, hr, pt_ptOs]) v (fun i ↦ by simpa using hv i)
  have hs : b.support = x := by rw [← support_map b p, hp, support_ptOs]
  refine ⟨b.evalOs' x hs, ptOs_map_injective x ?_, ptOs_map_injective _ ?_,
    fun i ↦ (eval_def' b x hs (z i)).symm.trans (hz i)⟩
  · rw [← map_map, ptOs_map_evalOs', hp, map_id]
  · rw [← ptOs_pt_map, ptOs_map_evalOs', hb]

lemma unramCoord_of_pt_ext (z : ι → X.Raw)
    (h : ∀ ⦃A B : Type u⦄ [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (p : B →+* A) [IsLocalHom p], Function.Surjective p → RingHom.ker p ^ 2 = ⊥ →
      ∀ (a b : X.pt B), a.support = x → a.map p = b.map p →
      f.pt a = f.pt b → (∀ i, a.eval (z i) = b.eval (z i)) → a = b) :
    (f.mapOs x).UnramCoord (fun i ↦ z i x) := by
  refine .of_ext fun D _ p sq a b ha hb hab hz ↦ ?_
  have surj : Function.Surjective p := fun r ↦ ⟨a r, RingHom.congr_fun ha r⟩
  have := RingHom.isLocalRing_of_thickening _ surj ⟨2, sq⟩
  have := IsLocalHom.of_surjective p surj
  have hs : ((X.ptOs x).map a).support = x := by
    rw [← support_map _ p, map_map, ha, map_id, support_ptOs]
  have ht : ((X.ptOs x).map b).support = x := by
    rw [← support_map _ p, map_map, hb, map_id, support_ptOs]
  refine ptOs_map_injective x (h p surj sq _ _ hs (by rw [map_map, map_map, ha, hb])
    (by rw [ptOs_pt_map, ptOs_pt_map, hab]) fun i ↦ ?_)
  rw [eval_ptOs_map a hs, eval_ptOs_map b ht, hz]

lemma chart_iff {w : ι → X.Os x} :
    f.Chart x w ↔ f.Coord x w ∧ (f.mapOs x).UnramCoord w :=
  ⟨fun h ↦ ⟨h.coord, h.formal.unramCoord⟩, fun ⟨c, u⟩ ↦
    ⟨c.fpAt, RingHom.formalChart_iff.mpr ⟨c.formal, u⟩⟩⟩

lemma SmoothAt.lift (hf : f.SmoothAt x)
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r := by
  obtain ⟨b, hb, hb', -⟩ := Coord.lift Empty.elim (coord_empty.mpr hf)
    surj nilp hx hr Empty.elim isEmptyElim
  exact ⟨b, hb, hb'⟩

lemma EtaleAt.ext (hf : f.EtaleAt x)
    {p : B →+* A} [IsLocalHom p] (nilp : IsNilpotent (RingHom.ker p))
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) : a = b :=
  Chart.ext Empty.elim (chart_empty.mpr hf) nilp hx hp he isEmptyElim

variable {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {i : X' ⟶ X}
  {j : S' ⟶ S} {x' : X'}

omit [IsLocalRing A] in
private lemma pt_sq (sq : IsPullback i f' f j) (a : X'.pt A) :
    f.pt (i.pt a) = j.pt (f'.pt a) := by
  rw [← pt_comp, ← pt_comp, sq.w]

omit [IsLocalRing A] in
private lemma pt_sq_exists (sq : IsPullback i f' f j) {a : X.pt A} {r : S'.pt A}
    (he : f.pt a = j.pt r) : ∃ b, i.pt b = a ∧ f'.pt b = r :=
  ⟨⟨sq.lift a.hom r.hom (congrArg Scheme.pt.hom he)⟩,
    Scheme.pt.ext (sq.lift_fst ..), Scheme.pt.ext (sq.lift_snd ..)⟩

omit [IsLocalRing A] in
private lemma pt_sq_ext (sq : IsPullback i f' f j) {a b : X'.pt A}
    (he : i.pt a = i.pt b) (he' : f'.pt a = f'.pt b) : a = b :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom he) (congrArg Scheme.pt.hom he'))

private lemma extend_raw (w : ι → X.Os x) :
    ∃ z : ι → X.Raw, (fun k ↦ z k x) = w := by
  choose z _ hz using (fun k ↦ X.exists_regAt (w k))
  exact ⟨z, funext hz⟩

lemma Coord.baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : f.Coord (i x') w) :
    f'.Coord x' (i.mapOs x' ∘ w) := by
  obtain ⟨z, rfl⟩ := extend_raw w
  apply of_lift (fun k ↦ i.rawMap (z k)) (hf.fpAt.baseChange sq)
  intro A B _ _ _ _ p _ surj sq0 r a hx hr v hv
  obtain ⟨b, hp, hb, hz⟩ := hf.lift z surj ⟨2, sq0⟩ (a := i.pt a) (r := j.pt r)
    (show i a.support = _ by rw [hx]) (by rw [pt_sq sq, ← pt_map, hr]) v
    (fun k ↦ by rw [hv, eval_pt])
  obtain ⟨c, hc, hc'⟩ := pt_sq_exists sq hb
  refine ⟨c, pt_sq_ext sq (by rw [pt_map, hc, hp]) (by rw [pt_map, hc', hr]), hc',
    fun k ↦ ?_⟩
  rw [← eval_pt, hc, hz]

lemma unramCoord_baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : (f.mapOs (i x')).UnramCoord w) :
    (f'.mapOs x').UnramCoord (i.mapOs x' ∘ w) := by
  obtain ⟨z, rfl⟩ := extend_raw w
  apply unramCoord_of_pt_ext (fun k ↦ i.rawMap (z k))
  intro A B _ _ _ _ p _ _ sq0 a b hx hp he hz
  refine pt_sq_ext sq (pt_ext_of_unramCoord z hf ⟨2, sq0⟩ ?_ ?_ ?_ ?_) he
  · rw [support_pt, hx]
  · rw [← pt_map, ← pt_map, hp]
  · rw [pt_sq sq, pt_sq sq, he]
  · intro k; rw [eval_pt, eval_pt, hz]

lemma Chart.baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : f.Chart (i x') w) :
    f'.Chart x' (i.mapOs x' ∘ w) :=
  chart_iff.mpr ⟨hf.coord.baseChange sq, unramCoord_baseChange sq hf.formal.unramCoord⟩

end AlgebraicGeometry.Scheme.Hom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
section

/-! # Tangent vectors and dual-number points of schemes

Also change of coefficients, compatibility with fiber products,
and finite-dimensionality.
-/

section
noncomputable section

open scoped DualNumber

namespace DualNumber

variable {k : Type*} [CommRing k] [IsLocalRing k]

instance (priority := low) localRing : IsLocalRing k[ε] :=
  RingHom.isLocalRing_of_thickening (red k) red_surjective red_nilpotent

instance : IsLocalHom (red k) := .of_surjective _ red_surjective

end DualNumber

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Scheme.pt DualNumber

universe u

variable {X S : Scheme.{u}} {k ℓ : Type u} [CommRing k] [CommRing ℓ]
    [IsLocalRing k] [IsLocalRing ℓ]
    {f : X ⟶ S} {x : X.pt k} {y : X.pt ℓ}

namespace Tangent

def dualPt (v : f.Tangent x) : X.pt k[ε] :=
  (X.ptOs x.support).map v.dualHom

variable (v : f.Tangent x)

@[simp]
lemma map_red_dualPt : v.dualPt.map (red k) = x := by
  rw [dualPt, map_map, RingHom.Tangent.red_comp_dualHom, ptOs_map_evalOs]

@[simp]
lemma support_dualPt : v.dualPt.support = x.support := by
  rw [← support_map _ (red k), map_red_dualPt]

lemma pt_dualPt : f.pt v.dualPt = (f.pt x).map (algebraMap k _) := by
  rw [dualPt, pt_map, pt_ptOs, map_map, RingHom.Tangent.dualHom_comp,
    ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]

lemma eval_dualPt (s : X.Raw) :
    v.dualPt.eval s = (⟨x.eval s, v.raw s⟩ : k[ε]) := by
  rw [eval_def' _ _ v.support_dualPt]
  unfold dualPt
  erw [evalOs'_ptOs_map]
  rfl

lemma dualPt_injective : Function.Injective (dualPt : f.Tangent x → _) :=
  fun _ _ h ↦ RingHom.Tangent.dualHom_injective (ptOs_map_injective x.support h)

lemma exists_dualPt (d : X.pt k[ε]) (hd : d.map (red k) = x)
    (hf : f.pt d = (f.pt x).map (algebraMap k _)) :
    ∃ v : f.Tangent x, v.dualPt = d := by
  have hs : d.support = x.support := by rw [← support_map d (red k), hd]
  have h1 : (red k).comp (d.evalOs' _ hs) = x.evalOs := by
    apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', hd, ptOs_map_evalOs]
  have h2 : (d.evalOs' _ hs).comp (f.mapOs x.support) =
      (algebraMap k _).comp (x.evalOs.comp (f.mapOs x.support)) := by
    apply ptOs_map_injective
    rw [← map_map, ← pt_ptOs, ← pt_map, ptOs_map_evalOs', hf,
      ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]
  obtain ⟨v, hv⟩ := RingHom.Tangent.exists_dualHom _ h1 h2
  exact ⟨v, by rw [dualPt, hv, ptOs_map_evalOs']⟩

lemma zero_dualPt : (0 : f.Tangent x).dualPt = x.map (algebraMap k _) := by
  have hd : (0 : f.Tangent x).dualHom = (algebraMap k _).comp x.evalOs := by
    ext <;> simp
  rw [dualPt, hd, ← map_map, ptOs_map_evalOs]

lemma exists_mapCoeff (e : k →+* ℓ) (hy : x.map e = y) :
    ∃ w : f.Tangent y, w.dualPt = v.dualPt.map (mapCoeff e) := by
  subst y
  apply exists_dualPt
  · rw [map_map, red_comp_mapCoeff, ← map_map, map_red_dualPt]
  · rw [pt_map, pt_dualPt, map_map, mapCoeff_comp_algebraMap, pt_map, map_map]

lemma ext_germOs {v w : f.Tangent x} {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x.support ∈ U)
    (h : ∀ s, v (X.germOs U x.support hx s) = w (X.germOs U x.support hx s)) :
    v = w := by
  refine RingHom.Tangent.dualHom_injective
    ((AlgebraicGeometry.Scheme.Hom.AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs hU hx).formallyUnramified.ext (p := red k) red_nilpotent
      (v.red_comp_dualHom.trans w.red_comp_dualHom.symm) ?_)
  ext <;> simp [h]

/-- Tangent vectors are determined by functions regular even at a
prescribed specialization of the support. -/
lemma ext_of_specializes {v w : f.Tangent x} {p : X} (hp : x.support ⤳ p)
    (h : ∀ s : X.Raw, X.RegAt p s → v.raw s = w.raw s) : v = w := by
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show p ∈ (⊤ : X.Opens) from trivial)
  have hx := hp.mem_open U.isOpen hpU
  refine ext_germOs hU hx (fun s ↦ ?_)
  simpa only [raw_apply, X.rawOf_apply s hx] using h _ (X.regOn_rawOf U s p hpU)

def mapCoeffAux (e : k →+* ℓ) (hy : x.map e = y) :=
  (v.exists_mapCoeff e hy).choose

private lemma mapCoeff_raw (e : k →+* ℓ) (hy : x.map e = y)
    (s : X.Raw) (hs : X.RegAt x.support s) :
    (v.mapCoeffAux e hy).raw s = e (v.raw s) := by
  rw [← v.support_dualPt] at hs
  have h := v.dualPt.eval_map_of_reg (mapCoeff e) s hs
  rw [← (v.exists_mapCoeff e hy).choose_spec, eval_dualPt, eval_dualPt] at h
  exact congrArg TrivSqZeroExt.snd h

end Tangent

/-- Extend coefficients of tangent vectors. -/
def tangentMap (f : X ⟶ S) (e : k →+* ℓ) (hy : x.map e = y) :
    f.Tangent x →ₛₗ[e] f.Tangent y where
  toFun v := v.mapCoeffAux e hy
  map_add' v w := Tangent.ext_of_specializes (hy ▸ specializes_support_map x e)
    (fun s hs ↦ by simp [Tangent.mapCoeff_raw, hs])
  map_smul' c v := Tangent.ext_of_specializes (hy ▸ specializes_support_map x e)
    (fun s hs ↦ by simp [Tangent.mapCoeff_raw, hs])

lemma tangentMap_dualPt (e : k →+* ℓ) (hy : x.map e = y) (v : f.Tangent x) :
    (f.tangentMap e hy v).dualPt = v.dualPt.map (mapCoeff e) :=
  (v.exists_mapCoeff e hy).choose_spec

lemma tangentMap_raw_of_reg (e : k →+* ℓ) (hy : x.map e = y)
    (v : f.Tangent x) (s : X.Raw) (hs : X.RegAt x.support s) :
    (f.tangentMap e hy v).raw s = e (v.raw s) :=
  Tangent.mapCoeff_raw v e hy s hs

lemma tangentMap_raw_of_support_eq (e : k →+* ℓ) (hy : x.map e = y) (h : y.support = x.support)
    (v : f.Tangent x) (s : X.Raw) :
    (f.tangentMap e hy v).raw s = e (v.raw s) := by
  obtain ⟨t, ht, he⟩ := X.exists_regAt (s x.support)
  have he' : t y.support = s y.support := by rw [h]; exact he
  simpa only [Tangent.raw_apply, he', he] using tangentMap_raw_of_reg e hy v t ht

lemma tangentMap_raw (e : k →+* ℓ) [IsLocalHom e] (hy : x.map e = y)
    (v : f.Tangent x) (s : X.Raw) :
    (f.tangentMap e hy v).raw s = e (v.raw s) :=
  tangentMap_raw_of_support_eq e hy (hy ▸ x.support_map e) v s

lemma tangentMap_id (v : f.Tangent x) :
    f.tangentMap (RingHom.id k) x.map_id v = v :=
  Tangent.ext_regAt fun s hs ↦ tangentMap_raw_of_reg _ _ v s hs

lemma tangentMap_tangentMap {m : Type u} [CommRing m] [IsLocalRing m] {z : X.pt m}
    (e : k →+* ℓ) (hy : x.map e = y) (d : ℓ →+* m) (hz : y.map d = z)
    (v : f.Tangent x) :
    f.tangentMap d hz (f.tangentMap e hy v) =
      f.tangentMap (d.comp e) (by rw [← map_map, hy, hz]) v := by
  have h : y.support ⤳ x.support := hy ▸ specializes_support_map x e
  refine Tangent.ext_of_specializes
    ((hz ▸ specializes_support_map y d : z.support ⤳ y.support).trans h) fun s hs ↦ ?_
  obtain ⟨U, hxU, hsU⟩ := hs.exists_regOn
  rw [tangentMap_raw_of_reg _ _ _ s (hsU _ (h.mem_open U.isOpen hxU)),
    tangentMap_raw_of_reg _ _ _ s hs, tangentMap_raw_of_reg _ _ _ s hs]
  rfl

lemma tangentMap_injective (e : k →+* ℓ) (he : Function.Injective e)
    (hy : x.map e = y) : Function.Injective (f.tangentMap e hy) := fun _ _ h ↦
  Tangent.ext_regAt fun s hs ↦ he (by
    rw [← tangentMap_raw_of_reg e hy _ s hs, h, tangentMap_raw_of_reg e hy _ s hs])

instance (priority := low) finite_tangent (f : X ⟶ S) [LocallyOfFiniteType f]
    [IsNoetherianRing k] (x : X.pt k) : Module.Finite k (f.Tangent x) :=
  RingHom.Tangent.finite (show (f.mapOs x.support).EssFiniteType from
    LocallyOfFiniteType.stalkMap _ _) _

namespace Tangent

/-- Specify the stalk point, transporting the tangent space. -/
def atEquiv (p : X) (h : x.support = p) (a : X.Os p →+* k) (ha : x.evalOs' p h = a) :
    f.Tangent x ≃ₗ[k] (f.mapOs p).Tangent a := by
  subst a p
  exact LinearEquiv.refl _ _

lemma atEquiv_raw (p : X) (h : x.support = p) (a : X.Os p →+* k)
    (ha : x.evalOs' p h = a) (v : f.Tangent x) (s : X.Raw) :
    atEquiv p h a ha v (s p) = v.raw s := by
  subst a p; rfl

end Tangent

open scoped TensorProduct

section fieldExtension

variable {K : Type u} [Field K] [Algebra K ℓ] {x : X.pt K}

lemma exists_tangentBaseChange_of_ess
    (hf : (f.mapOs x.support).EssFiniteType) (hy : x.map (algebraMap K ℓ) = y) :
    ∃ e : ℓ ⊗[K] f.Tangent x ≃ₗ[ℓ] f.Tangent y,
      ∀ c v, e (c ⊗ₜ[K] v) = c • f.tangentMap _ hy v := by
  have hs : y.support = x.support := hy ▸ x.support_map _
  have ha : y.evalOs' _ hs = (algebraMap K ℓ).comp x.evalOs := by
    subst y
    exact x.evalOs'_map _ _ rfl hs
  obtain ⟨e, he⟩ := RingHom.Tangent.exists_baseChange (ℓ := ℓ) hf x.evalOs
  refine ⟨e.trans (Tangent.atEquiv x.support hs _ ha).symm, fun c v ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, he]
  apply RingHom.Tangent.ext
  intro t
  obtain ⟨s, _, rfl⟩ := X.exists_regAt t
  rw [Tangent.atEquiv_raw, Tangent.smul_raw, tangentMap_raw]
  rfl

def tangentBaseChange (f : X ⟶ S) [LocallyOfFiniteType f]
    (hy : x.map (algebraMap K ℓ) = y) :
    ℓ ⊗[K] f.Tangent x ≃ₗ[ℓ] f.Tangent y :=
  (exists_tangentBaseChange_of_ess (f := f) (LocallyOfFiniteType.stalkMap f _) hy).choose

@[simp] lemma tangentBaseChange_tmul [LocallyOfFiniteType f]
    (hy : x.map (algebraMap K ℓ) = y) (c : ℓ) (v : f.Tangent x) :
    f.tangentBaseChange hy (c ⊗ₜ[K] v) = c • f.tangentMap _ hy v :=
  (exists_tangentBaseChange_of_ess (f := f) (LocallyOfFiniteType.stalkMap f _)
    hy).choose_spec c v

end fieldExtension

lemma tangentMap_basis [LocallyOfFiniteType f] {K : Type u} [Field K] {x : X.pt K}
    (e : K →+* ℓ) (hy : x.map e = y) {ι : Type*}
    (b : Module.Basis ι K (f.Tangent x)) :
    ∃ b' : Module.Basis ι ℓ (f.Tangent y), ∀ i, b' i = f.tangentMap e hy (b i) := by
  let := e.toAlgebra
  exact ⟨(b.baseChange ℓ).map (f.tangentBaseChange hy), fun i ↦ by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, tangentBaseChange_tmul, one_smul]
    rfl⟩

section square

variable {Y T : Scheme.{u}} {g : Y ⟶ T} {w : Y.pt k}

lemma dPt_dualPt (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = w) (v : f.Tangent x) :
    (a.dPt b h e v).dualPt = a.pt v.dualPt := by
  subst w
  apply eq_of_eval _ _ (by rw [Tangent.support_dualPt, support_pt, support_pt,
    Tangent.support_dualPt])
  intro s
  rw [Tangent.eval_dualPt, eval_pt, dPt_raw, eval_pt, Tangent.eval_dualPt]

lemma dPt_tangentMap {z : Y.pt ℓ}
    (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (hx : a.pt x = w) (hy : a.pt y = z)
    (e : k →+* ℓ) (he : x.map e = y) (v : f.Tangent x) :
    a.dPt b h hy (f.tangentMap e he v) =
      g.tangentMap e (by rw [← hx, ← pt_map, he, hy]) (a.dPt b h hx v) := by
  apply Tangent.dualPt_injective
  rw [dPt_dualPt, tangentMap_dualPt, tangentMap_dualPt, dPt_dualPt, pt_map]

omit [IsLocalRing k] in
private lemma pb_ext {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p q : X.pt k} (h : a.pt p = a.pt q) (h' : f.pt p = f.pt q) : p = q :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom h'))

omit [IsLocalRing k] in
private lemma pb_dual {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p : Y.pt k[ε]} {q : S.pt k[ε]} (hp : p.map (red k) = a.pt x)
    (hq : q.map (red k) = f.pt x) (he : g.pt p = b.pt q) :
    ∃ d : X.pt k[ε], d.map (red k) = x ∧ a.pt d = p ∧ f.pt d = q := by
  let d : X.pt k[ε] := ⟨sq.lift _ _ (congrArg Scheme.pt.hom he)⟩
  have ha : a.pt d = p := Scheme.pt.ext (sq.lift_fst ..)
  have hf : f.pt d = q := Scheme.pt.ext (sq.lift_snd ..)
  exact ⟨d, pb_ext sq (by rw [pt_map, ha, hp]) (by rw [pt_map, hf, hq]), ha, hf⟩

lemma bijective_dPt_of_isPullback {a : X ⟶ Y} {b : S ⟶ T}
    (sq : IsPullback a f g b) (hx : a.pt x = w) :
    Function.Bijective (a.dPt b sq.w hx) := by
  subst w
  constructor
  · intro v t e
    apply Tangent.dualPt_injective
    exact pb_ext sq
      (by simpa only [dPt_dualPt] using congrArg Tangent.dualPt e)
      (by rw [Tangent.pt_dualPt, Tangent.pt_dualPt])
  · intro v
    have hc : (red k).comp (algebraMap k _) = RingHom.id _ :=
      RingHom.ext red_algebraMap
    obtain ⟨d, hd, ha, hf⟩ := pb_dual sq v.map_red_dualPt
      (q := (f.pt x).map (algebraMap k _)) (by rw [map_map, hc, map_id])
      (by rw [Tangent.pt_dualPt, pt_map, ← pt_comp, ← pt_comp, sq.w])
    obtain ⟨w, rfl⟩ := Tangent.exists_dualPt d hd hf
    exact ⟨w, Tangent.dualPt_injective (by rw [dPt_dualPt, ha])⟩

/-- Differential with the identity as base map. -/
def relD (a : X ⟶ Y) {f : X ⟶ S} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) : f.Tangent x →ₗ[k] g.Tangent w :=
  a.dPt (𝟙 S) (h.trans (Category.comp_id _).symm) hx

@[simp]
lemma relD_raw (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) (s : Y.Raw) :
    (a.relD h hx v).raw s = v.raw (a.rawMap s) :=
  dPt_raw ..

lemma relD_dualPt (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) :
    (a.relD h hx v).dualPt = a.pt v.dualPt :=
  dPt_dualPt ..

lemma bijective_prod_relD {a : X ⟶ Y} {b : X ⟶ T} {g : Y ⟶ S} {q : T ⟶ S}
    (sq : IsPullback a b g q)
    (ha : a ≫ g = f) (hb : b ≫ q = f) {z : T.pt k}
    (hw : a.pt x = w) (hz : b.pt x = z) :
    Function.Bijective ((a.relD ha hw).prod (b.relD hb hz)) := by
  subst w z
  constructor
  · intro u v e
    apply Tangent.dualPt_injective
    simp only [LinearMap.prod_apply, Function.prod, Prod.mk.injEq] at e
    exact pb_ext sq
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.1)
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.2)
  · rintro ⟨u, v⟩
    obtain ⟨d, hd, h1, h2⟩ := pb_dual sq u.map_red_dualPt v.map_red_dualPt
      (by rw [Tangent.pt_dualPt, Tangent.pt_dualPt, ← pt_comp, ← pt_comp, sq.w])
    have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
      rw [← ha, pt_comp, h1, Tangent.pt_dualPt, pt_comp]
    obtain ⟨t, rfl⟩ := Tangent.exists_dualPt d hd hf
    refine ⟨t, ?_⟩
    rw [LinearMap.prod_apply, Function.prod, Prod.mk.injEq]
    exact ⟨Tangent.dualPt_injective (by rw [relD_dualPt, h1]),
      Tangent.dualPt_injective (by rw [relD_dualPt, h2])⟩

lemma SmoothAt.surjective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : a.SmoothAt x.support) :
    Function.Surjective (a.relD h hx) := by
  subst w
  intro v
  obtain ⟨d, hd, he⟩ := ha.lift (p := red k) red_surjective red_nilpotent
    (a := x) rfl v.map_red_dualPt
  have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
    rw [← h, pt_comp, he, Tangent.pt_dualPt, pt_comp]
  obtain ⟨u, rfl⟩ := Tangent.exists_dualPt d hd hf
  exact ⟨u, Tangent.dualPt_injective (by rw [relD_dualPt, he])⟩

lemma injective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : (a.mapOs x.support).FormallyUnramified) :
    Function.Injective (a.relD h hx) := by
  intro u v e
  apply Tangent.dualPt_injective
  exact pt_ext_of_unramCoord Empty.elim (ha.unramCoord _) (p := red k) red_nilpotent
    u.support_dualPt (u.map_red_dualPt.trans v.map_red_dualPt.symm)
    (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e) isEmptyElim

lemma EtaleAt.bijective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : a.EtaleAt x.support) :
    Function.Bijective (a.relD h hx) :=
  ⟨injective_relD h hx ha.formal.formallyUnramified, ha.smoothAt.surjective_relD h hx⟩

/-- Include vertical tangent vectors. -/
def vertIncl (a : X ⟶ Y) {f : X ⟶ S} (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : a.Tangent x →ₗ[k] f.Tangent x :=
  dPt (𝟙 X) g (by rw [Category.id_comp, h]) (pt_id x)

@[simp] lemma vertIncl_raw (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (v : a.Tangent x) (s : X.Raw) : (a.vertIncl g h x v).raw s = v.raw s := by
  rw [vertIncl, dPt_raw, id_rawMap, RingHom.id_apply]

lemma vertIncl_injective (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : Function.Injective (a.vertIncl g h x) := fun _ _ e ↦
  Tangent.ext_raw fun s ↦ by
    rw [← vertIncl_raw a g h, e, vertIncl_raw]

lemma exact_vertIncl_relD (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (hx : a.pt x = w) :
    Function.Exact (a.vertIncl g h x) (a.relD h hx) := by
  subst w
  intro v
  constructor
  · intro e
    have hd : a.pt v.dualPt = (a.pt x).map (algebraMap k _) := by
      simpa only [relD_dualPt, Tangent.zero_dualPt] using congrArg Tangent.dualPt e
    obtain ⟨t, ht⟩ := Tangent.exists_dualPt v.dualPt v.map_red_dualPt hd
    exact ⟨t, Tangent.dualPt_injective (by rw [vertIncl, dPt_dualPt, pt_id, ht])⟩
  · rintro ⟨t, rfl⟩
    exact Tangent.ext_raw fun s ↦ by simp

end square

variable {ι : Type*}

/-- Take derivatives of the given family of functions. -/
def tangentEval (f : X ⟶ S) (x : X.pt k) (z : ι → X.Os x.support) :
    f.Tangent x →ₗ[k] (ι → k) :=
  RingHom.Tangent.evalPi _ _ z

lemma tangentEval_apply (z : ι → X.Os x.support) (v : f.Tangent x) (i : ι) :
    f.tangentEval x z v i = v (z i) := rfl

lemma Coord.surjective_tangentEval {z : ι → X.Os x.support}
    (h : f.Coord x.support z) : Function.Surjective (f.tangentEval x z) :=
  h.formal.surjective_evalPi _

lemma Chart.bijective_tangentEval {z : ι → X.Os x.support}
    (h : f.Chart x.support z) : Function.Bijective (f.tangentEval x z) :=
  h.formal.bijective_evalPi _

end AlgebraicGeometry.Scheme.Hom

end
end
end
