import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part014Linear
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part017Pi
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part088Scheme

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.QC.Scalar
section

/-!
# Actions on sheaves and scalars

* Use `M.ab` for the underlying abelian sheaf of a module. If
  `α : A →+* R.Sections`, do `letI := M.scalar α` for action of `A`
  on `M.ab`. This is for use with the Scalar API for `AbSh` and `CxSh`.
  For just a module structure on `M.Sections` prefer
  `letI := Module.compHom M.Sections α`; it's defeq to the action on
  `M.ab.Sections` via Scalar. Don't expect synthesis of `A`-module structure
  to work through different presentations; for example,
  `letI := M.scalar α` gives one on `M.ab.Sections`, but it might not be
  inferred on `M.Sections`. Likewise `R.Sections` acts on `M.Sections`
  but that action might not be inferred on `M.ab.Sections`.
* Module structure on an abelian sheaf: `F.Action R`. For example, if
  `F` is defeq `M.ab`, use `M.action`. Compatibility with a scalar
  structure: `Compat`. For maps: `IsMap`; for pullbacks: `IsPull`.
* Scalars on schemes: `f.spSections` for `f : X ⟶ Sp A`,
  and `spSec`, `spStalk`, all using `spCoord`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {S T : Site}
variable {R : RingSh S} {P : RingSh T}
variable {A B : Type*} [CommRing A] [CommRing B]

/-! ### Scalars through global sections -/

namespace RingSh

variable {D : S.pt → Type*} {d : Sheets D}

section
variable (R)

/-- Evaluate global sections. -/
def evalSections (p : S.pt) : R.Sections →+* R p :=
  R.eval _ p ()

lemma evalSections_apply (p : S.pt) (s : R.Sections) :
    R.evalSections p s = s p () := rfl

/-- Restrict global sections to an arbitrary sheet. -/
def toOver (d : Sheets D) : R.Sections →+* R.Over d :=
  R.pre { app := fun _ _ => (), map := fun _ _ _ => Sheets.global_const _ () _ }

lemma toOver_apply (s : R.Sections) (p : S.pt) (x : D p) :
    R.toOver d s p x = s p () := rfl

def toSec (U : S.Obj) : R.Sections →+* R.Sec U := R.toOver _

lemma toSec_apply (U : S.Obj) (s : R.Sections) (p : S.pt) (x : S.ptOver U p) :
    R.toSec U s p x = s p () := rfl

end

/-- Construct a scalar map from stalkwise maps. -/
def intoSections (φ : ∀ p, A →+* R p)
    (hφ : ∀ a, R.sheets.Global (fun p => φ p a)) : A →+* R.Sections where
  toFun a := R.sheets.mkGlobal _ (hφ a)
  map_zero' := by apply Sheets.Hom.ext; funext p x; exact map_zero (φ _)
  map_one' := by apply Sheets.Hom.ext; funext p x; exact map_one (φ _)
  map_add' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_add (φ _) _ _
  map_mul' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_mul (φ _) _ _

lemma intoSections_apply (φ : ∀ p, A →+* R p)
    (hφ : ∀ a, R.sheets.Global (fun p => φ p a)) (a : A) (p : S.pt) (x : Unit) :
    intoSections φ hφ a p x = φ p a := rfl

namespace Map
variable {f : Geom T S}

/-- Compatibility with scalars. -/
def LiesOver (φ : RingSh.Map f R P) (σ : A →+* B)
    (α : A →+* R.Sections) (β : B →+* P.Sections) : Prop :=
  φ.sections.comp α = β.comp σ

variable {φ : RingSh.Map f R P} {σ : A →+* B} {α : A →+* R.Sections} {β : B →+* P.Sections}

lemma LiesOver.sections (h : φ.LiesOver σ α β) (a : A) :
    φ.sections (α a) = β (σ a) := DFunLike.congr_fun h a

lemma LiesOver.stalk (h : φ.LiesOver σ α β) (p : T.pt) (a : A) :
    φ p (α a (f p) ()) = β (σ a) p () :=
  congrArg (fun s : P.Sections => s p ()) (h.sections a)

lemma liesOver_of_stalk (h : ∀ p a, φ p (α a (f p) ()) = β (σ a) p ()) :
    φ.LiesOver σ α β := by
  unfold LiesOver
  ext; apply Sheets.Hom.ext; funext p x; exact h _ _

lemma LiesOver.over {E : T.pt → Type*} {e : Sheets E} (h : φ.LiesOver σ α β)
    (k : e.Hom (f.pullSheets d)) (a : A) :
    φ.over k (R.toOver d (α a)) = P.toOver e (β (σ a)) := by apply Sheets.Hom.ext; funext p x; exact h.stalk _ _

end Map
end RingSh

namespace ModSh

/-- Underlying abelian sheaf (use this variant for better scalar synthesis). -/
def ab (M : ModSh R) : AbSh S := M.toAbSh

section
variable (M : ModSh R) (α : A →+* R.Sections)

/-- Let scalars act on the abelian sheaf. -/
def scalar : M.ab.Scalar A where
  inst p := Module.compHom (M p) ((R.evalSections p).comp α)
  map a _ _ := M.good_smul ((α a).isGlobal _)

lemma scalar_smul (p : S.pt) (a : A) (x : M.ab.stalk p) :
    letI := M.scalar α
    a • x = α a p () • (show M p from x) := rfl

lemma scalar_smul_sections (a : A) (s : M.ab.Sections) :
    letI := M.scalar α
    a • s = α a • (show M.Sections from s) := rfl

lemma scalar_smul_over {D : S.pt → Type*} {d : Sheets D}
    (a : A) (s : d.Hom M.ab.sheets) :
    letI := M.scalar α
    a • s = R.toOver d (α a) • (show M.Over d from s) := rfl

lemma scalar_smul_sec {U : S.Obj} (a : A) (s : M.ab.Sec U) :
    letI := M.scalar α
    a • s = R.toSec U (α a) • (show M.Sec U from s) := rfl

end

section
variable {M M' : ModSh R} {N : ModSh P} {f : Geom T S}
variable {φ : RingSh.Map f R P}

def Hom.ab (u : M.Hom M') : M.ab.Hom M'.ab := u.toAbSh

lemma Hom.ab_app (u : M.Hom M') (p : S.pt) (x : M.ab.stalk p) :
    u.ab.app p x = u p x := rfl

lemma Hom.linear_ab (u : M.Hom M') (α : A →+* R.Sections) :
    letI := M.scalar α
    letI := M'.scalar α
    u.ab.Linear A :=
  fun p a x => map_smul (u p) (α a p ()) (show M p from x)

def Map.ab (u : Map φ M N) : (f.pullAb M.ab).Hom N.ab where
  app p := (u p).toAddMonoidHom
  map := u.good

lemma Map.ab_app (u : Map φ M N) (p : T.pt) (x : M.ab.stalk (f p)) :
    u.ab.app p x = u p x := rfl

lemma Map.semilinear_ab (u : Map φ M N) {σ : A →+* B}
    {α : A →+* R.Sections} {β : B →+* P.Sections} (h : φ.LiesOver σ α β) :
    letI := M.scalar α
    letI := N.scalar β
    u.ab.Semilinear σ := by
  intro p a x
  change u p (α a (f p) () • (show M _ from x)) = β (σ a) p () • u p x
  rw [LinearMap.map_smulₛₗ, h.stalk]

end
end ModSh

/-! ### Module structure on a given abelian sheaf -/

namespace AbSh

def actScalar {K : Type*} [Ring K] {F : AbSh S} (a : F.Scalar K)
    (p : S.pt) (r : K) (x : F.stalk p) : F.stalk p :=
  letI := a; r • x

/-- Auxiliary: extensionality for scalar structures. -/
lemma scalar_ext {K : Type*} [Ring K] {F : AbSh S} {a b : F.Scalar K}
    (h : ∀ p (r : K) (x : F.stalk p),
      actScalar a p r x = actScalar b p r x) :
    a = b := by
  obtain @⟨i, _⟩ := a
  obtain @⟨j, _⟩ := b
  obtain rfl : i = j := funext fun p => Module.ext (funext fun r => funext (h p r))
  rfl

/-- A module structure on an abelian sheaf.

Not an instance; one can have multiple actions. To work with the structural
scalar multiplication, use `a.smul` or use `•` on `a.modSh`.
-/
structure Action (F : AbSh S) (R : RingSh S) where
  [inst (p : S.pt) : Module (R p) (F.stalk p)]
  map : R.sheets.Map₂ F.sheets F.sheets (fun _ => (· • ·))

namespace Action

variable {F : AbSh S} {G : AbSh T}
variable (a : F.Action R) (b : G.Action P)

def modSh : ModSh R where
  stalk p := F.stalk p
  instModule := a.inst
  sheets := F.sheets
  good_zero := F.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h k => a.map h k

def smul (p : S.pt) (r : R p) (x : F.stalk p) : F.stalk p :=
  r • (show a.modSh p from x)

lemma ext {a a' : F.Action R} (h : ∀ p r x, a.smul p r x = a'.smul p r x) : a = a' := by
  obtain @⟨i, _⟩ := a
  obtain @⟨j, _⟩ := a'
  obtain rfl : i = j := funext fun p => Module.ext (funext fun r => funext (h p r))
  rfl

def scalar (α : A →+* R.Sections) : F.Scalar A :=
  a.modSh.scalar α

/-- Agreement with a scalar structure. -/
def Compat [F.Scalar A] (α : A →+* R.Sections) : Prop :=
  ∀ p (r : A) (x : F.stalk p), r • x = a.smul p (α r p ()) x

lemma compat_scalar (α : A →+* R.Sections) :
    letI := a.scalar α
    a.Compat α :=
  fun _ _ _ => rfl

lemma Compat.eq {a : F.Action R} [k : F.Scalar A] {α : A →+* R.Sections}
    (h : a.Compat α) : k = a.scalar α :=
  scalar_ext h

lemma compat_iff [k : F.Scalar A] (α : A →+* R.Sections) :
    a.Compat α ↔ k = a.scalar α :=
  ⟨Compat.eq, fun h => by subst k; exact compat_scalar a α⟩

section

variable {f : Geom T S}

/-- Action-preserving map. -/
def IsMap (φ : RingSh.Map f R P) (u : (f.pullAb F).Hom G) : Prop :=
  ∀ p r x, u.app p (a.smul (f p) r x) = b.smul p (φ p r) (u.app p x)

/-- Pullback of modules, by the base change criterion on stalks. -/
def IsPull (φ : RingSh.Map f R P) (u : (f.pullAb F).Hom G) : Prop :=
  ∀ p, IsBC (φ p) (show a.modSh (f p) → b.modSh p from u.app p)

variable {a b} {φ : RingSh.Map f R P} {u : (f.pullAb F).Hom G}

lemma IsPull.isMap (h : a.IsPull b φ u) : a.IsMap b φ u :=
  fun p => (h p).map_smul

def IsMap.map (h : a.IsMap b φ u) : ModSh.Map φ a.modSh b.modSh where
  stalk p := { u.app p with map_smul' := h p }
  good := u.map

lemma IsMap.map_stalk (h : a.IsMap b φ u) (p : T.pt) (x : a.modSh (f p)) :
    h.map p x = u.app p x := rfl

lemma IsMap.ab_map (h : a.IsMap b φ u) : h.map.ab = u := rfl

lemma IsPull.map_isBC (h : a.IsPull b φ u) (p : T.pt) :
    IsBC (φ p) (h.isMap.map p) := h p

lemma IsMap.semilinear [F.Scalar A] [G.Scalar B] {σ : A →+* B}
    {α : A →+* R.Sections} {β : B →+* P.Sections}
    (h : a.IsMap b φ u) (hφ : φ.LiesOver σ α β) (ha : a.Compat α) (hb : b.Compat β) :
    u.Semilinear σ := by
  rw [ha.eq, hb.eq]
  exact h.map.semilinear_ab hφ

end

end Action
end AbSh

namespace ModSh

def action (M : ModSh R) : M.ab.Action R where
  inst := M.instModule
  map _ _ _ := M.good_smul

lemma action_modSh {F : AbSh S} (a : F.Action R) : a.modSh.action = a := rfl

lemma modSh_action (M : ModSh R) : M.action.modSh = M := rfl

lemma compat_action (M : ModSh R) (α : A →+* R.Sections) :
    letI := M.scalar α
    M.action.Compat α := M.action.compat_scalar α

lemma Map.isMap_action {M : ModSh R} {N : ModSh P} {f : Geom T S}
    {φ : RingSh.Map f R P} (u : Map φ M N) : M.action.IsMap N.action φ u.ab :=
  fun p => (u p).map_smul'

end ModSh

namespace CxSh

section

variable (C : CxSh S) (a : ∀ i, (C.term i).Action R) (α : A →+* R.Sections)
variable (h : ∀ p {i j} (e : i+1 = j) r x,
  (C.stalk p).d e ((a i).smul p (α r p ()) x) =
    (a j).smul p (α r p ()) ((C.stalk p).d e x))

/-- Scalars on the complex given actions on each term and scalar-linearity
of the differential. -/
def scalarOfAction
    (h : ∀ p {i j} (e : i+1 = j) r x,
      (C.stalk p).d e ((a i).smul p (α r p ()) x) =
        (a j).smul p (α r p ()) ((C.stalk p).d e x)) :
    C.Scalar A where
  scalar p := { inst := fun i => ((a i).scalar α).inst p, d_smul := h p }
  map i := ((a i).scalar α).map

lemma compat_scalarOfAction (i) :
    letI := C.scalarOfAction a α h
    (a i).Compat α :=
  fun _ _ _ => rfl

end

variable {C : CxSh S} {D : CxSh T} {f : Geom T S}

/-- `Hom.term` over fixed base. -/
def Hom.termMap (u : (f.pullCx C).Hom D) (i : ℤ) :
    (f.pullAb (C.term i)).Hom (D.term i) :=
  u.term i

lemma Hom.termMap_app (u : (f.pullCx C).Hom D) (i : ℤ) (p : T.pt) :
    (u.termMap i).app p = (u.app p).f i := rfl

lemma Hom.semilinear_iff_termMap [C.Scalar A] [D.Scalar B]
    (u : (f.pullCx C).Hom D) (σ : A →+* B) :
    u.Semilinear σ ↔ ∀ i, (u.termMap i).Semilinear σ :=
  ⟨fun h i p => h p i, fun h p i => h i p⟩

end CxSh

end OAI.NumberTheory.Transcendence

/-! ### Scalars on schemes -/

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{0}}
variable {A B : Type} [CommRing A] [CommRing B]

/-- Action on a stalk. -/
def spStalk (f : X ⟶ Sp A) (x : X) : A →+* X.𝒪 x :=
  (Pi.evalRingHom X.Os x).comp f.spCoord

lemma spStalk_apply (f : X ⟶ Sp A) (x : X) (a : A) :
    f.spStalk x a = f.spCoord a x := rfl

/-- Action through global sections. -/
def spSections (f : X ⟶ Sp A) : A →+* X.𝒪.Sections :=
  RingSh.intoSections f.spStalk (fun a => Sheets.global_of_regAt
    (fun x => (f.regAt_spCoord a x).to𝒪))

lemma spSections_apply (f : X ⟶ Sp A) (a : A) (x : X) (u : Unit) :
    f.spSections a x u = f.spStalk x a := rfl

/-- Action through sections on an open. -/
def spSec (f : X ⟶ Sp A) (U : X.Opens) : A →+* X.𝒪.Sec U :=
  (X.𝒪.toSec U).comp f.spSections

lemma spSec_apply (f : X ⟶ Sp A) (U : X.Opens) (a : A) (x : X)
    (u : (TopSite X).ptOver U x) : f.spSec U a x u = f.spStalk x a := rfl

lemma comp_spStalk (h : Y ⟶ X) (f : X ⟶ Sp A) (y : Y) (a : A) :
    (h ≫ f).spStalk y a = h.map𝒪 y (f.spStalk (h y) a) :=
  congrFun (h.comp_spCoord f a) y

lemma spStalk_comp_map (f : X ⟶ Sp B) (σ : A →+* B) (x : X) (a : A) :
    (f ≫ Sp.map σ).spStalk x a = f.spStalk x (σ a) :=
  congrFun (f.spCoord_comp_map σ a) x

lemma comp_spSections (h : Y ⟶ X) (f : X ⟶ Sp A) :
    (h ≫ f).spSections = h.map𝒪.sections.comp f.spSections := by
  ext; apply Sheets.Hom.ext; funext p x; exact h.comp_spStalk f _ _

lemma spSections_comp_map (f : X ⟶ Sp B) (σ : A →+* B) :
    (f ≫ Sp.map σ).spSections = f.spSections.comp σ := by
  ext; apply Sheets.Hom.ext; funext p x; exact f.spStalk_comp_map σ _ _

lemma liesOver_spSections {f : X ⟶ Sp A} {g : Y ⟶ Sp B} {h : Y ⟶ X} {σ : A →+* B}
    (e : h ≫ f = g ≫ Sp.map σ) :
    h.map𝒪.LiesOver σ f.spSections g.spSections := by
  unfold RingSh.Map.LiesOver
  rw [← comp_spSections, e, spSections_comp_map]

lemma comp_spSec (h : Y ⟶ X) (f : X ⟶ Sp A)
    {V : Y.Opens} {U : X.Opens} (e : V ≤ h ⁻¹ᵁ U) :
    (h ≫ f).spSec V = (h.map𝒪.appLE e).comp (f.spSec U) := by
  ext; apply Sheets.Hom.ext; funext p x; exact h.comp_spStalk _ _ _

lemma spSec_comp_map (f : X ⟶ Sp B) (σ : A →+* B) (U : X.Opens) :
    (f ≫ Sp.map σ).spSec U = (f.spSec U).comp σ := by
  ext; apply Sheets.Hom.ext; funext p x; exact f.spStalk_comp_map σ _ _

lemma spSec_eq (f : X ⟶ Sp A) (U : X.Opens) (a : A) :
    f.spSec U a = X.secEquiv U (f.appLE ⊤ U le_top (Sp.global a)) := by
  apply Sheets.Hom.ext; funext x hx
  rw [spSec_apply, spStalk_apply, spCoord_def, rawMap_apply, Sp.raw_eq_germ]
  erw [mapOs_germOs]
  exact (X.germOs_res (homOfLE (show U ≤ f ⁻¹ᵁ ⊤ from le_top)) x hx.down _).symm

end AlgebraicGeometry.Scheme.Hom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
section

/-!
# Base change on sections

* `ModSh.Map.isBC_app_affine`: base change on modules of sections
  over affine opens, for arbitrary base change of affine base.
* `ModSh.Map.isBC_app_flat`, `ModSh.Map.isBC_sections_flat`: flat
  base change for sections of a quasi-coherent module over qcqs.
* `ModSh.FlatOver`, including flatness of sections over affine opens.
* `QC.mv_binary`: induction on a qcqs open.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace IsBC

universe u

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]

/-- For a pushout square with top map `σ` and bottom map `τ`,
base change along `τ` implies base change along `σ`. -/
lemma restrict_pushout {σ : R →+* S} {τ : A →+* B} {α : R →+* A} {β : S →+* B}
    {i : M → N} (hi : IsBC τ i)
    (h : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom α)
      (CommRingCat.ofHom β) (CommRingCat.ofHom τ)) :
    letI := Module.compHom M α
    letI := Module.compHom N β
    IsBC σ i := by
  let := σ.toAlgebra
  let := α.toAlgebra
  let := β.toAlgebra
  let := τ.toAlgebra
  let := (β.comp σ).toAlgebra
  have : IsScalarTower R S B := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R A B := .of_algebraMap_eq (fun r =>
    CategoryTheory.congr_fun h.w r)
  have : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp h
  let := Module.compHom M α
  let := Module.compHom N β
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower S B N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

  change IsBC (algebraMap A B) i at hi
  apply IsBC.of_equiv ((Algebra.IsPushout.cancelBaseChange R S A B M).symm.trans
      (hi.equiv.restrictScalars S))
  intro x
  rw [LinearEquiv.trans_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]
  exact hi.equiv_apply _

end IsBC

namespace QC

/-- Mayer–Vietoris induction: a property of open sets, stable under binary gluing
including a hypothesis on the intersection, need only be checked on affines. -/
lemma mv_binary {X : Scheme.{0}} {U : X.Opens} (P : X.Opens → Prop)
    (hc : IsCompact (U : Set X)) (hs : IsQuasiSeparated (U : Set X))
    (aff : ∀ V ≤ U, IsAffineOpen V → P V)
    (sup : ∀ V W : X.Opens, P V → P W → P (V ⊓ W) → P (V ⊔ W)) : P U := by
  have aux (D : X.Opens) (d : D ≤ U) (a : IsAffineOpen D)
      (V : X.Opens) (c : IsCompact (V : Set X)) :
      V ≤ D → ∀ W ≤ D, IsAffineOpen W → P (V ⊓ W) := by
    refine compact_open_induction_on V c ?_ ?_
    · intro _ W _ _
      rw [bot_inf_eq]
      exact aff _ bot_le (isAffineOpen_bot _)
    · rintro V _ ⟨B, b⟩ ih h W w hw
      change V ⊔ B ≤ D at h
      change P ((V ⊔ B) ⊓ W)
      obtain ⟨v, bD⟩ := sup_le_iff.mp h
      have hb : IsAffineOpen (B ⊓ W) :=
        (isAffineHom_diagonal_iff (f := 𝟙 X)).mp inferInstance D a B bD W w b hw
      have le := (inf_le_left (b := W)).trans bD
      rw [inf_sup_right]
      refine sup _ _ (ih v _ w hw) (aff _ (le.trans d) hb) ?_
      rw [inf_assoc, inf_eq_right.mpr (inf_le_right (a := B))]
      exact ih v _ le hb
  suffices ∀ V : X.Opens, IsCompact (V : Set X) → V ≤ U → P V from this U hc le_rfl
  intro V c
  refine compact_open_induction_on V c (fun _ => aff _ bot_le (isAffineOpen_bot _)) ?_
  rintro V c ⟨W, a⟩ ih h
  obtain ⟨v, w⟩ := sup_le_iff.mp (show V ⊔ W ≤ U from h)
  apply sup V W (ih v) (aff W w a)
  have hc' : IsCompact ((V ⊓ W : X.Opens) : Set X) :=
    hs _ _ v V.isOpen c w W.isOpen a.isCompact
  simpa only [inf_assoc, inf_idem] using aux W w a _ hc' inf_le_right W le_rfl a

end QC

variable {A B : Type} [CommRing A] [CommRing B]

namespace QC
variable {X Y : Scheme.{0}} {U : X.Opens}
variable {σ : A →+* B} {f : X ⟶ Sp A} {g : Y ⟶ Sp B} {p : Y ⟶ X}

private lemma commute_spSec (f : X ⟶ Sp A) (U : X.Opens) :
    f.appLE ⊤ U le_top ≫ (X.secEquiv U).toCommRingCatIso.hom =
      (Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom (f.spSec U) := by
  apply ConcreteCategory.hom_ext
  intro a
  change X.secEquiv U _ = f.spSec U (Sp.global.symm a)
  rw [Scheme.Hom.spSec_eq, RingEquiv.apply_symm_apply]
  rfl

lemma affine_base_change (h : IsPullback p g f (Sp.map σ)) (hU : IsAffineOpen U) :
    IsAffineOpen (p ⁻¹ᵁ U) :=
  letI : IsAffineHom p := MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  IsAffineHom.isAffine_preimage U hU

lemma isPushoutSp (h : IsPullback p g f (Sp.map σ)) (hU : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom (f.spSec U))
      (CommRingCat.ofHom (g.spSec (p ⁻¹ᵁ U))) (CommRingCat.ofHom (p.map𝒪.app U)) := by
  have po := (isIso_pushoutSection_iff h (UT := ⊤) (US := ⊤) (UX := U) le_top le_top
    (UY := p ⁻¹ᵁ U) (by simp)).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hU)

  refine po.flip.of_iso (Scheme.ΓSpecIso (.of A)) (Scheme.ΓSpecIso (.of B))
    (X.secEquiv U).toCommRingCatIso (Y.secEquiv (p ⁻¹ᵁ U)).toCommRingCatIso
    ?_ (commute_spSec _ _) (commute_spSec _ _) ?_
  · rw [show (Sp.map σ).appLE ⊤ ⊤ le_top = _ from
        (Sp.map σ).appLE_eq_app (U := ⊤)]
    exact Scheme.ΓSpecIso_naturality _
  · rw [p.appLE_eq_app]
    exact ConcreteCategory.hom_ext _ _ (p.secEquiv_app U)

end QC

/-! ### The first part of Mayer–Vietoris -/

lemma Sheets.glue_two {T : Type} [TopologicalSpace T] {F : T → Type*} [∀ x, Zero (F x)]
    {a : TopSheets F} {U V : Opens T} (s : a.Sec U) (t : a.Sec V)
    (h : ∀ x (hx : x ∈ U) (hy : x ∈ V), s x ⟨hx⟩ = t x ⟨hy⟩) :
    ∃ w : a.Sec (U ⊔ V), w.res (homOfLE le_sup_left) = s ∧ w.res (homOfLE le_sup_right) = t := by
  classical
  let r (x : T) := if x ∈ U then s.extend x else t.extend x
  have hs (x : T) (hx : x ∈ U) : r x = s.extend x := ite_eq_left hx
  have ht (x : T) (hx : x ∈ V) : r x = t.extend x := by
    by_cases hx' : x ∈ U
    · rw [hs x hx', s.extend_of_mem hx', t.extend_of_mem hx]; exact h x _ _
    exact ite_eq_right hx'
  have hr : a.RegOn ((U ⊔ V : Opens T) : Set T) r := by
    rintro x (hx | hx)
    · exact (s.regOn_extend hx).congr ((U.isOpen.eventually_mem hx).mono
        fun y hy => (hs y hy).symm)
    · exact (t.regOn_extend hx).congr ((V.isOpen.eventually_mem hx).mono
        fun y hy => (ht y hy).symm)
  refine ⟨a.mkSec _ hr.good, ?_, ?_⟩
  · apply Sheets.Hom.ext; funext x hx; exact (hs x hx.down).trans (s.extend_of_mem hx.down)
  · apply Sheets.Hom.ext; funext x hx; exact (ht x hx.down).trans (t.extend_of_mem hx.down)

namespace QC.MV

variable {T : Type} [TopologicalSpace T] (F : AbSh (TopSite T))
variable (A) [F.Scalar A]

def restr {V U : Opens T} (e : V ≤ U) : F.Sec U →ₗ[A] F.Sec V where
  toFun s := s.res (homOfLE e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def glue (U V : Opens T) : F.Sec (U ⊔ V) →ₗ[A] F.Sec U × F.Sec V :=
  (restr A F le_sup_left).prod (restr A F le_sup_right)

def diff (U V : Opens T) : F.Sec U × F.Sec V →ₗ[A] F.Sec (U ⊓ V) :=
  (restr A F inf_le_left).comp (LinearMap.fst ..) -
  (restr A F inf_le_right).comp (LinearMap.snd ..)

lemma glue_inj (U V : Opens T) : Injective (glue A F U V) := by
  intro s t h
  apply Sheets.Hom.ext; funext x hx
  rcases hx.down with hx' | hx'
  · exact congrArg (fun w => w.1 x ⟨hx'⟩) h
  · exact congrArg (fun w => w.2 x ⟨hx'⟩) h

lemma glue_exact (U V : Opens T) : Exact (glue A F U V) (diff A F U V) := by
  intro w
  change restr A F (show U ⊓ V ≤ U from inf_le_left) w.1 - restr A F inf_le_right w.2 = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    obtain ⟨s,h₁,h₂⟩ := Sheets.glue_two w.1 w.2 fun x hx hy =>
      congrArg (fun s : F.Sec (U ⊓ V) => s x ⟨hx,hy⟩) h
    exact ⟨s, Prod.ext h₁ h₂⟩
  · rintro ⟨s,rfl⟩; rfl

/-- Sections on `⊤`. -/
def all : F.Sections ≃ₗ[A] F.Sec ⊤ where
  toFun s := F.sheets.mkSec _ (s.isGlobal _)
  invFun s := F.sheets.mkGlobal (fun x => s x ⟨trivial⟩)
    (Sheets.global_of_regAt fun _ =>
      (s.regOn_extend trivial).congr (Eventually.of_forall fun _ => s.extend_of_mem trivial))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end QC.MV

/-! ### Base change on sections -/

namespace ModSh.Map
open OAI.NumberTheory.Transcendence.QC

variable {X Y : Scheme.{0}} {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
variable {σ : A →+* B} {f : X ⟶ Sp A} {g : Y ⟶ Sp B} {p : Y ⟶ X}

/-- For a commutative square, semilinearity on sections over opens. -/
def spApp (w : p ≫ f = g ≫ Sp.map σ) (u : Map p.map𝒪 M N) (U : X.Opens) :
    letI := Module.compHom (M.Sec U) (f.spSec U)
    letI := Module.compHom (N.Sec (p ⁻¹ᵁ U)) (g.spSec (p ⁻¹ᵁ U))
    M.Sec U →ₛₗ[σ] N.Sec (p ⁻¹ᵁ U) :=
  letI := Module.compHom (M.Sec U) (f.spSec U)
  letI := Module.compHom (N.Sec (p ⁻¹ᵁ U)) (g.spSec (p ⁻¹ᵁ U))
  { (u.app U).toAddMonoidHom with
    map_smul' := fun a s => by
      apply Sheets.Hom.ext; funext y hy
      change u y ((f.spSections a) (p y) () • s (p y) ⟨hy.down⟩) =
        g.spSections (σ a) y () • u y (s (p y) ⟨hy.down⟩)
      rw [LinearMap.map_smulₛₗ, (Scheme.Hom.liesOver_spSections w).stalk] }

/-- Base change on affine sections for any base change of affine base. -/
lemma isBC_app_affine (h : IsPullback p g f (Sp.map σ)) (u : Map p.map𝒪 M N)
    {U : X.Opens} (hU : IsAffineOpen U)
    (hm : ∀ x ∈ U, M.QCAt x) (hu : ∀ y, p y ∈ U → IsBC (p.map𝒪 y) (u y)) :
    letI := Module.compHom (M.Sec U) (f.spSec U)
    letI := Module.compHom (N.Sec (p ⁻¹ᵁ U)) (g.spSec (p ⁻¹ᵁ U))
    IsBC σ (show M.Sec U → N.Sec (p ⁻¹ᵁ U) from u.app U) :=
  have hc := ((secModels_iff_qcAt hU).mpr hm).isBC_appLE
    (affine_base_change h hU).affineData u le_rfl hu
  IsBC.restrict_pushout hc (isPushoutSp h hU)

/-- Base change on sections over any qcqs open. -/
lemma isBC_app_flat (h : IsPullback p g f (Sp.map σ)) (u : Map p.map𝒪 M N)
    (hσ : σ.Flat) {U : X.Opens}
    (hc : IsCompact (U : Set X)) (hs : IsQuasiSeparated (U : Set X))
    (hm : ∀ x ∈ U, M.QCAt x) (hu : ∀ y, p y ∈ U → IsBC (p.map𝒪 y) (u y)) :
    letI := Module.compHom (M.Sec U) (f.spSec U)
    letI := Module.compHom (N.Sec (p ⁻¹ᵁ U)) (g.spSec (p ⁻¹ᵁ U))
    IsBC σ (show M.Sec U → N.Sec (p ⁻¹ᵁ U) from u.app U) := by
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  let i (V : X.Opens) : M.ab.Sec V →ₛₗ[σ] N.ab.Sec (p ⁻¹ᵁ V) := u.spApp h.w V
  refine mv_binary (fun V => IsBC σ (i V)) hc hs ?_ ?_
  · intro V le a
    exact u.isBC_app_affine h a (fun x hx => hm _ (le hx)) (fun y hy => hu _ (le hy))
  intro V W hV hW hVW
  let P := p ⁻¹ᵁ V
  let Q := p ⁻¹ᵁ W
  let j : M.ab.Sec V × M.ab.Sec W →ₛₗ[σ] N.ab.Sec P × N.ab.Sec Q :=
    (hV.prod hW).linearMap
  refine IsBC.of_left_exact (MV.glue A M.ab V W) (MV.diff A M.ab V W)
    (MV.glue B N.ab P Q) (MV.diff B N.ab P Q) (i _) j (i (V ⊓ W))
    hσ (fun _ => rfl) ?_ (MV.glue_exact _ _ _ _) (MV.glue_inj _ _ _ _)
    (MV.glue_exact _ _ _ _) (MV.glue_inj _ _ _ _) (hV.prod hW) hVW
  intro w
  apply Sheets.Hom.ext; funext y hy
  exact (map_sub (u y) (w.1 (p y) ⟨hy.down.1⟩) (w.2 (p y) ⟨hy.down.2⟩)).symm

/-- Flat base change on global sections. -/
lemma isBC_sections_flat [CompactSpace X] [QuasiSeparatedSpace X]
    (h : IsPullback p g f (Sp.map σ)) (u : Map p.map𝒪 M N)
    (hσ : σ.Flat) (hm : M.QC) (hu : ∀ y, IsBC (p.map𝒪 y) (u y)) :
    letI := Module.compHom M.Sections f.spSections
    letI := Module.compHom N.Sections g.spSections
    IsBC σ u.sections := by
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  have top : IsBC σ (show M.ab.Sec ⊤ → N.ab.Sec ⊤ from u.app ⊤) :=
    u.isBC_app_flat h hσ (U := ⊤) isCompact_univ isQuasiSeparated_univ
      (fun _ _ => hm _) (fun _ _ => hu _)
  exact (IsBC.of_linearEquiv (MV.all B N.ab).symm).comp
    (top.comp (IsBC.of_linearEquiv (MV.all A M.ab)))

end ModSh.Map

/-! ### Relative flatness -/

variable {X : Scheme.{0}} {U : X.Opens}

lemma flat_spSec (f : X ⟶ Sp A)
    [Flat f] (hU : IsAffineOpen U) : (f.spSec U).Flat := by
  have e : f.spSec U = (X.secEquiv U).toRingHom.comp
      ((f.appLE ⊤ U le_top).hom.comp Sp.global.toRingHom) :=
    RingHom.ext (f.spSec_eq U)
  rw [e]
  exact ((RingHom.Flat.of_bijective Sp.global.bijective).comp
    (f.flat_appLE (isAffineOpen_top _) hU _)).comp
    (.of_bijective (X.secEquiv U).bijective)

lemma flat_spStalk (f : X ⟶ Sp A)
    [Flat f] (x : X) : (f.spStalk x).Flat := by
  obtain ⟨U,hU,hx,-⟩ := ModSh.exists_affine (x := x) univ_mem
  exact (flat_spSec f hU).comp (hU.affineData.germ_flat x ⟨hx⟩)

namespace ModSh

/-- Flat over the affine base, stalkwise. -/
def FlatOver (M : ModSh X.𝒪) (f : X ⟶ Sp A) : Prop :=
  ∀ x : X, letI := Module.compHom (M x) (f.spStalk x); Module.Flat A (M x)

variable {M : ModSh X.𝒪} {f : X ⟶ Sp A}

lemma flatOver_of_flat (f : X ⟶ Sp A) [Flat f]
    (h : ∀ x : X, Module.Flat (X.𝒪 x) (M x)) : M.FlatOver f := by
  intro x
  let := (f.spStalk x).toAlgebra
  let := Module.compHom (M x) (f.spStalk x)
  have : IsScalarTower A (X.𝒪 x) (M x) := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat A (X.𝒪 x) := flat_spStalk f x
  exact Module.Flat.trans A (X.𝒪 x) (M x)

lemma VB.flatOver (h : M.VB) (f : X ⟶ Sp A) [Flat f] : M.FlatOver f := by
  apply flatOver_of_flat
  intro x
  have := (h x).free
  infer_instance

lemma FlatOver.flat_sec (h : M.FlatOver f) (hq : M.QC) (hu : IsAffineOpen U) :
    letI := Module.compHom (M.Sec U) (f.spSec U)
    Module.Flat A (M.Sec U) := by
  let x (p : Ideal (X.𝒪.Sec U)) [p.IsMaximal] :=
    hu.affineData.toSpec.symm ⟨p, inferInstance⟩
  let := (f.spSec U).toAlgebra
  let := Module.compHom (M.Sec U) (f.spSec U)
  have : IsScalarTower A (X.𝒪.Sec U) (M.Sec U) :=
    .of_algebraMap_smul fun _ _ => rfl
  let (x : X) := Module.compHom (M x) (f.spStalk x)
  let := M.germModule U
  have (x : U) : IsScalarTower A (X.𝒪.Sec U) (M x) :=
    .of_algebraMap_smul fun _ _ => rfl
  have loc (p : Ideal (X.𝒪.Sec U)) [p.IsMaximal] :
      IsLocalizedModule p.primeCompl (M.germLinear U (x p)) := by
    have e : (hu.affineData.toSpec (x p)).asIdeal = p :=
      congrArg PrimeSpectrum.asIdeal (hu.affineData.toSpec.apply_symm_apply _)
    simpa only [e] using (secModels_iff_loc hu.affineData).mp (hq.secModels hu) (x p)
  exact @Module.flat_of_isLocalized_maximal A (X.𝒪.Sec U) _ _ _ (M.Sec U) _ _ _ _
    (fun p _ => M (x p)) _ _ _ _ (fun p _ => M.germLinear U (x p)) loc (fun p _ => h (x p))

end ModSh
end OAI.NumberTheory.Transcendence

end
end
end
