import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part012Arrow
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part094LogSch

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Point.CartNat
section

/-!
# Base change for SFT diagrams

Convenience wrappers for diagrams used e.g. in measurements (§M).
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u v w
variable {J : Type w} [Category.{v} J] {S T U : Scheme.{u}}

/-- Base-change arrow between diagrams. -/
structure CartNat (f : S ⟶ T) (F : J ⥤ SFT S) (G : J ⥤ SFT T) where
  app (j : J) : Cart f (F.obj j) (G.obj j)
  comm {j k : J} (h : j ⟶ k) : (app j).Comm (app k) (F.map h) (G.map h)

/-- Base change the diagram. -/
abbrev baseChangeDiag (G : J ⥤ SFT T) (f : S ⟶ T) : J ⥤ SFT S :=
  G ⋙ baseChangeFunctor f

def cartNat (G : J ⥤ SFT T) (f : S ⟶ T) : CartNat f (baseChangeDiag G f) G where
  app _ := cart _ _
  comm _ := comm_baseChange _ _

@[simp] lemma cartNat_app (G : J ⥤ SFT T) (f : S ⟶ T) (j : J) :
    (cartNat G f).app j = cart (G.obj j) f := rfl

namespace CartNat

variable {F F' : J ⥤ SFT S} {G G' : J ⥤ SFT T} {H : J ⥤ SFT U}
  {f : S ⟶ T} {g : T ⟶ U}

def toNat (a : CartNat f F G) : (F ⋙ forget S) ⟶ G ⋙ forget T where
  app j := (a.app j).hom
  naturality _ _ h := a.comm h

@[simp] lemma toNat_app (a : CartNat f F G) (j) : a.toNat.app j = (a.app j).hom := rfl

lemma naturality (a : CartNat f F G) {j k} (h : j ⟶ k) :
    (F.map h).hom ≫ (a.app k).hom = (a.app j).hom ≫ (G.map h).hom :=
  a.comm h

def id (F : J ⥤ SFT S) : CartNat (𝟙 S) F F where
  app _ := Cart.id _
  comm _ := Cart.comm_refl _

def comp (a : CartNat f F G) (b : CartNat g G H) : CartNat (f ≫ g) F H where
  app j := (a.app j).comp (b.app j)
  comm h := (a.comm h).trans (b.comm h)

def cast (a : CartNat f F G) {f' : S ⟶ T} (e : f = f') : CartNat f' F G where
  app j := (a.app j).cast e
  comm h := (a.comm h).cast e

def liftMap (a : CartNat f F G) (a' : CartNat f F' G') (h : G ⟶ G') : F ⟶ F' where
  app j := (a.app j).liftMap (a'.app j) (h.app j)
  naturality j k l := by
    apply (a'.app k).hom_ext
    rw [comp_hom, comp_hom, Category.assoc, Cart.liftMap_hom, ← Category.assoc,
      naturality, Category.assoc, Category.assoc, naturality, ← Category.assoc
        ((a.app j).liftMap (a'.app j) (h.app j)).hom,
      Cart.liftMap_hom, Category.assoc, ← comp_hom, ← comp_hom, h.naturality]

/-- Isomorphism between two pullbacks of the same diagram. -/
def iso (a : CartNat f F G) (b : CartNat f F' G) : F ≅ F' where
  hom := a.liftMap b (𝟙 _)
  inv := b.liftMap a (𝟙 _)
  hom_inv_id := by
    ext j : 2
    exact ((a.app j).iso (b.app j)).hom_inv_id
  inv_hom_id := by
    ext j : 2
    exact ((a.app j).iso (b.app j)).inv_hom_id

@[simp] lemma iso_app (a : CartNat f F G) (b : CartNat f F' G) (j : J) :
    (a.iso b).app j = (a.app j).iso (b.app j) := rfl

lemma iso_hom (a : CartNat f F G) (b : CartNat f F' G) (j : J) :
    ((a.iso b).hom.app j).hom ≫ (b.app j).hom = (a.app j).hom :=
  Cart.iso_hom _ _

lemma iso_inv (a : CartNat f F G) (b : CartNat f F' G) (j : J) :
    ((a.iso b).inv.app j).hom ≫ (a.app j).hom = (b.app j).hom :=
  Cart.iso_inv _ _

end CartNat
end AlgebraicGeometry.SFT

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Frob.Units
section

/-!
# From schemes over a base to log families

* `LogFam.ofOver` and `ofSFT` put trivial log structures on schemes.
* `LogFam.DMap.ofOver`, `LogFam.DMap.ofSFT`, `SFT.CartNat.units` lift diagram maps.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LogFam

open LogSch

variable {S T : Scheme.{0}}

/-- Trivial-log functor. -/
def ofOver (S : Scheme.{0}) : Over S ⥤ LogFam (units S) where
  obj X := ⟨units X.left, unitsMap X.hom⟩
  map f := homMk (unitsMap f.left) (toUnits_ext (Over.w f))
  map_id _ := hom_ext (unitsMap_id _)
  map_comp _ _ := hom_ext (unitsMap_comp ..)

def forgetOver (S : Scheme.{0}) : SFT S ⥤ Over S where
  obj X := Over.mk X.π
  map f := Over.homMk f.hom f.over
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

/-- Trivial-log functor on SFT. -/
def ofSFT (S : Scheme.{0}) : SFT S ⥤ LogFam (units S) where
  obj X := ⟨units X.X, unitsMap X.π⟩
  map f := homMk (unitsMap f.hom) (toUnits_ext f.over)
  map_id _ := hom_ext (unitsMap_id _)
  map_comp _ _ := hom_ext (unitsMap_comp ..)

lemma forgetOver_comp (S : Scheme.{0}) : forgetOver S ⋙ ofOver S = ofSFT S := rfl

@[simp] lemma ofOver_total (X : Over S) :
    ((ofOver S).obj X).total = units X.left := rfl
@[simp] lemma ofOver_π (X : Over S) :
    ((ofOver S).obj X).π = unitsMap X.hom := rfl
@[simp] lemma ofOver_map {X Y : Over S} (f : X ⟶ Y) :
    ((ofOver S).map f).hom = unitsMap f.left := rfl

@[simp] lemma ofSFT_total (X : SFT S) :
    ((ofSFT S).obj X).total = units X.X := rfl
@[simp] lemma ofSFT_π (X : SFT S) :
    ((ofSFT S).obj X).π = unitsMap X.π := rfl
@[simp] lemma ofSFT_map {X Y : SFT S} (f : X ⟶ Y) :
    ((ofSFT S).map f).hom = unitsMap f.hom := rfl

variable {J : Type*} [Category* J]

namespace DMap
lemma ext {S T : LogSch} {F : J ⥤ LogFam S} {G : J ⥤ LogFam T} {f : S ⟶ T}
    {a b : DMap F G f} (h : a.app = b.app) : a = b := by cases a; cases b; congr
section

variable {B : LogSch} {F : J ⥤ LogFam B}

def underlying (F : J ⥤ LogFam B) : J ⥤ Scheme :=
  (F ⋙ LogFam.forget B) ⋙ LogSch.forget

/-- The natural transformation of underlying schemes. -/
def baseNat {C : LogSch} {u : B ⟶ C} {G : J ⥤ LogFam C} (f : DMap F G u) :
    underlying F ⟶ underlying G :=
  Functor.whiskerRight f.total LogSch.forget

@[simp] lemma baseNat_app {C : LogSch} {u : B ⟶ C} {G : J ⥤ LogFam C}
    (f : DMap F G u) (j : J) : f.baseNat.app j = (f.app j).hom.hom := rfl

variable {u : B ⟶ units T} {G : J ⥤ Over T}

def toOver (f : underlying F ⟶ G ⋙ Over.forget T)
    (e : ∀ j, f.app j ≫ (G.obj j).hom = (F.obj j).π.hom ≫ u.hom) :
    DMap F (G ⋙ LogFam.ofOver T) u where
  app j := ⟨toUnits _ (f.app j), toUnits_ext (e j)⟩
  naturality h := toUnits_ext (f.naturality h)

@[simp] lemma toOver_app (f : underlying F ⟶ G ⋙ Over.forget T)
    (e) (j : J) :
    ((toOver (u := u) f e).app j).hom = toUnits _ (f.app j) := rfl

lemma ext_toOver {f g : DMap F (G ⋙ LogFam.ofOver T) u}
    (h : ∀ j, (f.app j).hom.hom = (g.app j).hom.hom) : f = g :=
  DMap.ext (funext fun j => Map.ext (toUnits_ext (h j)))

end

variable (u : S ⟶ T)

section
variable {F : J ⥤ Over S} {G : J ⥤ Over T}

def ofOver (f : F ⋙ Over.forget S ⟶ G ⋙ Over.forget T)
    (e : ∀ j, f.app j ≫ (G.obj j).hom = (F.obj j).hom ≫ u) :
    DMap (F ⋙ LogFam.ofOver S) (G ⋙ LogFam.ofOver T) (unitsMap u) where
  app j := ⟨unitsMap (f.app j), toUnits_ext (e j)⟩
  naturality h := toUnits_ext (f.naturality h)

@[simp] lemma ofOver_app (f : F ⋙ Over.forget S ⟶ G ⋙ Over.forget T)
    (e) (j : J) :
    ((ofOver u f e).app j).hom = unitsMap (f.app j) := rfl

lemma isBC_ofOver (f : F ⋙ Over.forget S ⟶ G ⋙ Over.forget T)
    (sq : ∀ j, IsPullback (f.app j) (F.obj j).hom (G.obj j).hom u) :
    (ofOver u f (fun j => (sq j).w)).IsBC :=
  ⟨unitsMap_strict u, fun j => ⟨unitsMap_strict _, unitsMap_strict _, sq j⟩⟩

end

variable {F : J ⥤ SFT S} {G : J ⥤ SFT T}

def ofSFT (f : F ⋙ SFT.forget S ⟶ G ⋙ SFT.forget T)
    (e : ∀ j, f.app j ≫ (G.obj j).π = (F.obj j).π ≫ u) :
    DMap (F ⋙ LogFam.ofSFT S) (G ⋙ LogFam.ofSFT T) (unitsMap u) :=
  ofOver u (F := F ⋙ forgetOver S) (G := G ⋙ forgetOver T) f e

@[simp] lemma ofSFT_app (f : F ⋙ SFT.forget S ⟶ G ⋙ SFT.forget T)
    (e) (j : J) :
    ((ofSFT u f e).app j).hom = unitsMap (f.app j) := rfl

lemma isBC_ofSFT (f : F ⋙ SFT.forget S ⟶ G ⋙ SFT.forget T)
    (sq : ∀ j, IsPullback (f.app j) (F.obj j).π (G.obj j).π u) :
    (ofSFT u f (fun j => (sq j).w)).IsBC :=
  isBC_ofOver u (F := F ⋙ forgetOver S) (G := G ⋙ forgetOver T) f sq

end DMap
end OAI.NumberTheory.Transcendence.LogFam

namespace AlgebraicGeometry.SFT.CartNat

open OAI.NumberTheory.Transcendence LogSch LogFam

variable {S T : Scheme.{0}} {J : Type*} [Category* J]
    {u : S ⟶ T} {F : J ⥤ SFT S} {G : J ⥤ SFT T} (c : CartNat u F G)

/-- Strict log base change induced by cartesian base change of schemes. -/
def units : DMap (F ⋙ ofSFT S) (G ⋙ ofSFT T) (unitsMap u) :=
  .ofSFT u c.toNat (fun j => (c.app j).overBase)

@[simp] lemma units_app (j : J) :
    (c.units.app j).hom = unitsMap (c.app j).hom := rfl

lemma isBC_units : c.units.IsBC :=
  DMap.isBC_ofSFT u c.toNat (fun j => (c.app j).pb)

end AlgebraicGeometry.SFT.CartNat

end
end
end
