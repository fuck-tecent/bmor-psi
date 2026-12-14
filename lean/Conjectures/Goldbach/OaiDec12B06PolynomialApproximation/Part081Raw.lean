import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part013Cx
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part035Coalgebra
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part069DiagramRG

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Deep.CDGASh.Diagram
section

/-!
# CDGA coefficients on diagrams

Over a diagram `S` of sites, a `CDGACoeffs S` consists of a sheaf
of CDGAs on each site and compatible (backwards) maps. The API
follows `Coeffs` on the one hand (coefficient complexes) and
`CDGASh` on the other (single site).

Again there are maps over fixed base and arrows bundling the base.
Compatibility equations are naturally phrased as equations of arrows,
so no transports are needed. E.g. `(g.comp f).arrow = ...`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v
variable {J : Type*} [Category* J] {I : Type*} [Category* I]

structure CDGACoeffs (S : Sites.{u} J) where
  obj (i : J) : CDGASh.{u, v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : CDGASh.Map (S.map f) (obj j) (obj i)
  move_id (i : J) : (move (𝟙 i)).arrow = .id _
  move_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    (move (f ≫ g)).arrow = (move f).arrow.comp (move g).arrow

namespace CDGACoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}

/-- Map over a fixed geometric base. -/
structure Map (f : T.Map S) (A : CDGACoeffs S) (B : CDGACoeffs T) where
  app (i : J) : CDGASh.Map (f.app i) (A.obj i) (B.obj i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j).arrow = (app i).arrow.comp (A.move g).arrow

abbrev Hom (A : CDGACoeffs S) (B : CDGACoeffs S) := Map (.id S) A B

/-- Total arrow. -/
structure Arrow (A : CDGACoeffs S) (B : CDGACoeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j) = (app i).comp (A.move g).arrow

variable {A : CDGACoeffs S} {A' : CDGACoeffs S}
  {B : CDGACoeffs T} {B' : CDGACoeffs T}
  {C : CDGACoeffs U} {D : CDGACoeffs V}
variable {f : T.Map S} {g : U.Map T}
lemma Arrow.ext {u v : A.Arrow B} (h : u.app = v.app) : u = v := by
  cases u; cases v; congr
lemma Map.ext {u v : Map f A B} (h : u.app = v.app) : u = v := by
  cases u; cases v; congr

namespace Arrow

def base (u : A.Arrow B) : T.Map S where
  app i := (u.app i).base
  naturality g := congrArg CDGASh.Arrow.base (u.naturality g).symm

def toMap (u : A.Arrow B) : Map u.base A B where
  app i := (u.app i).toMap
  naturality g := u.naturality g

def id (A : CDGACoeffs S) : A.Arrow A where
  app _ := .id _
  naturality _ := by rw [CDGASh.Arrow.comp_id, CDGASh.Arrow.id_comp]

def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  app i := (v.app i).comp (u.app i)
  naturality g := by
    rw [← CDGASh.Arrow.comp_assoc, v.naturality, CDGASh.Arrow.comp_assoc, u.naturality,
      ← CDGASh.Arrow.comp_assoc]

lemma base_app (u : A.Arrow B) (i) : u.base.app i = (u.app i).base := rfl

lemma toMap_app (u : A.Arrow B) (i) : u.toMap.app i = (u.app i).toMap := rfl

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (i) :
    (v.comp u).app i = (v.app i).comp (u.app i) := rfl

lemma id_base : (id A).base = .id _ := rfl

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  Arrow.ext (funext fun _ => CDGASh.Arrow.id_comp _)

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  Arrow.ext (funext fun _ => CDGASh.Arrow.comp_id _)

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  Arrow.ext (funext fun _ => CDGASh.Arrow.comp_assoc ..)

end Arrow

namespace Map

def arrow (u : Map f A B) : A.Arrow B where
  app i := (u.app i).arrow
  naturality g := u.naturality g

lemma arrow_base (u : Map f A B) : u.arrow.base = f := rfl

@[simp] lemma arrow_app (u : Map f A B) (i) :
    u.arrow.app i = (u.app i).arrow := rfl

lemma arrow_injective : Function.Injective (arrow : Map f A B → _) := by
  intro u v e
  exact Map.ext (funext fun i => CDGASh.Map.arrow_injective
    (congrFun (congrArg Arrow.app e) i))

@[simp] lemma arrow_inj {u v : Map f A B} : u.arrow = v.arrow ↔ u = v :=
  arrow_injective.eq_iff

@[simp] lemma toMap_arrow (u : A.Arrow B) : u.toMap.arrow = u := rfl

def id (A : CDGACoeffs S) : A.Hom A := (Arrow.id A).toMap

def comp (v : Map g B C) (u : Map f A B) : Map (f.comp g) A C :=
  (v.arrow.comp u.arrow).toMap

def pre (u : Map f A B) (v : A'.Hom A) : Map f A' B where
  app i := (u.app i).pre (v.app i)
  naturality g := by
    erw [CDGASh.Map.pre_arrow, CDGASh.Map.pre_arrow]
    exact (u.arrow.comp v.arrow).naturality g

def post (u : Map f A B) (v : B.Hom B') : Map f A B' where
  app i := (u.app i).post (v.app i)
  naturality g := by
    erw [CDGASh.Map.post_arrow, CDGASh.Map.post_arrow]
    exact (v.arrow.comp u.arrow).naturality g

lemma id_app (i) : (id A).app i = .id _ := rfl

lemma comp_app (v : Map g B C) (u : Map f A B) (i) :
    (v.comp u).app i = (v.app i).comp (u.app i) := rfl

lemma pre_app (u : Map f A B) (v : A'.Hom A) (i) :
    (u.pre v).app i = (u.app i).pre (v.app i) := rfl

lemma post_app (u : Map f A B) (v : B.Hom B') (i) :
    (u.post v).app i = (u.app i).post (v.app i) := rfl

@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map g B C) (u : Map f A B) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

@[simp] lemma pre_arrow (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).arrow = u.arrow.comp v.arrow :=
  Arrow.ext (funext fun _ => CDGASh.Map.pre_arrow ..)

@[simp] lemma post_arrow (u : Map f A B) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext (funext fun _ => CDGASh.Map.post_arrow ..)

end Map

/-! ## Reindexing -/

def reindex (A : CDGACoeffs S) (F : I ⥤ J) : CDGACoeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move g := A.move (F.map g)
  move_id i := by
    change (A.move (F.map (𝟙 i))).arrow = .id _
    rw [F.map_id, A.move_id]
  move_comp f g := by
    change (A.move (F.map (f ≫ g))).arrow = _
    rw [F.map_comp, A.move_comp]

lemma reindex_obj (A : CDGACoeffs S) (F : I ⥤ J) (i) :
    (A.reindex F).obj i = A.obj (F.obj i) := rfl

lemma reindex_move (A : CDGACoeffs S) (F : I ⥤ J) {i j} (g : i ⟶ j) :
    (A.reindex F).move g = A.move (F.map g) := rfl

def preMap (A : CDGACoeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    Map (S.preMap η) (A.reindex G) (A.reindex F) where
  app i := A.move (η.app i)
  naturality {i j} g := by
    change (A.move (F.map g)).arrow.comp (A.move (η.app j)).arrow =
      (A.move (η.app i)).arrow.comp (A.move (G.map g)).arrow
    rw [← A.move_comp, η.naturality, A.move_comp]

lemma preMap_app (A : CDGACoeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.move (η.app i) := rfl

@[simp] lemma preMap_id (A : CDGACoeffs S) (F : I ⥤ J) :
    (A.preMap (𝟙 F)).arrow = .id _ :=
  Arrow.ext (funext fun _ => A.move_id _)

lemma preMap_comp (A : CDGACoeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (ε : G ⟶ H) :
    (A.preMap (η ≫ ε)).arrow = (A.preMap η).arrow.comp (A.preMap ε).arrow :=
  Arrow.ext (funext fun _ => A.move_comp ..)

def Arrow.reindex (u : A.Arrow B) (F : I ⥤ J) : (A.reindex F).Arrow (B.reindex F) where
  app i := u.app (F.obj i)
  naturality g := u.naturality (F.map g)

lemma Arrow.reindex_app (u : A.Arrow B) (F : I ⥤ J) (i) :
    (u.reindex F).app i = u.app (F.obj i) := rfl

lemma Arrow.pre_naturality (u : A.Arrow B) {F G : I ⥤ J} (η : F ⟶ G) :
    (B.preMap η).arrow.comp (u.reindex G) =
      (u.reindex F).comp (A.preMap η).arrow :=
  Arrow.ext (funext fun i => u.naturality (η.app i))

def Map.reindex (u : Map f A B) (F : I ⥤ J) :
    Map (f.pre F) (A.reindex F) (B.reindex F) :=
  (u.arrow.reindex F).toMap

lemma Map.reindex_app (u : Map f A B) (F : I ⥤ J) (i) :
    (u.reindex F).app i = u.app (F.obj i) := rfl

lemma Map.reindex_arrow (u : Map f A B) (F : I ⥤ J) :
    (u.reindex F).arrow = u.arrow.reindex F := rfl

/-! ## Vertical maps -/

/-- Constructor phrasing compatibility pointwise (rather than as arrows). -/
def vertical (u : ∀ i, (A.obj i).Hom (A'.obj i))
    (h : ∀ {i j} (g : i ⟶ j) p,
      ((A'.move g).app p).comp ((u j).app (S.map g p)) =
      ((u i).app p).comp ((A.move g).app p)) : A.Hom A' where
  app := u
  naturality g := CDGASh.Arrow.ext ((Sites.Map.id S).naturality g).symm fun p =>
    heq_of_eq (h g p)

lemma Map.comm (u : A.Hom A') {i j} (g : i ⟶ j) (p) :
    ((A'.move g).app p).comp ((u.app j).app (S.map g p)) =
    ((u.app i).app p).comp ((A.move g).app p) :=
  eq_of_heq (CDGASh.Arrow.congr_app (u.naturality g) p)

/-- If paths differ only by pre- and post-composition by vertical arrows,
check equality on stalks without transporting. -/
lemma Map.vertical_square (u : A.Hom A') (v : B.Hom B') (i : Map f A B)
    (j : Map f A' B')
    (h : ∀ k p,
      ((v.app k).app p).comp ((i.app k).app p) =
      ((j.app k).app p).comp ((u.app k).app (f.app k p))) :
    v.arrow.comp i.arrow = j.arrow.comp u.arrow := by
  rw [← Map.post_arrow, ← Map.pre_arrow, Map.arrow_inj]
  exact Map.ext (funext fun k => CDGASh.Map.ext (h k))

/-! ## Constant coefficients -/

def const (S : Sites J) (X : CDGA) : CDGACoeffs S where
  obj _ := .const _ X
  move _ := CDGASh.constMap _ (.id X)
  move_id i := CDGASh.Arrow.ext (S.map_id i) fun _ => .rfl
  move_comp f g := CDGASh.Arrow.ext (S.map_comp f g) fun _ => .rfl

lemma const_obj (S : Sites J) (X : CDGA) (i) : (const S X).obj i = .const _ X := rfl

lemma const_move (S : Sites J) (X : CDGA) {i j} (f : i ⟶ j) :
    (const S X).move f = CDGASh.constMap _ (.id X) := rfl

variable {X : CDGA} {Y : CDGA} {Z : CDGA}

def constMap (f : T.Map S) (u : X.Hom Y) : Map f (const S X) (const T Y) where
  app _ := CDGASh.constMap _ u
  naturality g := CDGASh.Arrow.ext (f.naturality g).symm fun _ => .rfl

lemma constMap_app (f : T.Map S) (u : X.Hom Y) (i) :
    (constMap f u).app i = CDGASh.constMap _ u := rfl

@[simp] lemma constMap_id : constMap (.id S) (.id X) = .id _ := rfl

lemma constMap_comp (f : T.Map S) (g : U.Map T) (v : Y.Hom Z) (u : X.Hom Y) :
    constMap (f.comp g) (v.comp u) = (constMap g v).comp (constMap f u) := rfl

end CDGACoeffs

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
section

/-!
# Complex underlying CDGA coefficients

For `CDGASh` and `CDGACoeffs`:

* `A.cx`: the underlying sheaf complex.
* `Arrow.cx` and `Map.cx`: the induced arrow.
* `Map.cxHom` for a vertical map.
* `A.ConstMap R`: a map to degree-zero cycles. Yields
  `scalar : A.cx.Scalar R` and `single`: a complex morphism
  from the constant sheaf on `Cx.single 0 R`.
* `ConstMap.Maps`: compatibility with arrows, implying semilinearity.

Mind that over ℤ this action needn't be definitionally equal to
ordinary integer scalar multiplication. We've used the action
via multiplication here (`CDGA.scalar`). As usual, there is still
*propositional* equality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory
variable {J : Type*} [Category* J]
variable {I : Type*} [Category* I]

/-! ## Complex -/

namespace CDGASh

variable {S : Site} {T : Site} {U : Site}

/-- Complex on the pieces. -/
def cx (A : CDGASh S) : CxSh S where
  stalk p := (A.stalk p).cx
  sheets := A.pieceSheets
  additive := A.pieceSheets_additive
  d_map := A.map_diff

lemma cx_stalk (A : CDGASh S) (p) : A.cx.stalk p = (A.stalk p).cx := rfl

lemma cx_sheets (A : CDGASh S) (i) : A.cx.sheets i = A.pieceSheets i := rfl

variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U}
variable {A' : CDGASh S} {B' : CDGASh T}
variable {f : Geom T S} {g : Geom U T}

namespace Arrow

def cx (u : A.Arrow B) : A.cx.Arrow B.cx where
  base := u.base
  app p := (u.app p).cx
  map := u.toMap.map_piece

lemma cx_app (u : A.Arrow B) (p) : u.cx.app p = (u.app p).cx := rfl

lemma cx_base (u : A.Arrow B) : u.cx.base = u.base := rfl

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).cx = v.cx.comp u.cx := rfl

end Arrow

namespace Map

def cx (u : Map f A B) : A.cx.Arrow B.cx := u.arrow.cx

lemma cx_app (u : Map f A B) (p) : u.cx.app p = (u.app p).cx := rfl

lemma cx_base (u : Map f A B) : u.cx.base = f := rfl

lemma arrow_cx (u : Map f A B) : u.arrow.cx = u.cx := rfl

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (v : Map g B C) (u : Map f A B) :
    (v.comp u).cx = v.cx.comp u.cx := rfl

@[simp] lemma pre_cx (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).cx = u.cx.comp v.cx :=
  congrArg Arrow.cx (u.pre_arrow v)

@[simp] lemma post_cx (u : Map f A B) (v : B.Hom B') :
    (u.post v).cx = v.cx.comp u.cx :=
  congrArg Arrow.cx (u.post_arrow v)

def cxHom (u : A.Hom A') : A.cx.Hom A'.cx where
  app p := (u.app p).cx
  map i := by
    have h := u.map_piece i
    rw [Geom.pull_id] at h
    exact h

lemma cxHom_app (u : A.Hom A') (p) : u.cxHom.app p = (u.app p).cx := rfl

@[simp] lemma cxHom_arrow (u : A.Hom A') : u.cxHom.arrow = u.cx := rfl

end Map

end CDGASh

namespace CDGACoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J}

def cx (A : CDGACoeffs S) : Coeffs S where
  obj i := (A.obj i).cx
  move f := (A.move f).cx.hom
  move_id i := congrArg CDGASh.Arrow.cx (A.move_id i)
  move_comp f g := congrArg CDGASh.Arrow.cx (A.move_comp f g)

lemma cx_obj (A : CDGACoeffs S) (i) : A.cx.obj i = (A.obj i).cx := rfl

lemma cx_map (A : CDGACoeffs S) {i j} (g : i ⟶ j) :
    A.cx.map g = (A.move g).cx := rfl

lemma cx_atPt (A : CDGACoeffs S) {i j} (g : i ⟶ j) (p) :
    A.cx.atPt g p = ((A.move g).app p).cx := rfl

variable {A : CDGACoeffs S} {B : CDGACoeffs T} {C : CDGACoeffs U}
variable {A' : CDGACoeffs S} {B' : CDGACoeffs T}
variable {f : T.Map S} {g : U.Map T}

namespace Arrow

def cx (u : A.Arrow B) : A.cx.Arrow B.cx where
  app i := (u.app i).cx
  naturality f := congrArg CDGASh.Arrow.cx (u.naturality f)

lemma cx_app (u : A.Arrow B) (i) : u.cx.app i = (u.app i).cx := rfl

lemma cx_base (u : A.Arrow B) : u.cx.base = u.base := rfl

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).cx = v.cx.comp u.cx := rfl

end Arrow

namespace Map

def cx (u : Map f A B) : A.cx.Arrow B.cx := u.arrow.cx

lemma cx_app (u : Map f A B) (i) : u.cx.app i = (u.app i).cx := rfl

lemma cx_base (u : Map f A B) : u.cx.base = f := rfl

lemma arrow_cx (u : Map f A B) : u.arrow.cx = u.cx := rfl

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (v : Map g B C) (u : Map f A B) :
    (v.comp u).cx = v.cx.comp u.cx := rfl

@[simp] lemma pre_cx (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).cx = u.cx.comp v.cx :=
  congrArg Arrow.cx (u.pre_arrow v)

@[simp] lemma post_cx (u : Map f A B) (v : B.Hom B') :
    (u.post v).cx = v.cx.comp u.cx :=
  congrArg Arrow.cx (u.post_arrow v)

def cxHom (u : A.Hom A') : A.cx.Hom A'.cx where
  app i := (u.app i).cxHom
  commute f p := congrArg CDGA.Hom.cx (u.comm f p)

lemma cxHom_app (u : A.Hom A') (i) : u.cxHom.app i = (u.app i).cxHom := rfl

@[simp] lemma cxHom_arrow (u : A.Hom A') : u.cxHom.arrow = u.cx := rfl

end Map

lemma reindex_cx (F : I ⥤ J) : (A.reindex F).cx = A.cx.pre F := rfl

lemma preMap_cx {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).cx = A.cx.preMap η := rfl

lemma Map.reindex_cx (u : Map f A B) (F : I ⥤ J) :
    (u.reindex F).cx = u.cx.pre F := rfl

end CDGACoeffs

/-! ## Constant coefficients -/

namespace CDGASh

variable {X : CDGA} {Y : CDGA}
variable {S : Site} {T : Site}

def cxOfConst (S : Site) (X : CDGA) :
    (CxSh.const S X.cx).Hom (const S X).cx where
  app _ := .id _
  map i := by rw [cx_sheets, const_pieceSheets]; exact Sheets.Map.id _

def cxToConst (S : Site) (X : CDGA) :
    (const S X).cx.Hom (CxSh.const S X.cx) where
  app _ := .id _
  map i := by rw [cx_sheets, const_pieceSheets]; exact Sheets.Map.id _

lemma cxOfConst_app (p) : (cxOfConst S X).app p = .id X.cx := rfl
lemma cxToConst_app (p) : (cxToConst S X).app p = .id X.cx := rfl

@[simp] lemma cxOfConst_comp : (cxOfConst S X).comp (cxToConst S X) = .id _ := rfl
@[simp] lemma cxToConst_comp : (cxToConst S X).comp (cxOfConst S X) = .id _ := rfl

lemma cxOfConst_nat (f : Geom T S) (u : X.Hom Y) :
    (constMap f u).cx.comp (cxOfConst S X).arrow =
      (cxOfConst T Y).arrow.comp (.const f u.cx) :=
  CxSh.Arrow.ext (f.id_comp.trans f.comp_id.symm) fun _ => .rfl

lemma cxToConst_nat (f : Geom T S) (u : X.Hom Y) :
    (cxToConst T Y).arrow.comp (constMap f u).cx =
      (CxSh.Arrow.const f u.cx).comp (cxToConst S X).arrow :=
  CxSh.Arrow.ext (f.comp_id.trans f.id_comp.symm) fun _ => .rfl

end CDGASh

namespace CDGACoeffs

variable {X : CDGA} {Y : CDGA}
variable {S : Sites J} {T : Sites J}

def cxOfConst (S : Sites J) (X : CDGA) :
    (Coeffs.const S X.cx).Hom (const S X).cx where
  app _ := CDGASh.cxOfConst _ X
  commute _ _ := rfl

def cxToConst (S : Sites J) (X : CDGA) :
    (const S X).cx.Hom (Coeffs.const S X.cx) where
  app _ := CDGASh.cxToConst _ X
  commute _ _ := rfl

lemma cxOfConst_app (i) : (cxOfConst S X).app i = CDGASh.cxOfConst _ X := rfl
lemma cxToConst_app (i) : (cxToConst S X).app i = CDGASh.cxToConst _ X := rfl

@[simp] lemma cxOfConst_comp : (cxOfConst S X).comp (cxToConst S X) = .id _ := rfl
@[simp] lemma cxToConst_comp : (cxToConst S X).comp (cxOfConst S X) = .id _ := rfl

lemma cxOfConst_nat (f : T.Map S) (u : X.Hom Y) :
    (constMap f u).cx.comp (cxOfConst S X).arrow =
      (cxOfConst T Y).arrow.comp (.const f u.cx) :=
  Coeffs.Arrow.ext (funext fun _ => CDGASh.cxOfConst_nat ..)

lemma cxToConst_nat (f : T.Map S) (u : X.Hom Y) :
    (cxToConst T Y).arrow.comp (constMap f u).cx =
      (Coeffs.Arrow.const f u.cx).comp (cxToConst S X).arrow :=
  Coeffs.Arrow.ext (funext fun _ => CDGASh.cxToConst_nat ..)

end CDGACoeffs

/-! ## Scalar -/

variable {R : Type*} {R' : Type*} {R'' : Type*}
  [CommRing R] [CommRing R'] [CommRing R'']

namespace CDGASh

variable {S : Site} {T : Site} {U : Site}

variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U}
variable {A' : CDGASh S} {B' : CDGASh T}
variable {f : Geom T S} {g : Geom U T}

structure ConstMap (A : CDGASh S) (R : Type*) [CommRing R] where
  app (p : S.pt) : R →+* (A.stalk p).constants
  global (r : R) : A.constants.sheets.Global (fun p => app p r)
lemma ConstMap.ext {u v : A.ConstMap R} (h : u.app = v.app) : u = v := by
  cases u; cases v; congr

namespace ConstMap

variable (c : A.ConstMap R)

lemma global_val (r : R) :
    A.sheets.Global (fun p => (c.app p r).val.val) :=
  A.constants_map.global (c.global r)
local instance constSectionsRing : CommRing A.constants.Sections :=
  (fun X : RingSh S => (inferInstance : CommRing X.Sections)) A.constants
def ofSections (φ : R →+* A.constants.Sections) : A.ConstMap R where
  app p := (A.constants.eval (Sheets.const S Unit) p ()).comp φ
  global r := (φ r).isGlobal

def sections : R →+* A.constants.Sections where
  toFun r := Sheets.mkGlobal _ _ (c.global r)
  map_zero' := Sheets.Hom.ext (funext fun p => funext fun _ => map_zero (c.app p))
  map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (c.app p))
  map_add' _ _ := Sheets.Hom.ext (funext fun p => funext fun _ => map_add (c.app p) _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun p => funext fun _ => map_mul (c.app p) _ _)

@[simp] lemma sections_apply (r) (p) (x) : c.sections r p x = c.app p r := rfl

@[simp] lemma ofSections_app (φ : R →+* A.constants.Sections) (p) (r) :
    (ofSections φ).app p r = φ r p () := rfl

@[simp] lemma ofSections_sections : ofSections c.sections = c := rfl

@[simp] lemma sections_ofSections (φ : R →+* A.constants.Sections) :
    (ofSections φ).sections = φ := rfl

def pre (σ : R' →+* R) : A.ConstMap R' where
  app p := (c.app p).comp σ
  global r := c.global (σ r)

def post (u : A.Arrow B) : B.ConstMap R where
  app p := (u.app p).constants.comp (c.app (u.base p))
  global r := u.toMap.constants.good.global (u.base.pull_global (c.global r))

@[simp] lemma pre_app (σ : R' →+* R) (p) :
    (c.pre σ).app p = (c.app p).comp σ := rfl

@[simp] lemma post_app (u : A.Arrow B) (p) :
    (c.post u).app p = (u.app p).constants.comp (c.app (u.base p)) := rfl

def const (S : Site) {D : CDGA} (φ : R →+* D.constants) :
    (CDGASh.const S D).ConstMap R where
  app _ := φ
  global r _ := Sheets.global_const S (φ r).val.val _

@[simp] lemma const_app {D : CDGA} (φ : R →+* D.constants) (p) :
    (const S φ).app p = φ := rfl

def scalar : A.cx.Scalar R where
  scalar p := (A.stalk p).scalar (c.app p)
  map i r _ _ h := (c.global_val r _).mul (A.map_piece_val i h)

lemma scalar_smul (p) (r : R) {i} (x : (A.cx.stalk p).E i) :
    letI := c.scalar
    (r • x).val = (c.app p r).val.val * x.val := rfl

def single : (CxSh.const S (Cx.single 0 R)).Hom A.cx where
  app p := (A.stalk p).singleMap (c.app p)
  map _ := Sheets.map_from_const (fun x _ => c.global_val (Cx.single.val x) _)

lemma single_app (p) : c.single.app p = (A.stalk p).singleMap (c.app p) := rfl

lemma single_linear :
    letI := c.scalar
    c.single.Linear R :=
  fun p => CDGA.singleMap_linear_base (c.app p)

lemma pre_scalar (σ : R' →+* R) :
    letI := c.scalar
    (c.pre σ).scalar = A.cx.compHom σ := rfl

@[simp] lemma pre_id : c.pre (.id R) = c := rfl

@[simp] lemma post_id : c.post (.id A) = c := rfl

lemma pre_pre (σ : R' →+* R) (τ : R'' →+* R') :
    (c.pre σ).pre τ = c.pre (σ.comp τ) := rfl

lemma post_post (u : A.Arrow B) (v : B.Arrow C) :
    (c.post u).post v = c.post (v.comp u) := rfl

lemma post_pre (u : A.Arrow B) (σ : R' →+* R) :
    (c.post u).pre σ = (c.pre σ).post u := rfl

def Maps (d : B.ConstMap R') (σ : R →+* R') (u : A.Arrow B) : Prop :=
  c.post u = d.pre σ

lemma Maps.id : c.Maps c (.id R) (.id A) := rfl

lemma maps_post (u : A.Arrow B) : c.Maps (c.post u) (.id R) u := rfl

lemma maps_pre (σ : R' →+* R) : (c.pre σ).Maps c σ (.id _) := rfl

variable {c} {d : B.ConstMap R'} {σ : R →+* R'} {u : A.Arrow B}

lemma Maps.comp {e : C.ConstMap R''} {τ : R' →+* R''} {v : B.Arrow C}
    (k : d.Maps e τ v) (h : c.Maps d σ u) :
    c.Maps e (τ.comp σ) (v.comp u) := by
  rw [Maps, ← post_post, h, ← post_pre, k, pre_pre]

lemma maps_iff :
    c.Maps d σ u ↔
      ∀ p r, (u.app p).constants (c.app (u.base p) r) = d.app p (σ r) :=
  ⟨fun h p => DFunLike.congr_fun (congrFun (congrArg app h) p),
   fun h => ConstMap.ext (funext fun p => RingHom.ext (h p))⟩

lemma Maps.app (h : c.Maps d σ u) (p) (r) :
    (u.app p).constants (c.app (u.base p) r) = d.app p (σ r) :=
  maps_iff.mp h p r

lemma Maps.semilinear (h : c.Maps d σ u) :
    letI := c.scalar
    letI := d.scalar
    u.cx.Semilinear σ :=
  fun p => (u.app p).semilinear σ (h.app p)

lemma Maps.linear {d : B.ConstMap R} (h : c.Maps d (.id R) u) :
    letI := c.scalar
    letI := d.scalar
    u.cx.Linear R :=
  h.semilinear

lemma Maps.single (h : c.Maps d σ u) :
    u.cx.comp c.single.arrow =
      d.single.arrow.comp (.const u.base (Cx.single.map 0 σ.toAddMonoidHom)) :=
  CxSh.Arrow.ext (u.base.id_comp.trans u.base.comp_id.symm) fun p =>
    heq_of_eq (CDGA.singleMap_naturality (u.app p) σ (h.app p))

end ConstMap
end CDGASh

namespace CDGACoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J}

variable {A : CDGACoeffs S} {B : CDGACoeffs T} {C : CDGACoeffs U}
variable {A' : CDGACoeffs S} {B' : CDGACoeffs T}
variable {f : T.Map S} {g : U.Map T}

structure ConstMap (A : CDGACoeffs S) (R : Type*) [CommRing R] where
  app (i : J) : (A.obj i).ConstMap R
  naturality {i j} (f : i ⟶ j) : (app j).Maps (app i) (.id R) (A.move f).arrow
lemma ConstMap.ext {u v : A.ConstMap R} (h : u.app = v.app) : u = v := by
  cases u; cases v; congr

namespace ConstMap

variable (c : A.ConstMap R)

def pre (σ : R' →+* R) : A.ConstMap R' where
  app i := (c.app i).pre σ
  naturality f := CDGASh.ConstMap.maps_iff.mpr fun p r => (c.naturality f).app p (σ r)

def post (u : A.Arrow B) : B.ConstMap R where
  app i := (c.app i).post (u.app i)
  naturality f := by
    rw [CDGASh.ConstMap.Maps, CDGASh.ConstMap.post_post, u.naturality,
      ← CDGASh.ConstMap.post_post, c.naturality f]
    rfl

def reindex (F : I ⥤ J) : (A.reindex F).ConstMap R where
  app i := c.app (F.obj i)
  naturality f := c.naturality (F.map f)

@[simp] lemma pre_app (σ : R' →+* R) (i) : (c.pre σ).app i = (c.app i).pre σ := rfl
@[simp] lemma post_app (u : A.Arrow B) (i) : (c.post u).app i = (c.app i).post (u.app i) := rfl

lemma reindex_app (F : I ⥤ J) (i) : (c.reindex F).app i = c.app (F.obj i) := rfl

def const (S : Sites J) {D : CDGA} (φ : R →+* D.constants) :
    (CDGACoeffs.const S D).ConstMap R where
  app _ := .const _ φ
  naturality _ := rfl

@[simp] lemma const_app {D : CDGA} (φ : R →+* D.constants) (i) :
    (const S φ).app i = .const _ φ := rfl

def scalar : A.cx.Scalar R where
  scalar i := (c.app i).scalar
  linear f := (c.naturality f).linear

lemma scalar_app (i) :
    @Coeffs.Scalar.scalar _ _ _ _ _ _ c.scalar i = (c.app i).scalar := rfl

lemma reindex_scalar (F : I ⥤ J) :
    letI := c.scalar
    (c.reindex F).scalar = (inferInstance : (A.cx.pre F).Scalar R) := rfl

def single : (Coeffs.const S (Cx.single 0 R)).Hom A.cx where
  app i := (c.app i).single
  commute f p := CDGA.singleMap_naturality ((A.move f).app p) (.id R) ((c.naturality f).app p)

lemma single_app (i) : c.single.app i = (c.app i).single := rfl

lemma reindex_single (F : I ⥤ J) : (c.reindex F).single = c.single.pre F := rfl

lemma single_linear :
    letI := c.scalar
    c.single.Linear R :=
  fun i => (c.app i).single_linear

lemma pre_scalar (σ : R' →+* R) :
    letI := c.scalar
    (c.pre σ).scalar = A.cx.compHom σ := rfl

@[simp] lemma pre_id : c.pre (.id R) = c := rfl

@[simp] lemma post_id : c.post (.id A) = c := rfl

lemma pre_pre (σ : R' →+* R) (τ : R'' →+* R') :
    (c.pre σ).pre τ = c.pre (σ.comp τ) := rfl

lemma post_post (u : A.Arrow B) (v : B.Arrow C) :
    (c.post u).post v = c.post (v.comp u) := rfl

lemma post_pre (u : A.Arrow B) (σ : R' →+* R) :
    (c.post u).pre σ = (c.pre σ).post u := rfl

def Maps (d : B.ConstMap R') (σ : R →+* R') (u : A.Arrow B) : Prop :=
  c.post u = d.pre σ

lemma Maps.id : c.Maps c (.id R) (.id A) := rfl

lemma maps_post (u : A.Arrow B) : c.Maps (c.post u) (.id R) u := rfl

lemma maps_pre (σ : R' →+* R) : (c.pre σ).Maps c σ (.id _) := rfl

variable {c} {d : B.ConstMap R'} {σ : R →+* R'} {u : A.Arrow B}

lemma Maps.comp {e : C.ConstMap R''} {τ : R' →+* R''} {v : B.Arrow C}
    (k : d.Maps e τ v) (h : c.Maps d σ u) :
    c.Maps e (τ.comp σ) (v.comp u) := by
  rw [Maps, ← post_post, h, ← post_pre, k, pre_pre]

lemma maps_iff : c.Maps d σ u ↔ ∀ i, (c.app i).Maps (d.app i) σ (u.app i) :=
  ⟨fun h i => congrFun (congrArg app h) i, fun h => ConstMap.ext (funext h)⟩

lemma Maps.app (h : c.Maps d σ u) (i) : (c.app i).Maps (d.app i) σ (u.app i) :=
  maps_iff.mp h i

lemma Maps.reindex (h : c.Maps d σ u) (F : I ⥤ J) :
    (c.reindex F).Maps (d.reindex F) σ (u.reindex F) :=
  maps_iff.mpr fun i => h.app (F.obj i)

lemma maps_preMap {F G : I ⥤ J} (c : A.ConstMap R) (η : F ⟶ G) :
    (c.reindex G).Maps (c.reindex F) (.id R) (A.preMap η).arrow :=
  maps_iff.mpr fun i => c.naturality (η.app i)

lemma Maps.semilinear (h : c.Maps d σ u) :
    letI := c.scalar
    letI := d.scalar
    u.cx.Semilinear σ :=
  fun i => (h.app i).semilinear

lemma Maps.linear {d : B.ConstMap R} (h : c.Maps d (.id R) u) :
    letI := c.scalar
    letI := d.scalar
    u.cx.Linear R :=
  h.semilinear

lemma Maps.single (h : c.Maps d σ u) :
    u.cx.comp c.single.arrow =
      d.single.arrow.comp (.const u.base (Cx.single.map 0 σ.toAddMonoidHom)) :=
  Coeffs.Arrow.ext (funext fun i => (h.app i).single)

end ConstMap
end CDGACoeffs

/-! ## Comparing scalar actions -/

section
variable {K : Type*} [Ring K]

lemma CxSh.Scalar.eq_of_eq_stalk {S : Site} {A : CxSh S} {s t : A.Scalar K}
    (h : ∀ p, s.scalar p = t.scalar p) : s = t := by
  cases s; cases t; cases funext h; rfl

lemma Coeffs.Scalar.eq_of_eq_obj {S : Sites J} {A : Coeffs S} {s t : A.Scalar K}
    (h : ∀ i, s.scalar i = t.scalar i) : s = t := by
  cases s; cases t; cases funext h; rfl

lemma CxSh.Scalar.eq_int {S : Site} {A : CxSh S} (s t : A.Scalar ℤ) : s = t :=
  eq_of_eq_stalk fun _ => Subsingleton.elim _ _

lemma Coeffs.Scalar.eq_int {S : Sites J} {A : Coeffs S} (s t : A.Scalar ℤ) : s = t :=
  eq_of_eq_obj fun _ => CxSh.Scalar.eq_int ..

end

lemma CDGASh.ConstMap.eq_scalar {S : Site} {A : CDGASh S}
    (c : A.ConstMap R) [s : A.cx.Scalar R]
    (h : ∀ p i (r : R) (x : (A.cx.stalk p).E i),
      (r • x).val = (c.app p r).val.val * x.val) :
    s = c.scalar := by
  refine CxSh.Scalar.eq_of_eq_stalk fun p => ?_
  exact @CDGA.eq_scalar _ _ _ (s.scalar p) (c.app p) fun i r x =>
    CDGA.e_ext (h p i r x)

lemma CDGACoeffs.ConstMap.eq_scalar {S : Sites J} {A : CDGACoeffs S}
    (c : A.ConstMap R) [s : A.cx.Scalar R]
    (h : ∀ i p n (r : R) (x : ((A.cx.obj i).stalk p).E n),
      (r • x).val = ((c.app i).app p r).val.val * x.val) :
    s = c.scalar :=
  Coeffs.Scalar.eq_of_eq_obj fun i =>
    @CDGASh.ConstMap.eq_scalar _ _ _ _ (c.app i) (s.scalar i) (h i)

/-! ## Unit -/

namespace CDGASh

variable {S : Site} {T : Site} {A : CDGASh S} {B : CDGASh T}

namespace ConstMap

def int (A : CDGASh S) : A.ConstMap ℤ :=
  letI : CommRing A.constants.Sections := constSectionsRing
  ofSections (Int.castRingHom A.constants.Sections)

instance : Subsingleton (A.ConstMap ℤ) :=
  ⟨fun _ _ => ConstMap.ext (funext fun _ => Subsingleton.elim ..)⟩

@[simp] lemma int_app (p) :
    (int A).app p = Int.castRingHom _ :=
  Subsingleton.elim ..

lemma maps_of_int (c : A.ConstMap ℤ) (d : B.ConstMap R)
    (σ : ℤ →+* R) (u : A.Arrow B) : c.Maps d σ u :=
  Subsingleton.elim ..

lemma maps_int (u : A.Arrow B) :
    (int A).Maps (int B) (.id ℤ) u :=
  maps_of_int ..

end ConstMap

/-- Unit, as an augmentation by the constant ℤ. -/
def unit (A : CDGASh S) : (CxSh.const S (Cx.single 0 ℤ)).Hom A.cx :=
  (.int A : A.ConstMap ℤ).single

lemma unit_naturality (u : A.Arrow B) :
    u.cx.comp A.unit.arrow =
      B.unit.arrow.comp (.const u.base (.id _)) :=
  (ConstMap.maps_int u).single

end CDGASh

namespace CDGACoeffs

variable {S : Sites J} {T : Sites J} {A : CDGACoeffs S} {B : CDGACoeffs T}

namespace ConstMap

def int (A : CDGACoeffs S) : A.ConstMap ℤ where
  app i := .int (A.obj i)
  naturality _ := CDGASh.ConstMap.maps_int _

instance : Subsingleton (A.ConstMap ℤ) :=
  ⟨fun _ _ => ConstMap.ext (funext fun _ => Subsingleton.elim ..)⟩

@[simp] lemma int_app (i) :
    (int A).app i = .int (A.obj i) :=
  Subsingleton.elim ..

lemma maps_of_int (c : A.ConstMap ℤ) (d : B.ConstMap R)
    (σ : ℤ →+* R) (u : A.Arrow B) : c.Maps d σ u :=
  Subsingleton.elim ..

lemma maps_int (u : A.Arrow B) :
    (int A).Maps (int B) (.id ℤ) u :=
  maps_of_int ..

end ConstMap

/-- Unit, as an augmentation by the constant ℤ. -/
def unit (A : CDGACoeffs S) : (Coeffs.const S (Cx.single 0 ℤ)).Hom A.cx :=
  (.int A : A.ConstMap ℤ).single

lemma unit_naturality (u : A.Arrow B) :
    u.cx.comp A.unit.arrow =
      B.unit.arrow.comp (.const u.base (.id _)) :=
  (ConstMap.maps_int u).single

end CDGACoeffs

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.CDGASh.Raw
section

/-! # Products of CDGAs; raw elements

The product of stalks is a CDGA. Homogeneous elements which are also
global sections are exactly the terms of the global sections complex.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

namespace CDGA

variable {I : Type u}

/-- The pointwise product. -/
def family (A : I → CDGA.{v}) : CDGA where
  carrier := (i : I) → A i
  deg j :=
    { carrier := {x | ∀ i, x i ∈ (A i).deg j}
      zero_mem' _ := zero_mem _
      , add_mem' h k i := add_mem (h i) (k i)
      neg_mem' h i := neg_mem (h i) }
  sign :=
    { toFun x i := (A i).sign (x i)
      map_zero' := funext fun i => map_zero (A i).sign
      map_one' := funext fun i => map_one (A i).sign
      map_add' _ _ := funext fun i => map_add (A i).sign ..
      map_mul' _ _ := funext fun i => map_mul (A i).sign .. }
  sign_sign _ := funext fun i => (A i).sign_sign _
  one_mem i := (A i).one_mem
  mul_mem h k i := (A i).mul_mem (h i) (k i)
  sign_even he h := funext fun i => (A i).sign_even he (h i)
  sign_odd ho h := funext fun i => (A i).sign_odd ho (h i)
  comm_even he h _ := funext fun i => (A i).comm_even he (h i) _
  comm_odd ho h _ := funext fun i => (A i).comm_odd ho (h i) _
  mul_self_odd ho h := funext fun i => (A i).mul_self_odd ho (h i)
  d :=
    { toFun x i := (A i).d (x i)
      map_zero' := funext fun i => map_zero (A i).d
      map_add' _ _ := funext fun i => map_add (A i).d .. }
  d_mem h i := (A i).d_mem (h i)
  d_mul _ _ := funext fun i => (A i).d_mul ..
  d_sign _ := funext fun i => (A i).d_sign ..
  d_d _ := funext fun i => (A i).d_d ..

def familyEval (A : I → CDGA.{v}) (i : I) : (family A).Hom (A i) where
  f := Pi.evalRingHom (fun j => (A j).carrier) i
  map_mem h := h i
  map_sign _ := rfl
  map_d _ := rfl

def toFamily {A : I → CDGA.{v}} {B : CDGA} (f : (i : I) → B.Hom (A i)) :
    B.Hom (family A) where
  f := RingHom.pi (fun i => (f i).f)
  map_mem h i := (f i).map_mem h
  map_sign _ := funext fun i => (f i).map_sign _
  map_d _ := funext fun i => (f i).map_d _

section
variable (A : I → CDGA.{v})

@[simp] lemma family_zero_apply (i : I) :
    (0 : family A) i = 0 := rfl

@[simp] lemma family_one_apply (i : I) :
    (1 : family A) i = 1 := rfl

@[simp] lemma family_neg_apply (x : family A) (i : I) :
    (-x : family A) i = -x i := rfl

@[simp] lemma family_add_apply (x y : family A) (i : I) :
    (x + y : family A) i = x i + y i := rfl

@[simp] lemma family_sub_apply (x y : family A) (i : I) :
    (x - y : family A) i = x i - y i := rfl

@[simp] lemma family_mul_apply (x y : family A) (i : I) :
    (x * y : family A) i = x i * y i := rfl

lemma family_d_apply (x : family A) (i : I) : (family A).d x i = (A i).d (x i) := rfl

lemma family_sign_apply (x : family A) (i : I) :
    (family A).sign x i = (A i).sign (x i) := rfl

end

end CDGA

namespace CDGASh

variable {S T : Site} (A : CDGASh S)

/-- The CDGA structure on `A.Raw`. -/
abbrev raw : CDGA := CDGA.family A.stalk

/-- Value in the raw forms of a section in degree i. -/
def rawVal (i : ℤ) : A.cx.globalCx.E i →+ A.raw where
  toFun x p := (x.app p ()).val
  map_zero' := rfl
  map_add' _ _ := rfl

variable {i j : ℤ}

lemma rawVal_injective (i : ℤ) : Function.Injective (A.rawVal i) := by
  intro x y h
  apply Sheets.Hom.ext
  funext p z
  exact GA.Piece.ext (congrFun h p)

lemma rawVal_deg (x : A.cx.globalCx.E i) : A.rawVal i x ∈ A.raw.deg i :=
  fun p => (x.app p ()).property

lemma rawVal_global (x : A.cx.globalCx.E i) : A.sheets.Global (A.rawVal i x) :=
  x.isGlobal

lemma exists_rawVal (a : A.raw) (d : a ∈ A.raw.deg i) (h : A.sheets.Global a) :
    ∃ x, A.rawVal i x = a :=
  ⟨(A.cx.sheets i).mkGlobal (fun p => ⟨a p, d p⟩) h, rfl⟩

lemma rawVal_d (h : i + 1 = j) (x : A.cx.globalCx.E i) :
    A.rawVal j (A.cx.globalCx.d h x) = A.raw.d (A.rawVal i x) := by subst j; rfl

variable {A} {B : CDGASh T}

def Arrow.raw (u : A.Arrow B) : A.raw.Hom B.raw where
  f := u.toMap.rawMap
  map_mem h p := (u.toMap.app p).map_mem (h _)
  map_sign _ := funext fun p => (u.toMap.app p).map_sign _
  map_d _ := funext fun p => (u.toMap.app p).map_d _

lemma Arrow.raw_global (u : A.Arrow B) {a : A.raw} (h : A.sheets.Global a) :
    B.sheets.Global (u.raw.f a) :=
  u.toMap.map.global (u.base.pull_global h)

variable {R : Type*} [CommRing R]

def ConstMap.raw (u : A.ConstMap R) : R →+* A.raw where
  toFun x p := (u.app p x).val.val
  map_zero' := by funext p; simp
  map_one' := by funext p; simp
  map_mul' _ _ := by funext p; simp; rfl
  map_add' _ _ := by funext p; simp; rfl

lemma rawVal_smul (u : A.ConstMap R) (r : R) (x : A.cx.globalCx.E i) :
    letI := u.scalar
    A.rawVal i (r • x) = u.raw r * A.rawVal i x := rfl

end CDGASh
end OAI.NumberTheory.Transcendence

end
end
end
