import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part001Map
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part008Pairing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.CxSh
section

/-!
# Complexes of sheaves and arrows

`CxSh.Hom` = chain map.
`CxSh.Arrow A B` = over a geometric map `base` **from B's site to A's site**;
sends sections of A to sections of B (over pulled-back domains).
`Sh.Piece f U V` = over `f : Geom S T`, a morphism **from V to the
inverse image of U**. Thus an Arrow and a Piece with the same orientations
give a section map from sections of A over U to sections of B over V.

No boundedness conventions in this file.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}

structure CxSh (S : Site.{u}) where
  stalk : S.pt → Cx.{v}
  sheets (i : ℤ) : Sheets (fun p => (stalk p).E i)
  additive (i : ℤ) : (sheets i).Additive
  d_map {i j} (h : i+1=j) : (sheets i).Map (sheets j) (fun p => (stalk p).d h)

instance fieldb137p0 : OAI.projectionType (@CxSh.additive) := @CxSh.additive

namespace CxSh

abbrev term (A : CxSh S) (i : ℤ) : AbSh S :=
  ⟨_, A.sheets i, A.additive i⟩

def d (A : CxSh S) {i j} (h : i+1=j) : (A.term i).Hom (A.term j) :=
  ⟨_, A.d_map h⟩

structure Hom (A : CxSh S) (B : CxSh S) where
  app (p : S.pt) : (Cx.Hom (A.stalk p) (B.stalk p))
  map (i : ℤ) : (A.sheets i).Map (B.sheets i) (fun p => (app p).f i)

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}

def term (f : A.Hom B) (i : ℤ) : (A.term i).Hom (B.term i) :=
  ⟨_, f.map i⟩

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {f g : A.Hom B} (h : ∀ p, f.app p = g.app p) : f = g :=
  app_injective (funext h)

def id (A : CxSh S) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), fun i => (g.map i).comp (f.map i)⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ _ => Sheets.good_zero _ _⟩⟩

instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun i _ _ hs => (f.map i hs).add (g.map i hs)⟩⟩

instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun i _ _ hs => (f.map i hs).neg⟩⟩

instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun i _ _ hs => (f.map i hs).sub (g.map i hs)⟩⟩

instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun i _ _ hs => (f.map i hs).nsmul n⟩⟩

instance : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun i _ _ hs => (f.map i hs).zsmul z⟩⟩

instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

/-- Stalkwise quasi-isomorphism. -/
def Qiso (f : A.Hom B) : Prop := ∀ p, (f.app p).Qiso

end Hom

end CxSh

abbrev Geom.pullCx (f : Geom S T) (A : CxSh T) : CxSh S where
  stalk p := A.stalk (f p)
  sheets i := f.pullSheets (A.sheets i)
  additive i := f.pull_additive (A.sheets i)
  d_map h := f.pull_map (A.d_map h)

def Geom.pullCxHom (f : Geom S T) {A : CxSh T} {B : CxSh T} (u : A.Hom B) :
    (f.pullCx A).Hom (f.pullCx B) where
  app p := u.app (f p)
  map i := f.pull_map (u.map i)

namespace CxSh

structure Arrow (A : CxSh T) (B : CxSh S) where
  base : Geom S T
  app (p : S.pt) : (Cx.Hom (A.stalk (base p)) (B.stalk p))
  map (i : ℤ) : (base.pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)

abbrev Hom.arrow {A : CxSh S} {B : CxSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map i := by rw [Geom.pull_id]; exact u.map i

namespace Arrow

variable {A : CxSh T} {B : CxSh S} {C : CxSh R} {D : CxSh Q}

lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl

lemma ext_apply {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p (h : f.base p = g.base p) i x,
      (f.app p).f i x = (g.app p).f i (h ▸ x)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => Cx.Hom.ext (ha p rfl)
  rfl

abbrev ofHom (f : Geom S T) (u : (f.pullCx A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

def hom (u : A.Arrow B) : (u.base.pullCx A).Hom B :=
  ⟨u.app, u.map⟩

abbrev id (A : CxSh T) : A.Arrow A := (Hom.id A).arrow

abbrev comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map i := (u.map i).pull_trans (v.map i)

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (p : R.pt) :
    (v.comp u).app p = (v.app p).comp (u.app (v.base p)) := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (Geom.comp_id _) fun _ => .refl _

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (Geom.id_comp _) fun _ => .refl _

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (Geom.comp_assoc ..).symm fun _ => .refl _

end Arrow

lemma Hom.comp_arrow {A : CxSh S} {B : CxSh S} {C : CxSh S}
    (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (Geom.comp_id _).symm fun _ => .refl _

abbrev sectionCx (A : CxSh S) (U : Sh S) : Cx where
  E i := AddCommGrpCat.of (U.sheets.Hom (A.sheets i))
  d h := {
    toFun := fun x => ⟨fun p y => (A.stalk p).d h (x p y), (A.d_map h).comp x.map⟩
    map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
    map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _) }
  d_d _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_d ..)

end CxSh

namespace Sh

structure Piece (f : Geom S T) (U : Sh T) (V : Sh S) where
  app (p : S.pt) : V p → U (f p)
  map : V.sheets.Map (f.pullSheets U.sheets) app

namespace Piece

variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}

def ofHom {U : Sh T} {V : Sh T} (i : V.Hom U) : Piece (.id T) U V :=
  ⟨i.app, by rw [Geom.pull_id]; exact i.map⟩

def id (U : Sh T) : Piece (.id T) U U :=
  ofHom (Sheets.id _)

def ofMap (i : V.Hom (f.pullSh U)) : Piece f U V :=
  ⟨i.app, i.map⟩

def hom (i : Piece f U V) : V.Hom (f.pullSh U) :=
  ⟨i.app, i.map⟩

def canonical (f : Geom S T) (U : Sh T) : Piece f U (f.pullSh U) :=
  ofMap (Sheets.id _)

def chart {U : T.Obj} (i : V.sheets.Hom (f.over U)) : Piece f (T.yon U) V :=
  ⟨i.app, by change V.sheets.Map (f.pullSheets (T.chart U)) _; rw [f.pull_chart]; exact i.map⟩

/-- First `i`, then `j`. -/
def trans (i : Piece f U V) (j : Piece g V W) : Piece (f.comp g) U W :=
  ⟨fun p x => i.app _ (j.app p x), by rw [Geom.pull_comp]; exact (g.pull_map i.map).comp j.map⟩

def pre (i : Piece f U V) {V' : Sh S} (k : V'.Hom V) : Piece f U V' :=
  ofMap (i.hom.comp k)

def post (i : Piece f U V) {U' : Sh T} (k : U.Hom U') : Piece f U' V :=
  ofMap ((f.pullHom k).comp i.hom)

def unit (f : Geom S T) (V : Sh S) : Piece f (Sh.const T Unit) V :=
  ⟨fun _ _ => (), by
    change V.sheets.Map (f.pullSheets (Sheets.const T Unit)) _
    rw [f.pull_const]
    exact fun _ _ _ => Sheets.global_const S () _⟩

lemma ext {i j : Piece f U V} (h : ∀ p x, i.app p x = j.app p x) : i = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  obtain rfl : i = j := funext fun p => funext (h p)
  rfl

end Piece

end Sh

namespace CxSh

variable {U : Sh T} {V : Sh S}
variable {A : CxSh T} {B : CxSh S}

def sectionEval (A : CxSh T) (U : Sh T) (p : T.pt) (x : U p) :
    (Cx.Hom (A.sectionCx U) (A.stalk p)) where
  f i := Sheets.evalAdd _ (A.sheets i) p x
  comm _ _ := rfl

lemma section_ext {i : ℤ} {s t : (A.sectionCx U).E i}
    (h : ∀ p x, (A.sectionEval U p x).f i s = (A.sectionEval U p x).f i t) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

lemma map_sectionEval {i : ℤ} (s : (A.sectionCx U).E i) :
    U.sheets.Map (A.sheets i) (fun p x => (A.sectionEval U p x).f i s) :=
  Sheets.Hom.map s

def mkSection (A : CxSh T) {i : ℤ} (s : ∀ p, U p → (A.stalk p).E i)
    (hs : U.sheets.Map (A.sheets i) s) : (A.sectionCx U).E i :=
  ⟨s, hs⟩

namespace Arrow

def onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    (Cx.Hom (A.sectionCx U) (B.sectionCx V)) where
  f i := {
    toFun := fun s =>
      B.mkSection
        (fun p x => (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s))
        (((u.map i).comp (u.base.pull_map (A.map_sectionEval s))).comp k.map)
    map_zero' := by
      apply section_ext
      intro p x
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i 0) = _
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro s t
      apply section_ext
      intro p x
      rw [map_add]
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i (s+t)) = _
      rw [map_add, map_add]
      rfl }
  comm h s :=
    section_ext fun p x => (u.app p).comm h _

lemma eval_onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) :
    (B.sectionEval V p x).comp (u.onSection k) =
    (u.app p).comp (A.sectionEval U _ (k.app p x)) :=
  Cx.Hom.ext fun _ _ => rfl

lemma eval_onSection_f (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) (i s) :
    (B.sectionEval V p x).f i ((u.onSection k).f i s) =
    (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s) := rfl

lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl

lemma comp_onSection {W : Sh R} {C : CxSh R}
    (v : B.Arrow C) (u : A.Arrow B) (k : Sh.Piece u.base U V) (l : Sh.Piece v.base V W) :
    (v.comp u).onSection (k.trans l) = (v.onSection l).comp (u.onSection k) := rfl

lemma onSection_congr {u u' : A.Arrow B} {k : Sh.Piece u.base U V}
    {k' : Sh.Piece u'.base U V} (h : u = u')
    (h' : ∀ p (e : u.base p = u'.base p) x, (e ▸ k.app p x) = k'.app p x) :
    u.onSection k = u'.onSection k' := by
  subst u'
  obtain rfl : k = k' := Sh.Piece.ext fun p x => h' p rfl x
  rfl

end Arrow

def res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) :
    (Cx.Hom (A.sectionCx U) (A.sectionCx V)) :=
  (Arrow.id A).onSection (.ofHom i)

lemma res_comp (A : CxSh T) {U : Sh T} {V : Sh T} {W : Sh T}
    (i : V.Hom U) (j : W.Hom V) :
    A.res (i.comp j) = (A.res j).comp (A.res i) := rfl

lemma eval_res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) (p : T.pt) (x : V p) (j s) :
    (A.sectionEval V p x).f j ((A.res i).f j s) =
    (A.sectionEval U p (i p x)).f j s := rfl

namespace Hom

variable {C : CxSh T}

def onSection (f : A.Hom C) (U : Sh T) : (Cx.Hom (A.sectionCx U) (C.sectionCx U)) :=
  f.arrow.onSection (.id _)

lemma id_onSection (U : Sh T) : (id A).onSection U = .id _ := rfl

lemma comp_onSection {D : CxSh T} (g : C.Hom D) (f : A.Hom C) (U : Sh T) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl

lemma eval_onSection (f : A.Hom C) (U : Sh T) (p : T.pt) (x : U p) (j s) :
    (C.sectionEval U p x).f j ((f.onSection U).f j s) =
    (f.app p).f j ((A.sectionEval U p x).f j s) := rfl

end Hom

abbrev globalCx (A : CxSh S) := A.sectionCx (Sh.const S Unit)

abbrev presheaf (A : CxSh S) : S.Objᵒᵖ ⥤ Cx where
  obj U := A.sectionCx (S.yon U.unop)
  map i := A.res (S.yonMap i.unop)
  map_id U := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (𝟙 _) p x)).f j s = _
    erw [S.map_id]
    rfl
  map_comp {U _ _} i k := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (k.unop ≫ i.unop) p x)).f j s = _
    erw [S.map_comp]
    rfl

abbrev const (S : Site) (X : Cx) : CxSh S where
  stalk _ := X
  sheets i := Sheets.const S (X.E i)
  additive _ := Sheets.const_additive S _
  d_map _ := Sheets.map_const S _

abbrev Arrow.const (f : Geom S T) {X : Cx} {Y : Cx} (u : (Cx.Hom (X) (Y))) :
    (CxSh.const T X).Arrow (CxSh.const S Y) where
  base := f
  app _ := u
  map i := by
    change (f.pullSheets (Sheets.const _ _)).Map (Sheets.const _ _) _
    rw [f.pull_const]
    exact Sheets.map_const S (u.f i)

end CxSh
end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.Diagram
section

/-!
# Diagrams of sites, with coefficient systems

Package (J)-diagrams of sites, coefficient systems on them (`CxSh` on
each site, with arrows **backwards** along the site maps), and maps between
these. No cartesianness conditions.

* `Sites J`, arrows natural in (J) called `Map`.
* `Coeffs S` on fixed `S : Sites J`. Two kinds of arrows:
  * `Coeffs.Arrow A B` over an arbitrary geometric map **from B's
    diagram to A's diagram**, just consisting of `CxSh.Arrow`s
    satisfying naturality.
  * `Coeffs.Hom A B` when both live over `S`, for vertical arrows,
    i.e. those covering the identity.
* Composition `g.comp f` = first `f`, then `g`.
* All allow restriction along `I ⥤ J`, by `pre`.
* Constant coefficients.
-/

section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe u v

/-- A diagram of sites. -/
structure Sites (J : Type*) [Category* J] where
  obj : J → Site.{u}
  map {i j : J} (f : i ⟶ j) : Geom (obj i) (obj j)
  map_id (i) : map (𝟙 i) = .id _
  map_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = (map g).comp (map f)

variable {J I : Type*} [Category* J] [Category* I]

namespace Sites

@[simp] alias projb138p0 := map_id

structure Map (S : Sites J) (T : Sites J) where
  app (i) : Geom (S.obj i) (T.obj i)
  naturality {i j} (f : i ⟶ j) :
    (T.map f).comp (app i) = (app j).comp (S.map f)

lemma Map.ext {S : Sites J} {T : Sites J} {u v : Map S T} (h0 : @u.app = @v.app) : u = v := by
  cases u; cases v; cases h0; rfl

variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}

namespace Map

def id (S : Sites J) : S.Map S where
  app _ := .id _
  naturality _ := by simp

def comp (β : T.Map R) (α : S.Map T) : S.Map R where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← Geom.comp_assoc, β.naturality, Geom.comp_assoc, α.naturality, ← Geom.comp_assoc]

@[simp] lemma id_app (i) : (id S).app i = .id _ := rfl

@[simp] lemma comp_app (β : T.Map R) (α : S.Map T) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl

@[simp] lemma id_comp (α : S.Map T) : (id T).comp α = α := by apply Sites.Map.ext; funext i; simp

@[simp] lemma comp_id (α : S.Map T) : α.comp (id S) = α := by apply Sites.Map.ext; funext i; simp

lemma comp_assoc (γ : R.Map Q) (β : T.Map R) (α : S.Map T) :
    (γ.comp β).comp α = γ.comp (β.comp α) := by
  apply Sites.Map.ext; funext i; exact Geom.comp_assoc ..

end Map

/-- Restriction of diagrams. -/
abbrev pre (S : Sites J) (F : I ⥤ J) : Sites I where
  obj i := S.obj (F.obj i)
  map f := S.map (F.map f)
  map_id _ := by rw [F.map_id, S.map_id]
  map_comp _ _ := by rw [F.map_comp, S.map_comp]

lemma pre_obj (S : Sites J) (F : I ⥤ J) (i) : (S.pre F).obj i = S.obj (F.obj i) := rfl

lemma pre_map (S : Sites J) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (S.pre F).map f = S.map (F.map f) := rfl

abbrev Map.pre (α : S.Map T) (F : I ⥤ J) : (S.pre F).Map (T.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

lemma Map.pre_app (α : S.Map T) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl

def preMap (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) : (S.pre F).Map (S.pre G) where
  app i := S.map (η.app i)
  naturality f := by rw [pre_map, pre_map, ← S.map_comp, ← η.naturality, S.map_comp]

lemma preMap_app (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (S.preMap η).app i = S.map (η.app i) := rfl

@[simp] lemma preMap_id (S : Sites J) (F : I ⥤ J) :
    S.preMap (𝟙 F) = .id _ := by apply Sites.Map.ext; funext i; exact S.map_id _

lemma preMap_comp (S : Sites J) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    S.preMap (η ≫ θ) = (S.preMap θ).comp (S.preMap η) := by apply Sites.Map.ext; funext i; exact S.map_comp _ _

end Sites

open CxSh.Arrow (ofHom)

/-- Coefficients (complexes of abelian sheaves) on a diagram of sites.
Composition is formulated using total arrows so missing definitional
equalities of bases aren't an issue. See also `Coeffs.map`. -/
structure Coeffs (S : Sites.{u} J) where
  obj (i : J) : CxSh.{u,v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : ((S.map f).pullCx (obj j)).Hom (obj i)
  move_id (i : J) : ofHom _ (move (𝟙 i)) = .id _
  move_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    ofHom _ (move (f ≫ g)) = (ofHom _ (move f)).comp (ofHom _ (move g))

namespace Coeffs

variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}

abbrev atPt (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    (Cx.Hom ((A.obj j).stalk (S.map f p)) ((A.obj i).stalk p)) :=
  (A.move f).app p

abbrev map (A : Coeffs S) {i j} (f : i ⟶ j) : (A.obj j).Arrow (A.obj i) where
  base := S.map f
  app := A.atPt f
  map := (A.move f).map

lemma map_base (A : Coeffs S) {i j} (f : i ⟶ j) :
    (A.map f).base = S.map f := rfl

lemma map_app (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    (A.map f).app p = A.atPt f p := rfl

@[simp] lemma map_id (A : Coeffs S) (i) : A.map (𝟙 i) = .id _ := A.move_id i

lemma map_comp (A : Coeffs S) {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    A.map (f ≫ g) = (A.map f).comp (A.map g) :=
  A.move_comp ..

structure Arrow (A : Coeffs S) (B : Coeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j : J} (f : i ⟶ j) :
    (B.map f).comp (app j) = (app i).comp (A.map f)

lemma Arrow.ext {A : Coeffs S} {B : Coeffs T} {u v : Arrow A B} (h0 : @u.app = @v.app) : u = v := by
  cases u; cases v; cases h0; rfl

namespace Arrow

variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs R} {D : Coeffs Q}

def base (α : A.Arrow B) : T.Map S where
  app i := (α.app i).base
  naturality f := congrArg CxSh.Arrow.base (α.naturality f).symm

lemma base_app (α : A.Arrow B) (i) : α.base.app i = (α.app i).base := rfl

def id (A : Coeffs S) : A.Arrow A where
  app i := .id _
  naturality _ := by simp

def comp (β : B.Arrow C) (α : A.Arrow B) : A.Arrow C where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← CxSh.Arrow.comp_assoc, β.naturality, CxSh.Arrow.comp_assoc, α.naturality,
      ← CxSh.Arrow.comp_assoc]

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (β : B.Arrow C) (α : A.Arrow B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl

@[simp] lemma id_base : (id A).base = .id _ := rfl

@[simp] lemma comp_base (β : B.Arrow C) (α : A.Arrow B) :
    (β.comp α).base = α.base.comp β.base := rfl

@[simp] lemma id_comp (α : A.Arrow B) : (id B).comp α = α := by apply Coeffs.Arrow.ext; funext i; simp

@[simp] lemma comp_id (α : A.Arrow B) : α.comp (id A) = α := by apply Coeffs.Arrow.ext; funext i; simp

lemma comp_assoc (γ : C.Arrow D) (β : B.Arrow C) (α : A.Arrow B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := by apply Coeffs.Arrow.ext; funext i; exact CxSh.Arrow.comp_assoc ..

end Arrow

/-- A morphism over the identity. -/
structure Hom (A : Coeffs S) (B : Coeffs S) where
  app (i : J) : (A.obj i).Hom (B.obj i)
  commute {i j : J} (f : i ⟶ j) (p : (S.obj i).pt) :
    (B.atPt f p).comp ((app j).app (S.map f p)) =
      ((app i).app p).comp (A.atPt f p)

namespace Hom

variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S} {D : Coeffs S}

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl

lemma ext {α β : A.Hom B} (h : ∀ i, α.app i = β.app i) : α = β :=
  app_injective (funext h)

lemma naturality (α : A.Hom B) {i j : J} (f : i ⟶ j) :
    (B.map f).comp (α.app j).arrow = (α.app i).arrow.comp (A.map f) :=
  CxSh.Arrow.ext ((Geom.id_comp (S.map f)).trans (Geom.comp_id _).symm) fun p =>
    heq_of_eq (α.commute f p)

def arrow (α : A.Hom B) : A.Arrow B where
  app i := (α.app i).arrow
  naturality f := α.naturality f

@[simp] lemma arrow_app (α : A.Hom B) (i) : α.arrow.app i = (α.app i).arrow := rfl

@[simp] lemma arrow_base (α : A.Hom B) : α.arrow.base = .id _ := rfl

def id (A : Coeffs S) : A.Hom A where
  app _ := .id _
  commute _ _ := rfl

def comp (β : B.Hom C) (α : A.Hom B) : A.Hom C where
  app i := (β.app i).comp (α.app i)
  commute f p := by
    rw [CxSh.Hom.comp_app, ← Cx.Hom.comp_assoc, β.commute,
      Cx.Hom.comp_assoc, α.commute]
    rfl

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (β : B.Hom C) (α : A.Hom B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl

@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (β : B.Hom C) (α : A.Hom B) :
    (β.comp α).arrow = β.arrow.comp α.arrow := by apply Coeffs.Arrow.ext; funext i; exact CxSh.Hom.comp_arrow ..

@[simp] lemma id_comp (α : A.Hom B) : (id B).comp α = α := rfl
@[simp] lemma comp_id (α : A.Hom B) : α.comp (id A) = α := rfl

lemma comp_assoc (γ : C.Hom D) (β : B.Hom C) (α : A.Hom B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl

lemma commute_apply (α : A.Hom B) {i j : J} (f : i ⟶ j) (p) (k : ℤ) (x) :
    (B.atPt f p).f k (((α.app j).app (S.map f p)).f k x) =
      ((α.app i).app p).f k ((A.atPt f p).f k x) :=
  congrArg (fun g => g.f k x) (α.commute f p)

instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ => by simp⟩⟩

instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ => by apply Cx.Hom.ext; intro; intro; simp [commute_apply]⟩⟩

instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ => by apply Cx.Hom.ext; intro; intro; simp [commute_apply]⟩⟩

instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ => by apply Cx.Hom.ext; intro; intro; simp [commute_apply]⟩⟩

instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by apply Cx.Hom.ext; intro; intro; simp [commute_apply]⟩⟩

instance : SMul ℤ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by apply Cx.Hom.ext; intro; intro; simp [commute_apply]⟩⟩

instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app (i) : (0 : A.Hom B).app i = 0 := rfl
@[simp] lemma add_app (α β : A.Hom B) (i) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : A.Hom B) (i) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : A.Hom B) (i) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl

def Qiso (α : A.Hom B) : Prop := ∀ i, (α.app i).Qiso

end Hom

abbrev pre (A : Coeffs S) (F : I ⥤ J) : Coeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move f := A.move (F.map f)
  move_id i := by
    change A.map (F.map (𝟙 i)) = .id _
    rw [F.map_id, A.map_id]
  move_comp f g := by
    change A.map (F.map (f ≫ g)) = _
    rw [F.map_comp]; exact A.map_comp ..

lemma pre_obj (A : Coeffs S) (F : I ⥤ J) (i) : (A.pre F).obj i = A.obj (F.obj i) := rfl

lemma pre_map (A : Coeffs S) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (A.pre F).map f = A.map (F.map f) := rfl

abbrev Arrow.pre {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (A.pre F).Arrow (B.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

lemma Arrow.pre_app {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl

@[simp] lemma Arrow.pre_base {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (α.pre F).base = α.base.pre F := rfl

abbrev Hom.pre {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (A.pre F).Hom (B.pre F) where
  app i := α.app (F.obj i)
  commute f := α.commute (F.map f)

lemma Hom.pre_app {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl

@[simp] lemma Hom.pre_arrow {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (α.pre F).arrow = α.arrow.pre F := rfl

def preMap (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.pre G).Arrow (A.pre F) where
  app i := A.map (η.app i)
  naturality f := by rw [pre_map, pre_map, ← A.map_comp, η.naturality, A.map_comp]

lemma preMap_app (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.map (η.app i) := rfl

@[simp] lemma preMap_base (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).base = S.preMap η := rfl

@[simp] lemma preMap_id (A : Coeffs S) (F : I ⥤ J) :
    A.preMap (𝟙 F) = .id _ := by apply Coeffs.Arrow.ext; funext i; exact A.map_id _

lemma preMap_comp (A : Coeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    A.preMap (η ≫ θ) = (A.preMap η).comp (A.preMap θ) := by apply Coeffs.Arrow.ext; funext i; exact A.map_comp ..

lemma Arrow.pre_naturality {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B)
    {F G : I ⥤ J} (η : F ⟶ G) :
    (B.preMap η).comp (α.pre G) = (α.pre F).comp (A.preMap η) := by
  apply Coeffs.Arrow.ext; funext i; exact α.naturality _

abbrev const (S : Sites J) (X : Cx) : Coeffs S where
  obj i := .const (S.obj i) X
  move f := (CxSh.Arrow.const (S.map f) (.id X)).hom
  move_id i := CxSh.Arrow.ext (S.map_id i) fun _ => .refl _
  move_comp f g := CxSh.Arrow.ext (S.map_comp f g) fun _ => .refl _

lemma const_obj (S : Sites J) (X : Cx) (i) :
    (const S X).obj i = .const (S.obj i) X := rfl

lemma const_map (S : Sites J) (X : Cx) {i j} (f : i ⟶ j) :
    (const S X).map f = .const (S.map f) (.id _) := rfl

def Arrow.const (g : T.Map S) {X : Cx} {Y : Cx} (u : (Cx.Hom (X) (Y))) :
    (const S X).Arrow (const T Y) where
  app i := .const (g.app i) u
  naturality f := CxSh.Arrow.ext (g.naturality f).symm fun _ => .refl _

@[simp] lemma Arrow.const_base (g : T.Map S) {X : Cx} {Y : Cx} (u : (Cx.Hom (X) (Y))) :
    (Arrow.const g u).base = g := rfl

lemma Arrow.const_app (g : T.Map S) {X : Cx} {Y : Cx} (u : (Cx.Hom (X) (Y))) (i) :
    (Arrow.const g u).app i = .const (g.app i) u := rfl

@[simp] lemma Arrow.const_id (S : Sites J) (X : Cx) :
    Arrow.const (.id S) (.id X) = Arrow.id _ := rfl

lemma Arrow.const_comp (g : T.Map S) (h : R.Map T)
    {X : Cx} {Y : Cx} {Z : Cx} (u : (Cx.Hom (X) (Y))) (v : (Cx.Hom (Y) (Z))) :
    Arrow.const (g.comp h) (v.comp u) = (Arrow.const h v).comp (Arrow.const g u) := rfl

def Hom.const (S : Sites J) {X : Cx} {Y : Cx} (u : (Cx.Hom (X) (Y))) :
    (const S X).Hom (const S Y) where
  app _ := ⟨fun _ => u, fun k => Sheets.map_const _ (u.f k)⟩
  commute _ _ := rfl

@[simp] lemma Hom.const_arrow (S : Sites J) {X : Cx} {Y : Cx} (u : (Cx.Hom (X) (Y))) :
    (Hom.const S u).arrow = Arrow.const (.id S) u := rfl

@[simp] lemma Hom.const_id (S : Sites J) (X : Cx) :
    Hom.const S (.id X) = Hom.id _ := rfl

lemma Hom.const_comp (S : Sites J) {X : Cx} {Y : Cx} {Z : Cx}
    (v : (Cx.Hom (Y) (Z))) (u : (Cx.Hom (X) (Y))) :
    Hom.const S (v.comp u) = (Hom.const S v).comp (Hom.const S u) := rfl

end Coeffs
end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
section

/-!
# The site of opens of a topological space
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace

/-- Site of opens; take all classical points. -/
abbrev TopSite (X : Type) [TopologicalSpace X] : Site where
  Obj := Opens X
  pt := X
  ptOver U x := PLift (x ∈ U)
  map f _ hx := ⟨f.le hx.down⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  inhabited _ := ⟨⊤, ⟨⟨trivial⟩⟩⟩
  refine_pair {_ U V} h k :=
    ⟨U ⊓ V, ⟨h.down, k.down⟩, inf_le_left.hom, inf_le_right.hom, rfl, rfl⟩
  refine_eq _ _ _ h _ := ⟨_, h, 𝟙 _, rfl, rfl⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Map to topological site induced by a continuous map. -/
abbrev TopSite.map (f : C(X, Y)) : Geom (TopSite X) (TopSite Y) where
  pt := f
  over U :=
    { Good := fun _ => True
      res := fun _ _ _ => trivial
      locality := fun _ => trivial
      exists_good := fun h => ⟨Opens.comap f U, h, fun _ h' => h', trivial, rfl⟩
      local_eq := fun _ _ _ h _ => ⟨_, h, 𝟙 _, rfl, fun _ _ => Subsingleton.elim _ _⟩ }
  map _ _ _ _ := trivial

@[simp] 
theorem TopSite.map_pt (f : C(X, Y)) : (TopSite.map f).pt = (f : X → Y) := rfl

section
variable {S : Site}

theorem TopSite.over_good (f : Geom S (TopSite X)) (U : Opens X) {V : S.Obj}
    (s : S.Fam (fun x => (TopSite X).ptOver U (f x)) V) : (f.over U).Good s := by
  refine (f.over U).locality fun x hx => ?_
  obtain ⟨W, y, t, ht, -⟩ := (f.over U).exists_good (s x hx)
  obtain ⟨Z, z, i, j, hi, -⟩ := S.refine_pair hx y
  refine ⟨Z, z, i, hi, ?_⟩
  have : (fun p hp => s p (S.map i p hp)) = (fun p hp => t p (S.map j p hp)) :=
    Subsingleton.elim _ _
  rw [this]
  exact (f.over U).res j ht

/-- Geometric maps to a topological site are determined on points. -/
theorem TopSite.geom_ext {f g : Geom S (TopSite X)} (h : ∀ x, f x = g x) : f = g := by
  have hf := TopSite.over_good f
  have hg := TopSite.over_good g
  rcases f with ⟨p, a, _⟩
  rcases g with ⟨q, b, _⟩
  obtain rfl : p = q := funext h
  suffices a = b by subst b; rfl
  funext U
  have hU : @(a U).Good = @(b U).Good := by
    funext V s
    exact propext ⟨fun _ => hg U s, fun _ => hf U s⟩
  revert hU
  cases a U
  cases b U
  exact (Sheets.mk.injEq ..).mpr

end

/-- Geometric maps between topological sites come from continuous maps. -/
theorem Geom.continuous (f : Geom (TopSite X) (TopSite Y)) : Continuous f := by
  refine continuous_def.mpr fun U hU => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨V, y, t, -⟩ := (f.over ⟨U, hU⟩).exists_good (p := x) ⟨hx⟩
  exact ⟨V, fun _ hy => (t _ ⟨hy⟩).down, V.isOpen, y.down⟩

theorem TopSite.map_bijective :
    Function.Bijective (TopSite.map : C(X, Y) → Geom _ _) :=
  ⟨fun _ _ h => ContinuousMap.coe_injective (congrArg Geom.pt h),
    fun g => ⟨⟨g, g.continuous⟩, geom_ext (fun _ => rfl)⟩⟩

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.TopSite.Reg
section

/-!
# Local API for sheaves on a space

For sheaves with nonempty stalks (e.g. sheaves of groups), it's convenient
to work with total dependent functions `s` and a predicate `RegAt x s`
saying it is regular at a point, i.e., restricts to a section near `x`.

* `TopSheets A`: short for `Sheets (S := TopSite X) A`
* `Sheets.RegAt`, `Sheets.RegOn`
* `SheetGerms`: data of sheets specified via regularity predicate
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}

abbrev TopSheets (A : X → Type*) := Sheets (S := TopSite X) A

/-- Turn an eventually into an open neighborhood. -/
theorem TopSite.exists_open_forall {p : X → Prop} {x : X} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, p y := by
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hp
  exact ⟨⟨V, ho⟩, hx, fun _ hy => hV hy⟩

theorem TopSite.eventually_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx

theorem TopSite.exists_extend [∀ x, Nonempty (A x)] {U : Opens X}
    (s : (TopSite X).Fam A U) :
    ∃ t : ∀ x, A x, ∀ x h, t x = s x h := by
  classical
  refine ⟨fun x => if h : x ∈ U then s x ⟨h⟩ else Classical.ofNonempty, fun x h => ?_⟩
  exact dite_eq_left h.down

namespace Sheets

/-- The family `s` defines a section in a neighborhood of `x`. -/
def RegAt (a : TopSheets A) (x : X) (s : ∀ y, A y) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ a.Good (U := U) (fun y _ => s y)

/-- The family `s` is regular at every point of `W` (equivalently in an
unspecified open neighborhood of `W`). Note this is not the same as restricting
to `W`, if `W` isn't open. -/
def RegOn (a : TopSheets A) (W : Set X) (s : ∀ y, A y) : Prop :=
  ∀ ⦃x⦄, x ∈ W → a.RegAt x s

variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}

theorem Good.regOn (h : a.Good (U := U) (fun y _ => s y)) : a.RegOn U s :=
  fun _ hx => ⟨U, hx, h⟩

theorem RegOn.good (h : a.RegOn U s) : a.Good (U := U) (fun y _ => s y) := by
  refine a.locality fun p hp => ?_
  obtain ⟨V, hx, hV⟩ := h hp.down
  exact ⟨U ⊓ V, ⟨hp.down, hx⟩, inf_le_left.hom, rfl, a.res inf_le_right.hom hV⟩

theorem regOn_iff_good :
    a.RegOn U s ↔ a.Good (U := U) (fun y _ => s y) :=
  ⟨RegOn.good, Good.regOn⟩

theorem RegAt.exists_regOn (h : a.RegAt x s) :
    ∃ U : Opens X, x ∈ U ∧ a.RegOn U s :=
  let ⟨U, hx, hU⟩ := h
  ⟨U, hx, hU.regOn⟩

theorem RegAt.eventually (h : a.RegAt x s) : ∀ᶠ y in 𝓝 x, a.RegAt y s :=
  let ⟨_, hx, hU⟩ := h.exists_regOn
  (TopSite.eventually_mem hx).mono fun _ hy => hU hy

theorem isOpen_regAt : IsOpen {x | a.RegAt x s} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => RegAt.eventually hx

theorem RegOn.mono (h : a.RegOn W s) (hsub : W' ⊆ W) : a.RegOn W' s :=
  fun _ hx => h (hsub hx)

theorem RegAt.congr (h : a.RegAt x s) (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    a.RegAt x t := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (h.eventually.and hst)
  have hs : a.RegOn U s := fun _ hy => (hU _ hy).1
  refine ⟨U, hx, ?_⟩
  have he : (fun y (_ : PLift (y ∈ U)) => s y) = (fun y _ => t y) :=
    funext fun y => funext fun hy => (hU y hy.down).2
  rw [← he]
  exact hs.good

theorem RegOn.congr (h : a.RegOn W s) (ho : IsOpen W) (hst : ∀ y ∈ W, s y = t y) :
    a.RegOn W t :=
  fun x hx => (h hx).congr ((show ∀ᶠ y in 𝓝 x, y ∈ W from ho.mem_nhds hx).mono hst)

theorem RegAt.eventuallyEq (hs : a.RegAt x s) (ht : a.RegAt x t)
    (he : s x = t x) : ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and ht.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hut : a.RegOn U t := fun _ hy => (hU _ hy).2
  obtain ⟨V, hy, _, -, hV⟩ := a.local_eq hus.good hut.good ⟨hx⟩ he
  exact (TopSite.eventually_mem hy.down).mono fun _ hz => hV _ ⟨hz⟩

theorem Good.exists_extend [∀ x, Nonempty (A x)] {r : (TopSite X).Fam A U} (hr : a.Good r) :
    ∃ s, a.RegOn U s ∧ ∀ y h, s y = r y h := by
  obtain ⟨s, he⟩ := TopSite.exists_extend r
  refine ⟨s, regOn_iff_good.mpr ?_, he⟩
  have : (fun y _ => s y) = r := funext fun y => funext (he y)
  rw [this]
  exact hr

theorem exists_regAt [∀ x, Nonempty (A x)] (a : TopSheets A) (v : A x) :
    ∃ s, a.RegAt x s ∧ s x = v := by
  obtain ⟨U, hx, r, hr, he⟩ := a.exists_good v
  obtain ⟨s, hs, hs'⟩ := hr.exists_extend
  exact ⟨s, hs hx.down, (hs' x hx).trans he⟩

theorem Global.regAt (h : a.Global s) (x : X) : a.RegAt x s := ⟨⊤, trivial, h ⊤⟩

theorem Global.regOn (h : a.Global s) (W : Set X) : a.RegOn W s := fun x _ => h.regAt x

theorem global_of_regAt (h : ∀ x, a.RegAt x s) : a.Global s :=
  fun _ => regOn_iff_good.mp (fun x _ => h x)

theorem global_iff_regAt : a.Global s ↔ ∀ x, a.RegAt x s :=
  ⟨fun h => h.regAt, global_of_regAt⟩

@[simp] theorem regOn_univ : a.RegOn Set.univ s ↔ a.Global s :=
  ⟨fun h => global_of_regAt (fun _ => h (Set.mem_univ _)), fun h => h.regOn _⟩

section

variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}

theorem Map.regAt (hf : a.Map b f) (hs : a.RegAt x s) :
    b.RegAt x (fun y => f y (s y)) :=
  let ⟨U, hx, hU⟩ := hs
  ⟨U, hx, hf hU⟩

theorem Map.regOn (hf : a.Map b f) (hs : a.RegOn W s) :
    b.RegOn W (fun y => f y (s y)) :=
  fun _ hx => hf.regAt (hs hx)

theorem Map₂.regAt (hg : a.Map₂ b d g) (hs : a.RegAt x s) (hr : b.RegAt x r) :
    d.RegAt x (fun y => g y (s y) (r y)) := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and hr.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hur : b.RegOn U r := fun _ hy => (hU _ hy).2
  exact ⟨U, hx, hg hus.good hur.good⟩

theorem Map₂.regOn (hg : a.Map₂ b d g) (hs : a.RegOn W s) (hr : b.RegOn W r) :
    d.RegOn W (fun y => g y (s y) (r y)) :=
  fun _ hx => hg.regAt (hs hx) (hr hx)

theorem Hom.regAt (F : a.Hom b) (hs : a.RegAt x s) : b.RegAt x (fun y => F y (s y)) :=
  F.map.regAt hs

theorem Hom.regOn (F : a.Hom b) (hs : a.RegOn W s) : b.RegOn W (fun y => F y (s y)) :=
  F.map.regOn hs

variable [∀ x, Nonempty (A x)]

theorem map_of_regAt (h : ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y))) :
    a.Map b f := by
  intro V s hs
  obtain ⟨s', hs', he⟩ := hs.exists_extend
  have he' : (fun y _ => s' y) = s := funext fun y => funext (he y)
  rw [← he']
  exact RegOn.good fun y hy => h y s' (hs' hy)

theorem map_iff_regAt :
    a.Map b f ↔ ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y)) :=
  ⟨fun hf _ _ => hf.regAt, map_of_regAt⟩

theorem eq_of_regAt {a' : TopSheets A}
    (h : ∀ x s, a.RegAt x s ↔ a'.RegAt x s) : a = a' := by
  have h1 : a.Map a' (fun _ x => x) := map_of_regAt fun x s => (h x s).mp
  have h2 : a'.Map a (fun _ x => x) := map_of_regAt fun x s => (h x s).mpr
  have : @a.Good = @a'.Good :=
    funext fun _ => funext fun _ => propext ⟨fun hs => h1 hs, fun hs => h2 hs⟩
  cases a; cases a'; exact (Sheets.mk.injEq ..).mpr this

variable [∀ x, Nonempty (B x)]

theorem map₂_of_regAt
    (h : ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y))) :
    a.Map₂ b d g := by
  intro V s r hs hr
  obtain ⟨s', hs', hse⟩ := hs.exists_extend
  obtain ⟨r', hr', hre⟩ := hr.exists_extend
  have hse' : (fun y _ => s' y) = s := funext fun y => funext (hse y)
  have hre' : (fun y _ => r' y) = r := funext fun y => funext (hre y)
  rw [← hse', ← hre']
  exact RegOn.good fun y hy => h y s' r' (hs' hy) (hr' hy)

theorem map₂_iff_regAt :
    a.Map₂ b d g ↔
      ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y)) :=
  ⟨fun hg _ _ _ => hg.regAt, map₂_of_regAt⟩

end

section Additive

variable [∀ x, AddCommGroup (A x)] [a.Additive]

theorem regAt_zero (a : TopSheets A) [a.Additive] (x : X) : a.RegAt x 0 :=
  (Additive.zero (a := a)).regAt x

theorem regOn_zero (a : TopSheets A) [a.Additive] (W : Set X) : a.RegOn W 0 :=
  (Additive.zero (a := a)).regOn W

theorem RegAt.add (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s + t) :=
  (Additive.add (a := a)).regAt hs ht

theorem RegAt.neg (hs : a.RegAt x s) : a.RegAt x (-s) :=
  (Additive.neg (a := a)).regAt hs

theorem RegAt.sub (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

def regAtAddSubgroup (a : TopSheets A) [a.Additive] (x : X) :
    AddSubgroup (∀ x, A x) := {
  carrier := {s | a.RegAt x s}
  , add_mem' := RegAt.add
  zero_mem' := a.regAt_zero x
  neg_mem' := RegAt.neg }

theorem RegAt.nsmul (hs : a.RegAt x s) (n : ℕ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).nsmul_mem hs n

theorem RegAt.zsmul (hs : a.RegAt x s) (n : ℤ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).zsmul_mem hs n

theorem regAt_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegAt x (f i)) : a.RegAt x (∑ i ∈ I, f i) :=
  (a.regAtAddSubgroup x).sum_mem h

theorem RegOn.add (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s + t) :=
  (Additive.add (a := a)).regOn hs ht

theorem RegOn.neg (hs : a.RegOn W s) : a.RegOn W (-s) :=
  (Additive.neg (a := a)).regOn hs

theorem RegOn.sub (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

def regOnAddSubgroup (a : TopSheets A) [a.Additive] (W : Set X) :
    AddSubgroup (∀ x, A x) := {
  carrier := {s | a.RegOn W s}
  , add_mem' := RegOn.add
  zero_mem' := a.regOn_zero W
  neg_mem' := RegOn.neg }

theorem RegOn.nsmul (hs : a.RegOn W s) (n : ℕ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).nsmul_mem hs n

theorem RegOn.zsmul (hs : a.RegOn W s) (n : ℤ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).zsmul_mem hs n

theorem regOn_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegOn W (f i)) : a.RegOn W (∑ i ∈ I, f i) :=
  (a.regOnAddSubgroup W).sum_mem h

end Additive

end Sheets

/-- Data of a sheaf on a space by a predicate of regularity at a point.
Equivalently `TopSheets A` if all stalks are nonempty. -/
structure SheetGerms (A : X → Type*) where
  RegAt (x : X) (s : ∀ y, A y) : Prop
  congr {x s t} : RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → RegAt x t
  eventually {x s} : RegAt x s → ∀ᶠ y in 𝓝 x, RegAt y s
  exists_regAt {x : X} (v : A x) : ∃ s, RegAt x s ∧ s x = v
  local_eq {x s t} : RegAt x s → RegAt x t → s x = t x → ∀ᶠ y in 𝓝 x, s y = t y

def Sheets.sheetGerms [∀ x, Nonempty (A x)] (a : TopSheets A) : SheetGerms A where
  RegAt := a.RegAt
  congr := Sheets.RegAt.congr
  eventually := Sheets.RegAt.eventually
  exists_regAt := a.exists_regAt
  local_eq := Sheets.RegAt.eventuallyEq

namespace SheetGerms

variable (g : SheetGerms A)

def sheets : TopSheets A where
  Good {U} s := ∀ x ∈ U, ∃ t, g.RegAt x t ∧ ∀ᶠ y in 𝓝 x, ∀ h, t y = s y h
  res f _ hs x hx := by
    obtain ⟨t, ht, he⟩ := hs x (f.le hx)
    exact ⟨t, ht, he.mono fun _ hy _ => hy _⟩
  locality h x hx := by
    obtain ⟨V, hy, f, -, hV⟩ := h x ⟨hx⟩
    obtain ⟨t, ht, he⟩ := hV x hy.down
    refine ⟨t, ht, ?_⟩
    filter_upwards [he, TopSite.eventually_mem hy.down] with y he' hy' h'
    rw [he' ⟨hy'⟩]
  exists_good v := by
    obtain ⟨s, hs, he⟩ := g.exists_regAt v
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, ⟨hx⟩, fun y _ => s y,
      fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩, he⟩
  local_eq {U s t} hs ht x hx he := by
    obtain ⟨s', hs', hse⟩ := hs x hx.down
    obtain ⟨t', ht', hte⟩ := ht x hx.down
    have he' : s' x = t' x := by rw [hse.self_of_nhds hx, hte.self_of_nhds hx, he]
    obtain ⟨V, hy, hV⟩ :=
      TopSite.exists_open_forall ((g.local_eq hs' ht' he').and (hse.and hte))
    refine ⟨U ⊓ V, ⟨hx.down, hy⟩, inf_le_left.hom, rfl, fun y hz => ?_⟩
    obtain ⟨hst, hss, htt⟩ := hV y hz.down.2
    rw [← hss, ← htt, hst]

@[simp] 
theorem regAt_sheets {x : X} {s : ∀ y, A y} : g.sheets.RegAt x s ↔ g.RegAt x s := by
  constructor
  · rintro ⟨U, hx, hs⟩
    obtain ⟨t, ht, he⟩ := hs x hx
    exact g.congr ht ((he.and (TopSite.eventually_mem hx)).mono fun _ hy => hy.1 ⟨hy.2⟩)
  · intro hs
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, hx, fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩⟩

def equiv [∀ x, Nonempty (A x)] : SheetGerms A ≃ TopSheets A where
  toFun := sheets
  invFun := Sheets.sheetGerms
  left_inv g := by
    have h : g.sheets.sheetGerms.RegAt = g.RegAt :=
      funext fun _ => funext fun _ => propext g.regAt_sheets
    cases g
    exact (SheetGerms.mk.injEq ..).mpr h
  right_inv _ := Sheets.eq_of_regAt fun _ _ => regAt_sheets _

end SheetGerms

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.TopSite.Local
section

/-!
# Local API for inverse image, sections, constant sheaves
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace TopSite

theorem map_id : map (ContinuousMap.id X) = Geom.id (TopSite X) :=
  geom_ext (fun _ => rfl)

theorem map_comp (f : C(Y, Z)) (g : C(X, Y)) : map (f.comp g) = (map f).comp (map g) :=
  geom_ext (fun _ => rfl)

theorem chart_good (U : Opens X) {V : Opens X}
    (s : (TopSite X).Fam ((TopSite X).ptOver U) V) : ((TopSite X).chart U).Good s :=
  over_good (Geom.id (TopSite X)) U s

theorem over_eq_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).over U = (TopSite X).chart (Opens.comap f U) :=
  Sheets.eq_of_le fun _ _ _ => chart_good _ _

theorem pull_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).pullSheets ((TopSite Y).chart U) = (TopSite X).chart (Opens.comap f U) :=
  ((map f).pull_chart U).trans (over_eq_chart f U)

theorem pull_id {A : X → Type*} (a : TopSheets A) :
    (map (ContinuousMap.id X)).pullSheets a = a :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hs =>
    (map (ContinuousMap.id X)).pull_good (u := fun _ h => h) trivial hs

theorem pull_comp {A : Z → Type*} (f : C(Y, Z)) (g : C(X, Y)) (a : TopSheets A) :
    (map (f.comp g)).pullSheets a = (map g).pullSheets ((map f).pullSheets a) := by
  apply Sheets.eq_of_le
  apply Geom.from_pull
  intro U s V t _
  have ht : ((map g).pullSheets ((map f).over U)).Good t := by
    rw [over_eq_chart]
    erw [pull_chart g (Opens.comap f U)]
    exact chart_good _ _
  exact (map g).pull_map ((map f).pullSec s).map ht

end TopSite

namespace Sheets

section Pull

variable {A : X → Type*} {B : Y → Type*} {a : TopSheets A} {b : TopSheets B}
variable {x : X} {U : Opens Y}

variable (f : C(X, Y))

theorem Good.pull {s : (TopSite Y).Fam B U} (h : b.Good s) :
    ((TopSite.map f).pullSheets b).Good (U := Opens.comap f U) (fun x hx => s (f x) hx) :=
  (TopSite.map f).pull_good (D := Opens.comap f U) (U := U) (u := fun _ h => h) trivial h

theorem RegAt.pull {s : ∀ y, B y} (h : b.RegAt (f x) s) :
    ((TopSite.map f).pullSheets b).RegAt x (fun z => s (f z)) :=
  let ⟨_, hx, hU⟩ := h
  ⟨_, hx, hU.pull f⟩

theorem RegOn.pull {s : ∀ y, B y} {W : Set Y} (h : b.RegOn W s) :
    ((TopSite.map f).pullSheets b).RegOn (f ⁻¹' W) (fun z => s (f z)) :=
  fun _ hz => (h hz).pull f

def Hom.pullOpen (s : b.Sec U) : ((TopSite.map f).pullSheets b).Sec (Opens.comap f U) :=
  mkSec _ _ (s.good.pull f)

@[simp] 
theorem Hom.pullOpen_app (s : b.Sec U) (x : X) (h) :
    s.pullOpen f x h = s (f x) h := rfl

variable {f}

theorem regAt_pull_iff [∀ y, Nonempty (B y)] {s : ∀ x, B (f x)} :
    ((TopSite.map f).pullSheets b).RegAt x s ↔
      ∃ t, b.RegAt (f x) t ∧ ∀ᶠ z in 𝓝 x, t (f z) = s z := by
  constructor
  · intro hs
    obtain ⟨t, ht, he⟩ := b.exists_regAt (s x)
    exact ⟨t, ht, (ht.pull f).eventuallyEq hs he⟩
  · rintro ⟨t, ht, he⟩
    exact (ht.pull f).congr he

variable {m : ∀ x, B (f x) → A x}

theorem map_pull_iff [∀ y, Nonempty (B y)] :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ x s, b.RegAt (f x) s → a.RegAt x (fun z => m z (s (f z))) := by
  constructor
  · exact fun h _ _ hs => h.regAt (hs.pull f)
  · intro h
    refine map_of_regAt fun x s hs => ?_
    obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp hs
    exact (h x t ht).congr (he.mono fun z => congrArg (m z))

theorem map_pull_iff_good :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ (V : Opens Y) (s : (TopSite Y).Fam B V), b.Good s →
        a.Good (U := Opens.comap f V) (fun x hx => m x (s (f x) hx)) := by
  constructor
  · exact fun h _ _ hs => h (hs.pull f)
  · intro h
    apply Geom.from_pull
    intro V s
    rw [TopSite.over_eq_chart]
    exact (h _ _ s.good).map

end Pull

section Good

variable {A : X → Type*} {a : TopSheets A} {x : X} {U V : Opens X}
variable {s : (TopSite X).Fam A U} {t : (TopSite X).Fam A V}

theorem Good.eventuallyEq (hs : a.Good s) (ht : a.Good t)
    {hx kx} (h : s x hx = t x kx) :
    ∀ᶠ y in 𝓝 x, ∀ hy ky, s y hy = t y ky := by
  let i : U ⊓ V ⟶ U := inf_le_left.hom
  let j : U ⊓ V ⟶ V := inf_le_right.hom
  obtain ⟨_, hz, _, -, hW⟩ := a.local_eq (hs.res i) (ht.res j)
    (p := x) ⟨hx.down, kx.down⟩ h
  exact (TopSite.eventually_mem hz.down).mono fun y hy _ _ => hW y ⟨hy⟩

theorem Good.isOpen_eq (hs : a.Good s) (ht : a.Good t) :
    IsOpen {x | ∃ hx kx, s x hx = t x kx} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, kx, h⟩
  filter_upwards [TopSite.eventually_mem hx.down, TopSite.eventually_mem kx.down,
    hs.eventuallyEq ht h] with y hy ky eq
  exact ⟨⟨hy⟩, ⟨ky⟩, eq _ _⟩

theorem good_of_isOpen_eq
    (h : ∀ (V : Opens X) (t : (TopSite X).Fam A V), a.Good t →
      IsOpen {x | ∃ hx kx, s x hx = t x kx}) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, kx, t, ht, e⟩ := a.exists_good (s x hx)
  let W : Opens X := ⟨_, h V t ht⟩
  have i : W ≤ U := by rintro _ ⟨hy, -⟩; exact hy.down
  have j : W ≤ V := by rintro _ ⟨_, ky, -⟩; exact ky.down
  refine ⟨W, ⟨hx, kx, e.symm⟩, i.hom, rfl, (ht.res j.hom).congr fun y hy => ?_⟩
  obtain ⟨hy', ky, e'⟩ := hy.down
  exact e'.symm

/-- Reflection of the section property along `f` inducing the final
topology on `U`. -/
theorem good_of_pull (f : C(Y, X))
    (hf : ∀ W : Set X, W ⊆ U → IsOpen (f ⁻¹' W) → IsOpen W)
    (h : ((TopSite.map f).pullSheets a).Good (U := Opens.comap f U)
      (fun y hy => s (f y) hy)) :
    a.Good s := by
  refine good_of_isOpen_eq fun V t ht => hf _ (fun _ h => ?_) ?_
  · obtain ⟨hy, -⟩ := h
    exact hy.down
  exact h.isOpen_eq (ht.pull f)

end Good

end Sheets

namespace TopSite

abbrev val (W : Set X) : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev subtype (W : Set X) := map (val W)

end TopSite

namespace Sheets

section Subtype

variable {A : X → Type*} {a : TopSheets A} {U : Opens X}

/-- Restriction to a subspace. -/
abbrev onSet (a : TopSheets A) (W : Set X) : TopSheets (fun x : W => A x) :=
  (TopSite.subtype W).pullSheets a

theorem RegOn.global_onSet {s : ∀ x, A x} {W : Set X} (h : a.RegOn W s) :
    (a.onSet W).Global (fun x => s x) :=
  global_of_regAt fun x => (h x.property).pull (TopSite.val W)

theorem good_iff_global_onSet {s : (TopSite X).Fam A U} :
    a.Good s ↔ (a.onSet U).Global (fun x => s x ⟨x.property⟩) := by
  constructor
  · intro hs V
    have h : V ≤ Opens.comap (TopSite.val U) U := fun x _ => x.property
    exact (hs.pull (TopSite.val U)).res h.hom
  · intro hs
    refine good_of_pull (TopSite.val U) ?_ (hs _)
    intro W hW ho
    have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
      Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hW)
    exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho

theorem regOn_iff_global_onSet {W : Set X} (ho : IsOpen W) {s : ∀ x, A x} :
    a.RegOn W s ↔ (a.onSet W).Global (fun x => s x) :=
  (regOn_iff_good (U := ⟨W, ho⟩)).trans good_iff_global_onSet

def secEquivOnSet (a : TopSheets A) (U : Opens X) : a.Sec U ≃ (a.onSet U).Sections where
  toFun s := mkGlobal _ _ (good_iff_global_onSet.mp s.good)
  invFun t := mkSec _ (fun x hx => t ⟨x, hx.down⟩ ()) (good_iff_global_onSet.mpr t.isGlobal)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] 
theorem secEquivOnSet_app (s : a.Sec U) (x : U) :
    a.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp] 
theorem secEquivOnSet_symm_app (s : (a.onSet U).Sections) (x hx) :
    (a.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

end Subtype

section Const

variable {R : Type*}

theorem regAt_const_iff {x : X} {s : X → R} :
    (const (TopSite X) R).RegAt x s ↔ ∀ᶠ y in 𝓝 x, s y = s x :=
  let h := (global_const (TopSite X) (s x)).regAt x
  ⟨fun hs => hs.eventuallyEq h rfl, fun hs => h.congr (hs.mono fun _ => Eq.symm)⟩

theorem global_const_iff {s : X → R} :
    (const (TopSite X) R).Global s ↔ IsLocallyConstant s := by
  rw [global_iff_regAt, IsLocallyConstant.iff_eventually_eq]
  exact forall_congr' fun _ => regAt_const_iff

theorem onSet_const (W : Set X) :
    (const (TopSite X) R).onSet W = const (TopSite W) R :=
  (TopSite.subtype W).pull_const R

theorem good_const_iff {U : Opens X} {s : (TopSite X).Fam (fun _ => R) U} :
    (const (TopSite X) R).Good s ↔
      IsLocallyConstant (fun x : U => s x ⟨x.property⟩) := by
  rw [good_iff_global_onSet, onSet_const, global_const_iff]
  rfl

end Const

section Extension

variable {A : X → Type*} {a : TopSheets A} {U : Opens X}

/-- Create a section from a family regular on an open set. -/
def RegOn.sec {s : ∀ x, A x} (h : a.RegOn U s) : a.Sec U := mkSec _ _ h.good

@[simp] theorem RegOn.sec_app {s : ∀ x, A x} (h : a.RegOn U s) (x hx) :
    h.sec x hx = s x := rfl

namespace Hom

variable [∀ x, Zero (A x)] (s : a.Sec U)

open Classical in
/-- Extend a section as a family on the whole space, by zero (of course, not
necessarily regular outside its domain). -/
def extend (x : X) : A x :=
  if h : x ∈ U then s x ⟨h⟩ else 0

@[simp] 
theorem extend_of_mem {x : X} (h : x ∈ U) : s.extend x = s x ⟨h⟩ :=
  dite_eq_left h

@[simp] 
theorem extend_of_notMem {x : X} (h : x ∉ U) : s.extend x = 0 :=
  dite_eq_right h

theorem regOn_extend : a.RegOn U s.extend :=
  Good.regOn (s.good.congr fun _ h => (s.extend_of_mem h.down).symm)

@[simp] 
theorem sec_extend : s.regOn_extend.sec = s :=
  Hom.ext (funext fun _ => funext fun h => s.extend_of_mem h.down)

theorem extend_injective : Function.Injective (extend (a := a) (U := U)) := by
  intro s t e
  refine Hom.ext (funext fun x => funext fun h => ?_)
  exact (s.extend_of_mem h.down).symm.trans ((congrFun e x).trans (t.extend_of_mem h.down))

end Hom

section

variable [∀ x, AddCommGroup (A x)] [a.Additive]

@[simp] 
theorem Hom.extend_zero : (0 : a.Sec U).extend = 0 := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx]
    rfl
  · exact extend_of_notMem _ hx

@[simp] 
theorem Hom.extend_add (s t : a.Sec U) : (s + t).extend = s.extend + t.extend := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx, Pi.add_apply, extend_of_mem _ hx, extend_of_mem _ hx]
    rfl
  · simp [hx]

def extendAddHom (a : TopSheets A) [a.Additive] (U : Opens X) :
    a.Sec U →+ ∀ x, A x where
  toFun := Hom.extend
  map_zero' := Hom.extend_zero
  map_add' := Hom.extend_add

@[simp] theorem extendAddHom_apply (s : a.Sec U) : a.extendAddHom U s = s.extend := rfl

end

end Extension

section Local

variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}
variable {s : ∀ x, A x} {x : X} {m : ∀ x, A x → B x}

/-- Regularity at the image point can be checked after an open (at
the source point) base change. -/
theorem regAt_of_pull (f : C(Y, X)) (y : Y) (hf : 𝓝 (f y) ≤ Filter.map f (𝓝 y))
    (h : ((TopSite.map f).pullSheets a).RegAt y (fun z => s (f z))) :
    a.RegAt (f y) s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp h
  exact ht.congr (Eventually.filter_mono hf (eventually_map.mpr he))

theorem Map.exists_lift_regAt (hm : a.Map b m) [∀ x, Nonempty (A x)]
    {t : ∀ x, B x} (ht : b.RegAt x t) (v : A x) (hv : m x v = t x) :
    ∃ s, a.RegAt x s ∧ s x = v ∧ ∀ᶠ z in 𝓝 x, m z (s z) = t z := by
  obtain ⟨s, hs, rfl⟩ := a.exists_regAt v
  exact ⟨s, hs, rfl, (hm.regAt hs).eventuallyEq ht hv⟩

theorem Map.reflect_regAt (hm : a.Map b m)
    (hi : ∀ᶠ z in 𝓝 x, Function.Injective (m z))
    (h : b.RegAt x (fun z => m z (s z))) :
    a.RegAt x s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, -, he⟩ := hm.exists_lift_regAt h (s x) rfl
  exact ht.congr ((hi.and he).mono fun _ hz => hz.1 hz.2)

end Local

end Sheets

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.TopSite.Total
section

/-!
# Total space of a sheaf

For `a : TopSheets A`, we give the total space of the family `A` its
étalé-space topology and set up the dictionary between sheaves and local
homeomorphisms:

* `a.Total` projected to the base by `Sheets.Total.base`
* `a.Good` iff continuity into the total space
* `a.Map b` iff continuity between total spaces
* `Sheets.ofFiber`: conversely, the sheaf corresponding to a local
  homeomorphism; its total space is canonically homeomorphic to the
  original space.
* Total space of the inverse image sheaf is obtained by base change.

Using the given fibers directly (as opposed to
`TopCat.Presheaf.EtaleSpace` with stalks defined via colimits) allows for
arbitrarily large stalks and convenient strict compatibilities.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets

open CategoryTheory TopologicalSpace Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {a : TopSheets A}
variable {Z : Type*} [TopologicalSpace Z]

/-- The total space (étalé space). -/
structure Total (a : TopSheets A) where
  base : X
  fiber : A base

instance (a : TopSheets A) : TopologicalSpace a.Total :=
  ⨆ (U : Opens X) (s : a.Sec U),
    .coinduced (fun x : U => ⟨x, s x ⟨x.property⟩⟩) inferInstance

variable {U : Opens X}

/-- The graph of a family on an open subset. -/
abbrev graph (a : TopSheets A) (s : (TopSite X).Fam A U) (x : U) : a.Total :=
  ⟨x, s x ⟨x.property⟩⟩

theorem Total.isOpen_iff {W : Set a.Total} :
    IsOpen W ↔ ∀ (U : Opens X) (s : a.Sec U), IsOpen (a.graph s ⁻¹' W) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem Good.continuous_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    Continuous (a.graph s) :=
  continuous_def.mpr fun _ ho => Total.isOpen_iff.mp ho U (mkSec _ _ h)

theorem Total.continuous_iff {f : a.Total → Z} :
    Continuous f ↔ ∀ (U : Opens X) (s : a.Sec U), Continuous (fun x : U => f (a.graph s x)) := by
  constructor
  · exact fun hf _ s => hf.comp s.good.continuous_graph
  · intro h
    exact continuous_def.mpr fun _ ho => isOpen_iff.mpr fun _ s => ho.preimage (h _ s)

theorem Total.continuous_base (a : TopSheets A) : Continuous (base (a := a)) :=
  continuous_iff.mpr fun _ _ => continuous_subtype_val

theorem mem_range_graph {s : (TopSite X).Fam A U} {z : a.Total} :
    z ∈ Set.range (a.graph s) ↔ ∃ h, s z.base h = z.fiber := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.property⟩, rfl⟩
  · rintro ⟨h, he⟩
    exact ⟨⟨z.base, h.down⟩, congrArg (Total.mk z.base) he⟩

theorem Good.isOpen_range_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    IsOpen (Set.range (a.graph s)) := by
  refine Total.isOpen_iff.mpr fun V t => ?_
  have e : a.graph t ⁻¹' Set.range (a.graph s) =
      Subtype.val ⁻¹' {x | ∃ hx kx, s x hx = t x kx} := by
    ext x
    rw [Set.mem_preimage, mem_range_graph]
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, ⟨x.property⟩, he⟩,
      fun ⟨hx, _, he⟩ => ⟨hx, he⟩⟩
  rw [e]
  exact (h.isOpen_eq t.good).preimage continuous_subtype_val

theorem Total.exists_sec (z : a.Total) :
    ∃ (U : Opens X) (s : a.Sec U), z ∈ Set.range (a.graph s) := by
  obtain ⟨U, hx, s, hs, he⟩ := a.exists_good z.fiber
  exact ⟨U, mkSec _ _ hs, mem_range_graph.mpr ⟨hx, he⟩⟩

namespace Total

theorem isOpenMap_base (a : TopSheets A) : IsOpenMap (base (a := a)) := by
  intro W ho
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨U, s, x, rfl⟩ := z.exists_sec
  exact ⟨Subtype.val '' (a.graph s ⁻¹' W), by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨_, hy, rfl⟩,
    U.isOpen.isOpenMap_subtype_val _ (isOpen_iff.mp ho _ s), x, hz, rfl⟩

theorem isLocalHomeomorph_base (a : TopSheets A) : IsLocalHomeomorph (base (a := a)) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun z => ?_
  obtain ⟨U, s, hz⟩ := z.exists_sec
  have ho := s.good.isOpen_range_graph
  refine ⟨_, ho.mem_nhds hz,
    .of_continuous_injective_isOpenMap ((continuous_base a).comp continuous_subtype_val) ?_
      ((isOpenMap_base a).comp ho.isOpenMap_subtype_val)⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
  obtain rfl : x = y := Subtype.ext h
  rfl

end Total

section Lift

variable {p : Z → Y}

/-- Given a local homeomorphism `p : Z → Y` and a family `A` on `X`
identified with the pullback of `p` along `f : X → Y`, this is the sheaf of
continuous lifts. -/
def ofLift (hp : IsLocalHomeomorph p) (f : C(X, Y))
    (e : ∀ x, A x ≃ {z : Z // p z = f x}) : TopSheets A where
  Good {U} s := Continuous fun x : U => (e x (s x ⟨x.property⟩)).val
  res i _ h := h.comp (continuous_inclusion i.le)
  locality {U s} h := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨V, hx, i, -, hV⟩ := h x ⟨x.property⟩
    have hi : IsOpenEmbedding (Set.inclusion i.le : V → U) :=
      IsOpenEmbedding.inclusion _ (V.isOpen.preimage continuous_subtype_val)
    exact (hi.continuousAt_iff (x := (⟨x, hx.down⟩ : V))
      (g := fun y : U => (e y (s y ⟨y.property⟩)).val)).mp hV.continuousAt
  exists_good {x} v := by
    obtain ⟨g, hx, rfl⟩ := hp (e x v).val
    have hx' : f x ∈ g.target := (e x v).property ▸ g.map_source hx
    let U : Opens X := ⟨f ⁻¹' g.target, g.open_target.preimage f.continuous⟩
    refine ⟨U, ⟨hx'⟩, fun y hy => (e y).symm ⟨g.symm (f y), g.right_inv hy.down⟩, ?_, ?_⟩
    · simp only [Equiv.apply_symm_apply]
      exact g.symm.continuousOn.comp_continuous
        (f.continuous.comp continuous_subtype_val) (fun y : U => y.property)
    · apply (e x).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact (congrArg g.symm (e x v).property.symm).trans (g.left_inv hx)
  local_eq {U s t} hs ht x hx h := by
    have ho := hp.isLocallyInjective.isOpen_eqLocus hs ht
      (funext fun y => (e y _).property.trans (e y _).property.symm)
    let V : Opens X := ⟨_, U.isOpen.isOpenMap_subtype_val _ ho⟩
    have hV : V ≤ U := by
      rintro _ ⟨z, -, rfl⟩
      exact z.property
    refine ⟨V, ⟨⟨x, hx.down⟩, congrArg (fun b => (e x b).val) h, rfl⟩, hV.hom, rfl, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (e z).injective (Subtype.ext hz)

theorem pull_ofLift (hp : IsLocalHomeomorph p) (f : C(X, Y))
    (e : ∀ x, A x ≃ {z : Z // p z = f x}) {T : Type} [TopologicalSpace T] (g : C(T, X)) :
    (TopSite.map g).pullSheets (ofLift hp f e) =
      ofLift hp (f.comp g) (fun t => e (g t)) := by
  apply eq_of_le
  rw [map_pull_iff_good]
  intro V s h
  change Continuous _ at h
  let i (x : Opens.comap g V) : V := ⟨g x, x.property⟩
  have hi : Continuous i := (g.continuous.comp continuous_subtype_val).subtype_mk _
  exact h.comp hi

/-- Sheaf of continuous sections of a local homeomorphism. -/
def ofFiber (hp : IsLocalHomeomorph p) :
    TopSheets (fun y => {z : Z // p z = y}) :=
  ofLift hp (ContinuousMap.id Y) (fun _ => Equiv.refl _)

def totalFiberEquiv (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ Z where
  toFun z := z.fiber.val
  invFun z := ⟨p z, ⟨z, rfl⟩⟩
  left_inv := by rintro ⟨_, z, rfl⟩; rfl
  right_inv _ := rfl

/-- Canonical identification of the total space with the domain of the
local homeomorphism. -/
def totalFiber (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ₜ Z :=
  have hc : Continuous (totalFiberEquiv hp) :=
    Total.continuous_iff.mpr fun _ s => s.good
  have hl : IsLocalHomeomorph (p ∘ totalFiberEquiv hp) := by
    rw [show p ∘ totalFiberEquiv hp = Total.base from funext fun z => z.fiber.property]
    exact Total.isLocalHomeomorph_base _
  (totalFiberEquiv hp).toHomeomorphOfContinuousOpen hc (hl.of_comp hp hc).isOpenMap

@[simp] theorem totalFiber_apply (hp : IsLocalHomeomorph p) (z) :
    totalFiber hp z = z.fiber.val := rfl

@[simp] theorem totalFiber_symm_apply (hp : IsLocalHomeomorph p) (z) :
    (totalFiber hp).symm z = ⟨p z, ⟨z, rfl⟩⟩ := rfl

end Lift

def Total.fiberEquiv (a : TopSheets A) (x : X) :
    A x ≃ {z : a.Total // z.base = x} where
  toFun v := ⟨⟨x, v⟩, rfl⟩
  invFun z := z.property ▸ z.val.fiber
  left_inv _ := rfl
  right_inv := by rintro ⟨z, rfl⟩; rfl

theorem ofLift_total (a : TopSheets A) :
    ofLift (Total.isLocalHomeomorph_base a) (ContinuousMap.id X) (Total.fiberEquiv a) = a :=
  Eq.symm <| eq_of_le fun _ _ hs => hs.continuous_graph

theorem good_iff_continuous_graph {s : (TopSite X).Fam A U} :
    a.Good s ↔ Continuous (a.graph s) :=
  Iff.of_eq (congrArg (fun b => b.Good s) (ofLift_total a).symm)

theorem global_iff_continuous {s : ∀ x, A x} :
    a.Global s ↔ Continuous (fun x => (⟨x, s x⟩ : a.Total)) := by
  refine ⟨fun h => ?_, fun h V => good_iff_continuous_graph.mpr (h.comp continuous_subtype_val)⟩
  let i (x : X) : (⊤ : Opens X) := ⟨x, trivial⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  exact (h ⊤).continuous_graph.comp hi

theorem regAt_iff_continuousAt {s : ∀ x, A x} {x : X} :
    a.RegAt x s ↔ ContinuousAt (fun y => (⟨y, s y⟩ : a.Total)) x := by
  constructor
  · rintro ⟨V, hx, h⟩
    exact (V.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := (⟨x, hx⟩ : V))).mp h.continuous_graph.continuousAt
  · intro h
    let : ∀ y, Nonempty (A y) := fun y => ⟨s y⟩
    obtain ⟨t, ⟨V, hx, ht⟩, he⟩ := a.exists_regAt (s x)
    refine (show a.RegAt x t from ⟨V, hx, ht⟩).congr ?_
    filter_upwards [h.preimage_mem_nhds (ht.isOpen_range_graph.mem_nhds
      (mem_range_graph.mpr ⟨⟨hx⟩, he⟩))] with y hy
    obtain ⟨_, e⟩ := mem_range_graph.mp hy
    exact e

section Map

variable {B : X → Type*} {b : TopSheets B}

/-- Action on total spaces, for any family of maps. -/
def Total.map (f : ∀ x, A x → B x) (z : a.Total) : b.Total :=
  ⟨z.base, f z.base z.fiber⟩

theorem map_iff_continuous {f : ∀ x, A x → B x} :
    a.Map b f ↔ Continuous (Total.map f : a.Total → b.Total) := by
  refine ⟨fun h => Total.continuous_iff.mpr fun _ s => (h s.good).continuous_graph, ?_⟩
  exact fun hf _ _ h => good_iff_continuous_graph.mpr (hf.comp h.continuous_graph)

theorem Map.isLocalHomeomorph {f : ∀ x, A x → B x} (hf : a.Map b f) :
    IsLocalHomeomorph (Total.map f : a.Total → b.Total) :=
  IsLocalHomeomorph.of_comp (g := Total.base) (Total.isLocalHomeomorph_base a)
    (Total.isLocalHomeomorph_base b) (map_iff_continuous.mp hf)

end Map

section Pull

variable (f : C(Y, X))

theorem pull_eq_ofLift (a : TopSheets A) :
    (TopSite.map f).pullSheets a =
      ofLift (Total.isLocalHomeomorph_base a) f (fun y => Total.fiberEquiv a (f y)) := by
  conv_lhs => rw [← ofLift_total a]
  exact pull_ofLift _ _ _ _

theorem good_pull_iff_continuous {V : Opens Y}
    {s : (TopSite Y).Fam (fun y => A (f y)) V} :
    ((TopSite.map f).pullSheets a).Good s ↔
      Continuous (fun y : V => (⟨f y, s y ⟨y.property⟩⟩ : a.Total)) := by
  rw [pull_eq_ofLift]
  rfl

theorem global_pull_iff_continuous {s : ∀ y, A (f y)} :
    ((TopSite.map f).pullSheets a).Global s ↔
      Continuous (fun y => (⟨f y, s y⟩ : a.Total)) := by
  refine ⟨fun h => ?_, fun h V => (good_pull_iff_continuous f).mpr
    (h.comp continuous_subtype_val)⟩
  let i (y : Y) : (⊤ : Opens Y) := ⟨y, trivial⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  exact ((good_pull_iff_continuous f).mp (h ⊤)).comp hi

namespace Total

def pullProj (z : ((TopSite.map f).pullSheets a).Total) : a.Total :=
  ⟨f z.base, z.fiber⟩

theorem continuous_pullProj :
    Continuous (pullProj f (a := a)) :=
  continuous_iff.mpr fun _ s => (good_pull_iff_continuous f).mp s.good

theorem ext_pull {z z' : ((TopSite.map f).pullSheets a).Total}
    (h : z.base = z'.base) (h' : pullProj f z = pullProj f z') : z = z' := by
  rcases z with ⟨y, v⟩
  rcases z' with ⟨y', v'⟩
  change y = y' at h
  subst y'
  obtain rfl := eq_of_heq (Total.mk.inj h').2
  rfl

theorem tendsto_pull_iff {ι : Type*} {l : Filter ι}
    {s : ι → ((TopSite.map f).pullSheets a).Total} {z} :
    Tendsto s l (𝓝 z) ↔
      Tendsto (fun i => (s i).base) l (𝓝 z.base) ∧
      Tendsto (fun i => pullProj f (s i)) l (𝓝 (pullProj f z)) := by
  refine ⟨fun h => ⟨((continuous_base _).tendsto _).comp h,
    ((continuous_pullProj f).tendsto _).comp h⟩, ?_⟩
  rintro ⟨hb, hp⟩ W hW
  obtain ⟨V, hVW, hV, hz⟩ := mem_nhds_iff.mp hW
  obtain ⟨O, hO, hz', hi⟩ := (isLocalHomeomorph_base a).isLocallyInjective (pullProj f z)
  have hopen := isOpenMap_base _ _ (hV.inter (hO.preimage (continuous_pullProj f)))
  change s ⁻¹' W ∈ l
  filter_upwards [hb.eventually (hopen.mem_nhds ⟨z, ⟨hz, hz'⟩, rfl⟩),
    hp.eventually (hO.mem_nhds hz')]
  rintro i ⟨t, ⟨ht, ht'⟩, he⟩ h
  have : t = s i := ext_pull f he (hi ht' h (congrArg f he))
  exact hVW (this ▸ ht)

theorem continuous_pull_iff {s : Z → ((TopSite.map f).pullSheets a).Total} :
    Continuous s ↔ Continuous (fun z => (s z).base) ∧ Continuous (fun z => pullProj f (s z)) := by
  simp only [continuous_iff_continuousAt, ContinuousAt]
  rw [← forall_and]
  exact forall_congr' fun _ => tendsto_pull_iff f

/-- Total space of the pullback is a fiber product. -/
def pullHomeomorph (a : TopSheets A) :
    ((TopSite.map f).pullSheets a).Total ≃ₜ {p : Y × a.Total // f p.1 = p.2.base} where
  toFun z := ⟨(z.base, pullProj f z), rfl⟩
  invFun p := ⟨p.val.1, show A (f p.val.1) from p.property.symm ▸ p.val.2.fiber⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨y, x, v⟩, e⟩; change f y = x at e; subst x; rfl
  continuous_toFun := ((continuous_base _).prodMk (continuous_pullProj f)).subtype_mk _
  continuous_invFun := by
    refine (continuous_pull_iff f).mpr ⟨continuous_subtype_val.fst,
      continuous_subtype_val.snd.congr ?_⟩
    rintro ⟨⟨y, x, v⟩, e⟩
    change f y = x at e
    subst x
    rfl

end Total

end Pull

end OAI.NumberTheory.Transcendence.Sheets

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.Assoc
section

/-!
# Sheafification

For a presheaf of sets or abelian groups, its associated concrete sheaf.
Stalks are the filtered colimits over pointed neighborhoods as usual.
Unrestricted universe levels.

Use the section-to-stalk maps and the explicit equality criterion; one can
also lift compatible families of maps from presheaf sections to an arbitrary
target sheaf. This even works for a comparison over any geometric map, not
necessarily between charts (e.g., the site morphism from analytification
to the étale site).
-/

section

namespace OAI.NumberTheory.Transcendence.Site
open CategoryTheory Opposite

universe u v
variable (S : Site.{u})

abbrev fiber (p : S.pt) : S.Obj ⥤ Type where
  obj U := S.ptOver U p
  map f := ↾(S.map f p)
  map_id U := by ext; exact S.map_id ..
  map_comp f g := by ext; exact S.map_comp ..

instance (p : S.pt) : IsCofiltered (S.fiber p).Elements where
  nonempty := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨(S.fiber p).elementsMk U y.some⟩
  cone_objs X Y := by
    obtain ⟨W, z, f, g, h, k⟩ := S.refine_pair X.2 Y.2
    exact ⟨(S.fiber p).elementsMk W z, ⟨f,h⟩, ⟨g,k⟩, trivial⟩
  cone_maps X Y f g := by
    obtain ⟨W, z, i, h, k⟩ := S.refine_eq f.1 g.1 X.2 (f.2.trans g.2.symm)
    exact ⟨(S.fiber p).elementsMk W z, ⟨i,h⟩, Functor.Elements.Hom.ext k⟩

variable (P : S.Objᵒᵖ ⥤ Type v)

def Stalk (p : S.pt) : Type (max u v) :=
  ((Functor.Elements.π (S.fiber p)).op ⋙ P).ColimitType

def germ {U : S.Obj} {p : S.pt} (x : S.ptOver U p) (s : P.obj (op U)) :
    S.Stalk P p :=
  ((Functor.Elements.π (S.fiber p)).op ⋙ P).ιColimitType (op ((S.fiber p).elementsMk U x)) s

variable {U V : S.Obj} {p : S.pt}

lemma germ_map (f : V ⟶ U) (y : S.ptOver V p) (s : P.obj (op U)) :
    S.germ P y (P.map f.op s) = S.germ P (S.map f p y) s :=
  ((Functor.Elements.π (S.fiber p)).op ⋙ P).ιColimitType_map
    (show (S.fiber p).elementsMk V y ⟶ (S.fiber p).elementsMk U (S.map f p y)
      from ⟨f, rfl⟩).op s

lemma germ_eq (x : S.ptOver U p) (s t : P.obj (op U)) :
    S.germ P x s = S.germ P x t ↔
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      P.map i.op s = P.map i.op t := by
  refine (((Functor.Elements.π (S.fiber p)).op ⋙ P).ιColimitType_eq_iff_of_isFiltered'
    (j := op ((S.fiber p).elementsMk U x)) s t).trans ?_
  constructor
  · rintro ⟨⟨q⟩, i, e⟩
    exact ⟨q.obj, q.val, i.unop.hom, i.unop.map_val, e⟩
  · rintro ⟨V, y, i, h, e⟩
    let f : (S.fiber p).elementsMk V y ⟶ (S.fiber p).elementsMk U x := ⟨i, h⟩
    exact ⟨op ((S.fiber p).elementsMk V y), f.op, e⟩

lemma germ_surj (a : S.Stalk P p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj (op U)), S.germ P x s = a := by
  obtain ⟨⟨q⟩, s, e⟩ :=
    ((Functor.Elements.π (S.fiber p)).op ⋙ P).ιColimitType_jointly_surjective a
  exact ⟨q.obj, q.val, s, e⟩

lemma germ_surj_over (a : S.Stalk P p) (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t, S.germ P y t = a := by
  obtain ⟨W,z,s,rfl⟩ := S.germ_surj P a
  obtain ⟨V,y,i,j,rfl,rfl⟩ := S.refine_pair x z
  exact ⟨V,y,i,rfl,_,S.germ_map P j y s⟩

lemma germ_surj₂ (Q : S.Objᵒᵖ ⥤ Type*) (a : S.Stalk P p) (b : S.Stalk Q p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj (op U)) (t : Q.obj (op U)),
      S.germ P x s = a ∧ S.germ Q x t = b := by
  obtain ⟨V,y,s,rfl⟩ := S.germ_surj P a
  obtain ⟨U,x,i,rfl,t,e⟩ := S.germ_surj_over Q b y
  exact ⟨U,x,_,t,S.germ_map P i x s,e⟩

lemma germ_surj₃ (Q R : S.Objᵒᵖ ⥤ Type*) (a : S.Stalk P p) (b : S.Stalk Q p)
    (c : S.Stalk R p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj (op U))
      (t : Q.obj (op U)) (v : R.obj (op U)),
      S.germ P x s = a ∧ S.germ Q x t = b ∧ S.germ R x v = c := by
  obtain ⟨V,y,s,t,rfl,rfl⟩ := S.germ_surj₂ P Q a b
  obtain ⟨U,x,i,rfl,v,e⟩ := S.germ_surj_over R c y
  exact ⟨U,x,_,_,v,S.germ_map P i x s,S.germ_map Q i x t,e⟩

section
variable (Q : S.Objᵒᵖ ⥤ Type*) {Z : Type*}
variable (m : ∀ U, S.ptOver U p → P.obj (op U) → Q.obj (op U) → Z)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s t,
  m V y (P.map i.op s) (Q.map i.op t) = m U (S.map i p y) s t)
include h

private lemma lift2_aux (x : S.ptOver U p) (s s' : P.obj (op U)) (t t' : Q.obj (op U))
    (hs : S.germ P x s = S.germ P x s') (ht : S.germ Q x t = S.germ Q x t') :
    m U x s t = m U x s' t' := by
  apply Eq.trans (b := m U x s' t)
  · obtain ⟨V,y,i,rfl,e⟩ := (S.germ_eq ..).mp hs
    rw [← h, ← h, e]
  · obtain ⟨V,y,i,rfl,e⟩ := (S.germ_eq ..).mp ht
    rw [← h, ← h, e]

lemma exists_germLift₂ (a : S.Stalk P p) (b : S.Stalk Q p) :
    ∃ z, ∀ U x s t, S.germ P x s = a → S.germ Q x t = b → z = m U x s t := by
  obtain ⟨U,x,s,t,rfl,rfl⟩ := S.germ_surj₂ P Q a b
  refine ⟨m U x s t, fun V y s' t' hs ht => ?_⟩
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← h, ← h]
  apply lift2_aux S P Q m h
  · rw [germ_map, germ_map, hs]
  · rw [germ_map, germ_map, ht]

noncomputable def germLift₂ (a : S.Stalk P p) (b : S.Stalk Q p) : Z :=
  (S.exists_germLift₂ P Q m h a b).choose

lemma germLift₂_germ (x : S.ptOver U p) (s t) :
    S.germLift₂ P Q m h (S.germ P x s) (S.germ Q x t) = m U x s t :=
  (S.exists_germLift₂ P Q m h _ _).choose_spec _ _ _ _ rfl rfl

end

def germLift {Z : Type*} (m : ∀ U, S.ptOver U p → P.obj (op U) → Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
      m V y (P.map i.op s) = m U (S.map i p y) s) :
    S.Stalk P p → Z :=
  ((Functor.Elements.π (S.fiber p)).op ⋙ P).descColimitType {
    pt := Z
    ι j := m _ j.unop.2
    ι_naturality {_ j'} f := funext fun x =>
      (h f.unop.1 j'.unop.2 x).trans
        (congrArg (fun y => m _ y x) f.unop.2) }

lemma germLift_germ {Z : Type*} (m : ∀ U, S.ptOver U p → P.obj (op U) → Z)
    (h) (x : S.ptOver U p) (s) :
    S.germLift P m h (S.germ P x s) = m U x s := rfl

def assocBasis : Sheets.Basis (S.Stalk P) where
  Basic {U} s := ∃ t : P.obj (op U), (fun _ x => S.germ P x t) = s
  res i _ hs := by
    obtain ⟨t,rfl⟩ := hs
    exact ⟨P.map i.op t, funext fun _ => funext fun x => S.germ_map P i x t⟩
  exists_basic a := by
    obtain ⟨U,x,s,e⟩ := S.germ_surj P a
    exact ⟨U,x,_, ⟨s,rfl⟩,e⟩
  local_eq hs ht _ x h := by
    obtain ⟨s,rfl⟩ := hs
    obtain ⟨t,rfl⟩ := ht
    obtain ⟨V,y,i,e,e'⟩ := (S.germ_eq P x s t).mp h
    exact ⟨V,y,i,e,fun q z => (S.germ_eq ..).mpr ⟨V,z,i,rfl,e'⟩⟩

def assocSheets : Sheets (S.Stalk P) := (S.assocBasis P).generate

lemma germ_good (s : P.obj (op U)) :
    (S.assocSheets P).Good (fun _ x => S.germ P x s) :=
  (S.assocBasis P).good ⟨s,rfl⟩

lemma assoc_map {A : S.pt → Type*} {a : Sheets A} {m : ∀ p, S.Stalk P p → A p}
    (h : ∀ U (s : P.obj (op U)), a.Good (fun q x => m q (S.germ P x s))) :
    (S.assocSheets P).Map a m :=
  (S.assocBasis P).map (by rintro U _ ⟨s,rfl⟩; exact h U s)

lemma assoc_map₂ (Q : S.Objᵒᵖ ⥤ Type*) {A : S.pt → Type*} {a : Sheets A}
    {m : ∀ p, S.Stalk P p → S.Stalk Q p → A p}
    (h : ∀ U (s : P.obj (op U)) (t : Q.obj (op U)),
      a.Good (fun q x => m q (S.germ P x s) (S.germ Q x t))) :
    (S.assocSheets P).Map₂ (S.assocSheets Q) a m :=
  (S.assocBasis P).map₂ (S.assocBasis Q)
    (by rintro U _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact h U s t)

/-- Even after inverse image, the sheaf is generated by the sections coming
from charts. It suffices that a putative map is well-defined on stalks and
that it is a sheaf map on these generators: enough extend across every point. -/
lemma pull_assoc_map {R : Site} (f : Geom R S)
    {A : R.pt → Type*} {a : Sheets A} {m : ∀ p, S.Stalk P (f p) → A p}
    (h : ∀ U (s : P.obj (op U)), (f.over U).Map a (fun p x => m p (S.germ P x s))) :
    (f.pullSheets (S.assocSheets P)).Map a m := by
  intro D t ht
  apply a.locality
  intro p x
  obtain ⟨U,y,s,e⟩ := S.germ_surj P (t p x)
  obtain ⟨E,z,i,rfl,u,hu,rfl⟩ := (f.over U).exists_good_over x y
  obtain ⟨E',z',j,rfl,he⟩ :=
    (f.pullSheets (S.assocSheets P)).local_eq (f.pull_good hu (S.germ_good P s)) (ht.res i) z e
  refine ⟨E',z',j ≫ i,R.map_comp ..,((h U s hu).res j).congr fun q z => ?_⟩
  simpa using congrArg (m q) (he q z)

lemma pull_assoc_map₂ (Q : S.Objᵒᵖ ⥤ Type*) {R : Site} (f : Geom R S)
    {A : R.pt → Type*} {a : Sheets A} {m : ∀ p, S.Stalk P (f p) → S.Stalk Q (f p) → A p}
    (h : ∀ U (s : P.obj (op U)) (t : Q.obj (op U)),
      (f.over U).Map a (fun p x => m p (S.germ P x s) (S.germ Q x t))) :
    (f.pullSheets (S.assocSheets P)).Map₂ (f.pullSheets (S.assocSheets Q)) a m := by
  intro D v w hv hw
  apply a.locality
  intro p x
  obtain ⟨U,y,s,t,es,et⟩ := S.germ_surj₂ P Q (v p x) (w p x)
  obtain ⟨E,z,i,rfl,u,hu,rfl⟩ := (f.over U).exists_good_over x y
  obtain ⟨E',z',j,rfl,hs⟩ :=
    (f.pullSheets _).local_eq (f.pull_good hu (S.germ_good P s)) (hv.res i) z es
  obtain ⟨E'',z'',k,rfl,ht⟩ :=
    (f.pullSheets _).local_eq ((f.pull_good hu (S.germ_good Q t)).res j) ((hw.res i).res j) z' et
  refine ⟨E'',z'',k ≫ j ≫ i,by simp,(((h U s t hu).res j).res k).congr fun q z => ?_⟩
  simpa using congrArg₂ (m q) (hs q (R.map k q z)) (ht q z)

def assocSh : Sh S := ⟨_, S.assocSheets P⟩

section

variable (M : S.Objᵒᵖ ⥤ AddCommGrpCat.{v})

def AbStalk (p : S.pt) : Type (max u v) :=
  S.Stalk (M ⋙ forget _) p

def germ₀ (x : S.ptOver U p) : M.obj (op U) → S.AbStalk M p :=
  S.germ (M ⋙ forget _) x

private lemma germ₀_map (i : V ⟶ U) (y : S.ptOver V p) (s : M.obj (op U)) :
    S.germ₀ M y (M.map i.op s) = S.germ₀ M (S.map i p y) s :=
  S.germ_map (M ⋙ forget _) i y s

private lemma germ₀_zero_eq (x : S.ptOver U p) (y : S.ptOver V p) :
    S.germ₀ M x 0 = S.germ₀ M y 0 := by
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← germ₀_map, ← germ₀_map]
  simp

noncomputable instance : Zero (S.AbStalk M p) :=
  ⟨S.germ₀ M (S.inhabited p).choose_spec.some 0⟩

private lemma germ₀_zero (x : S.ptOver U p) : S.germ₀ M x 0 = 0 :=
  S.germ₀_zero_eq M x _

noncomputable instance : Add (S.AbStalk M p) :=
  ⟨S.germLift₂ (M ⋙ forget _) (M ⋙ forget _)
    (fun U x (s t : M.obj (op U)) => S.germ₀ M x (s+t))
    (by
      intro U V i y s t
      rw [← germ₀_map, map_add]
      rfl)⟩

private lemma germ₀_add (x : S.ptOver U p) (s t : M.obj (op U)) :
    S.germ₀ M x (s+t) = S.germ₀ M x s + S.germ₀ M x t := by
  symm
  exact S.germLift₂_germ (M ⋙ forget _) (M ⋙ forget _) _ _ x s t

instance : Neg (S.AbStalk M p) :=
  ⟨S.germLift (M ⋙ forget _)
    (fun U x (s : M.obj (op U)) => S.germ₀ M x (-s))
    (by
      intro U V i y s
      rw [← germ₀_map, map_neg]
      rfl)⟩

private lemma germ₀_neg (x : S.ptOver U p) (s : M.obj (op U)) :
    S.germ₀ M x (-s) = -S.germ₀ M x s := rfl

instance : NSMul (S.AbStalk M p) :=
  ⟨fun n => S.germLift (M ⋙ forget _)
    (fun U x (s : M.obj (op U)) => S.germ₀ M x (n • s))
    (by
      intro U V i y s
      rw [← germ₀_map, map_nsmul]
      rfl)⟩

private lemma germ₀_nsmul (x : S.ptOver U p) (n : ℕ) (s : M.obj (op U)) :
    S.germ₀ M x (n • s) = n • S.germ₀ M x s := rfl

instance : ZSMul (S.AbStalk M p) :=
  ⟨fun n => S.germLift (M ⋙ forget _)
    (fun U x (s : M.obj (op U)) => S.germ₀ M x (n • s))
    (by
      intro U V i y s
      rw [← germ₀_map, map_zsmul]
      rfl)⟩

private lemma germ₀_zsmul (x : S.ptOver U p) (n : ℤ) (s : M.obj (op U)) :
    S.germ₀ M x (n • s) = n • S.germ₀ M x s := rfl

private lemma germ₀_surj₃ (a b c : S.AbStalk M p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s t v : M.obj (op U)),
      S.germ₀ M x s = a ∧ S.germ₀ M x t = b ∧ S.germ₀ M x v = c :=
  S.germ_surj₃ (M ⋙ forget _) (M ⋙ forget _) (M ⋙ forget _) a b c

noncomputable instance : AddCommGroup (S.AbStalk M p) := {
  nsmul_zero a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_nsmul, zero_nsmul, germ₀_zero]
  nsmul_succ n a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_nsmul, succ_nsmul, germ₀_add, germ₀_nsmul]
  zsmul_zero' a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    simp [← germ₀_zsmul, germ₀_zero]
  zsmul_succ' n a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_zsmul, ← germ₀_zsmul, ← germ₀_add, SubNegMonoid.zsmul_succ']
  zsmul_neg' n a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_zsmul, ← germ₀_zsmul, ← germ₀_neg, SubNegMonoid.zsmul_neg']
  , add_assoc a b c := by
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := S.germ₀_surj₃ M a b c
    simp only [← germ₀_add, add_assoc]
  , add_comm a b := by
    obtain ⟨_,_,_,_,_,rfl,rfl,_⟩ := S.germ₀_surj₃ M a b a
    rw [← germ₀_add, ← germ₀_add, add_comm]
  zero_add a := by
    obtain ⟨_,x,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← S.germ₀_zero M x, ← germ₀_add, zero_add]
  , add_zero a := by
    obtain ⟨_,x,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← S.germ₀_zero M x, ← germ₀_add, add_zero]
  neg_add_cancel a := by
    obtain ⟨_,x,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_neg, ← germ₀_add, neg_add_cancel, germ₀_zero] }

noncomputable def abGerm (x : S.ptOver U p) : M.obj (op U) →+ S.AbStalk M p where
  toFun := S.germ₀ M x
  map_zero' := by exact S.germ₀_zero M x
  map_add' := by exact S.germ₀_add M x

theorem abGerm_map (i : V ⟶ U) (y : S.ptOver V p) (s : M.obj (op U)) :
    S.abGerm M y (M.map i.op s) = S.abGerm M (S.map i p y) s :=
  S.germ₀_map M i y s

theorem abGerm_eq (x : S.ptOver U p) (s t : M.obj (op U)) :
    S.abGerm M x s = S.abGerm M x t ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        M.map i.op s = M.map i.op t :=
  S.germ_eq (M ⋙ forget _) x s t

theorem abGerm_surj (a : S.AbStalk M p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : M.obj (op U)), S.abGerm M x s = a :=
  S.germ_surj (M ⋙ forget _) a

noncomputable def assocAb : AbSh S where
  stalk p := AddCommGrpCat.of (S.AbStalk M p)
  sheets := S.assocSheets (M ⋙ forget _)
  additive := by
    constructor
    · intro U
      exact (S.germ_good (M ⋙ forget _) (U := U) (0 : M.obj (op U))).congr
        (fun _ x => S.germ₀_zero M x)
    · refine S.assoc_map₂ (M ⋙ forget _) (M ⋙ forget _)
        (m := fun p (s t : S.AbStalk M p) => s+t) ?_
      intro U s t
      change M.obj (op U) at s t
      exact (S.germ_good (M ⋙ forget _) (U := U) (s+t)).congr
        (fun _ x => S.germ₀_add M x s t)
    · refine S.assoc_map (M ⋙ forget _) (m := fun p (s : S.AbStalk M p) => -s) ?_
      intro U s
      change M.obj (op U) at s
      exact S.germ_good (M ⋙ forget _) (U := U) (-s)

lemma abGerm_good (s : M.obj (op U)) :
    (S.assocAb M).sheets.Good (fun _ x => S.abGerm M x s) :=
  S.germ_good (M ⋙ forget _) s

noncomputable def abGermLift {Z : Type*} [AddCommGroup Z]
    (m : ∀ U, S.ptOver U p → M.obj (op U) →+ Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
      m V y (M.map i.op s) = m U (S.map i p y) s) :
    S.AbStalk M p →+ Z where
  toFun := S.germLift (M ⋙ forget _) (fun U x => (m U x : _ → Z)) h
  map_zero' := by
    obtain ⟨U,x⟩ := S.inhabited p
    rw [← S.germ₀_zero M x.some]
    exact (S.germLift_germ (M ⋙ forget _) _ h x.some (0 : M.obj (op U))).trans (map_zero _)
  map_add' a b := by
    obtain ⟨U,x,s,t,_,rfl,rfl,_⟩ := S.germ₀_surj₃ M a b a
    rw [← germ₀_add]
    simpa only [germ₀, germLift_germ] using map_add (m U x) s t

lemma abGermLift_germ {Z : Type*} [AddCommGroup Z]
    (m : ∀ U, S.ptOver U p → M.obj (op U) →+ Z)
    (h) (x : S.ptOver U p) (s) :
    S.abGermLift M m h (S.abGerm M x s) = m U x s :=
  S.germLift_germ (M ⋙ forget _) _ h x s

end

end OAI.NumberTheory.Transcendence.Site

end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.AssocCx
section

/-!
# Sheaf complexes generated by presheaves

* `S.assocCx P`: Sheafified stalkwise complex.
* `S.cxGerm P x`: germ chain map into a stalk.
* `S.assocUnit P`: presheaf sections to sections.
* `S.liftArrow P f k`: map out over a geometric map f. Its effect on germs is by definition
  evaluation of the corresponding presheaf map.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

universe u

abbrev Cx.atDegree (i : ℤ) : Cx.{u} ⥤ AddCommGrpCat.{u} where
  obj X := X.E i
  map f := AddCommGrpCat.ofHom (f.f i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Defeq the composite with `atDegree`, with better reducibility. -/
abbrev Cx.familyAt {I : Type*} [Category* I] (P : I ⥤ Cx) (i : ℤ) : I ⥤ AddCommGrpCat where
  obj U := (P.obj U).E i
  map f := (P ⋙ Cx.atDegree i).map f
  map_id U := (P ⋙ Cx.atDegree i).map_id U
  map_comp f g := (P ⋙ Cx.atDegree i).map_comp f g

namespace Site

variable (S : Site) (P : S.Objᵒᵖ ⥤ Cx)

abbrev assocTerm (i : ℤ) : AbSh S := S.assocAb (Cx.familyAt P i)

def termGerm {U : S.Obj} {p : S.pt} (i : ℤ) (x : S.ptOver U p) :
    (P.obj (op U)).E i →+ (S.assocTerm P i).stalk p :=
  S.abGerm (Cx.familyAt P i) x

lemma termGerm_map {U V : S.Obj} {p : S.pt} (i : ℤ) (g : V ⟶ U) (y : S.ptOver V p) (s) :
    S.termGerm P i y ((P.map g.op).f i s) = S.termGerm P i (S.map g p y) s :=
  S.abGerm_map (Cx.familyAt P i) g y s

lemma termGerm_surj {p : S.pt} (i) (t : (S.assocTerm P i).stalk p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : (P.obj (op U)).E i), S.termGerm P i x s = t :=
  S.abGerm_surj _ t

def termLift {p : S.pt} (i : ℤ) {Z : Type*} [AddCommGroup Z]
    (m : ∀ U, S.ptOver U p → (P.obj (op U)).E i →+ Z)
    (h : ∀ ⦃U V⦄ (g : V ⟶ U) y s, m V y ((P.map g.op).f i s) = m U (S.map g p y) s) :
    (S.assocTerm P i).stalk p →+ Z :=
  S.abGermLift (Cx.familyAt P i) m h

def termD (p : S.pt) {i j} (h : i+1=j) :
    (S.assocTerm P i).stalk p →+ (S.assocTerm P j).stalk p :=
  S.termLift P i
    (fun U x => (S.termGerm P j x).comp ((P.obj (op U)).d h))
    (by
      intro U V g y s
      dsimp only [AddMonoidHom.comp_apply]
      rw [Cx.Hom.comm, termGerm_map])

lemma termD_germ {p : S.pt} {i j} (h : i+1=j) {U : S.Obj} (x : S.ptOver U p) (s) :
    S.termD P p h (S.termGerm P i x s) =
    S.termGerm P j x ((P.obj (op U)).d h s) := rfl

abbrev assocCxStalk (p : S.pt) : Cx where
  E i := (S.assocTerm P i).stalk p
  d := S.termD P p
  d_d h g t := by
    obtain ⟨U,x,s,rfl⟩ := S.termGerm_surj P _ t
    rw [termD_germ, termD_germ, Cx.d_d, map_zero]

abbrev assocCx : CxSh S where
  stalk := S.assocCxStalk P
  sheets i := (S.assocTerm P i).sheets
  additive i := (S.assocTerm P i).additive
  d_map {i j} h := by
    refine S.assoc_map ((Cx.familyAt P i) ⋙ forget _)
      (a := (S.assocTerm P j).sheets) (m := fun p => S.termD P p h) ?_
    intro U s
    exact S.abGerm_good (Cx.familyAt P j) ((P.obj (op U)).d h s)

variable {U V : S.Obj} {p : S.pt}

def cxGerm (x : S.ptOver U p) :
    (Cx.Hom (P.obj (op U)) ((S.assocCx P).stalk p)) where
  f i := S.termGerm P i x
  comm _ _ := rfl

lemma cxGerm_map (g : V ⟶ U) (y : S.ptOver V p) (i s) :
    (S.cxGerm P y).f i ((P.map g.op).f i s) = (S.cxGerm P (S.map g p y)).f i s :=
  S.termGerm_map P i g y s

lemma cxGerm_surj (i) (t : ((S.assocCx P).stalk p).E i) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : (P.obj (op U)).E i),
      (S.cxGerm P x).f i s = t :=
  S.termGerm_surj P i t

lemma cxGerm_eq (x : S.ptOver U p) (i) (s t : (P.obj (op U)).E i) :
    (S.cxGerm P x).f i s = (S.cxGerm P x).f i t ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (g : V ⟶ U), S.map g p y = x ∧
        (P.map g.op).f i s = (P.map g.op).f i t :=
  S.abGerm_eq (Cx.familyAt P i) x s t

lemma cxGerm_good (i) (s : (P.obj (op U)).E i) :
    ((S.assocCx P).sheets i).Good (fun _ x => (S.cxGerm P x).f i s) :=
  S.abGerm_good (Cx.familyAt P i) s

end Site

namespace CxSh
variable {S : Site} (A : CxSh S)

def toSection {X : Cx} (U : Sh S) (k : ∀ p, U p → (Cx.Hom X (A.stalk p)))
    (h : ∀ i s, U.sheets.Map (A.sheets i) (fun p x => (k p x).f i s)) :
    (Cx.Hom (X) (A.sectionCx U)) where
  f i := {
    toFun := fun s => A.mkSection _ (h i s)
    map_zero' := Sheets.Hom.ext (funext fun p => funext fun x => map_zero ((k p x).f i))
    map_add' := fun _ _ =>
      Sheets.Hom.ext (funext fun p => funext fun x => map_add ((k p x).f i) _ _) }
  comm g s := section_ext fun p x => (k p x).comm g s

lemma eval_toSection {X : Cx} (U : Sh S) (k : ∀ p, U p → (Cx.Hom X (A.stalk p))) (h)
    (p x i s) :
    (A.sectionEval U p x).f i ((A.toSection U k h).f i s) = (k p x).f i s := rfl

end CxSh

namespace Site
variable (S : Site) (P : S.Objᵒᵖ ⥤ Cx)

def assocUnit : Cx.NatX P (S.assocCx P).presheaf where
  app U := (S.assocCx P).toSection (S.yon U.unop) (fun _ x => S.cxGerm P x)
    (fun i s => (S.cxGerm_good P i s).map)
  naturality g := Cx.Hom.ext fun i s =>
    CxSh.section_ext fun _ x => (S.cxGerm_map P g.unop x i s).symm

lemma eval_assocUnit (U : S.Obj) (p x i s) :
    ((S.assocCx P).sectionEval (S.yon U) p x).f i (((S.assocUnit P).app (op U)).f i s) =
      (S.cxGerm P x).f i s := rfl

def germCxLift {p : S.pt} {Z : Cx} (k : ∀ U, S.ptOver U p → (Cx.Hom (P.obj (op U)) Z))
    (h : ∀ ⦃U V⦄ (g : V ⟶ U) y i s,
      (k V y).f i ((P.map g.op).f i s) = (k U (S.map g p y)).f i s) :
    (Cx.Hom ((S.assocCx P).stalk p) (Z)) where
  f i := S.termLift P i (fun U x => (k U x).f i) (fun _ _ g y s => h g y i s)
  comm e t := by
    obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P _ t
    exact (k U x).comm e s

lemma germCxLift_germ {p : S.pt} {Z : Cx} (k : ∀ U, S.ptOver U p → (Cx.Hom (P.obj (op U)) Z))
    (h) {U : S.Obj} (x : S.ptOver U p) (i s) :
    (S.germCxLift P k h).f i ((S.cxGerm P x).f i s) = (k U x).f i s := rfl

end Site

namespace Geom
variable {S : Site} {T : Site} (f : Geom S T)

abbrev overSh (U : T.Obj) : Sh S := ⟨_, f.over U⟩

def overHom {U V : T.Obj} (i : U ⟶ V) : (f.overSh U).Hom (f.overSh V) :=
  ⟨_, f.map i⟩

/-- Pushforward sections over each chart. -/
abbrev pushPre (B : CxSh S) : T.Objᵒᵖ ⥤ Cx where
  obj U := B.sectionCx (f.overSh U.unop)
  map g := B.res (f.overHom g.unop)
  map_id U := Cx.Hom.ext fun i s => CxSh.section_ext fun p x => by
    change (B.sectionEval (f.overSh U.unop) p (T.map (𝟙 _) _ x)).f i s = _
    rw [T.map_id]
    rfl
  map_comp {U _ _} g h := Cx.Hom.ext fun i s => CxSh.section_ext fun p x => by
    change (B.sectionEval (f.overSh U.unop) p (T.map (h.unop ≫ g.unop) _ x)).f i s = _
    rw [T.map_comp]
    rfl

lemma eval_pushPre_map (B : CxSh S) {U V : T.Obj} (g : V ⟶ U) (p x i s) :
    (B.sectionEval (f.overSh V) p x).f i (((f.pushPre B).map g.op).f i s) =
    (B.sectionEval (f.overSh U) p (T.map g (f p) x)).f i s := rfl

lemma id_pushPre (B : CxSh S) : (id S).pushPre B = B.presheaf := rfl

end Geom

namespace Site
variable (S : Site) (P : S.Objᵒᵖ ⥤ Cx)
variable {R : Site} (f : Geom R S)

lemma pull_assocCx_map {Z : R.pt → Type*} {z : Sheets Z} (i : ℤ)
    {m : ∀ p, ((S.assocCx P).stalk (f p)).E i → Z p}
    (h : ∀ U (s : (P.obj (op U)).E i), (f.over U).Map z
      (fun p x => m p ((S.cxGerm P x).f i s))) :
    (f.pullSheets ((S.assocCx P).sheets i)).Map z m :=
  S.pull_assoc_map ((Cx.familyAt P i) ⋙ forget _) f h

/-- A presheaf map over charts induces an arrow from the associated sheaf. -/
abbrev liftArrow {B : CxSh R} (k : Cx.NatX P (f.pushPre B)) : (S.assocCx P).Arrow B where
  base := f
  app p := S.germCxLift P
    (fun U x => (B.sectionEval (f.overSh U) p x).comp (k.app (op U)))
    (by
      intro U V g y i s
      change (B.sectionEval (f.overSh V) p y).f i ((k.app _).f i ((P.map g.op).f i s)) = _
      rw [← k.naturality_apply]
      rfl)
  map i := by
    apply S.pull_assocCx_map P f i
    exact fun U s => B.map_sectionEval ((k.app (op U)).f i s)

lemma liftArrow_germ {B : CxSh R} (k : Cx.NatX P (f.pushPre B)) (p : R.pt)
    {U : S.Obj} (x : S.ptOver U (f p)) (i s) :
    ((S.liftArrow P f k).app p).f i ((S.cxGerm P x).f i s) =
      (B.sectionEval (f.overSh U) p x).f i ((k.app (op U)).f i s) := rfl

def liftHom {B : CxSh S} (k : Cx.NatX P B.presheaf) : (S.assocCx P).Hom B where
  app := (S.liftArrow P (.id S) (B := B) k).app
  map i := by
    have h := (S.liftArrow P (.id S) (B := B) k).map i
    exact fun _ _ hs => h (by change ((Geom.id S).pullSheets _).Good _; rw [Geom.pull_id]; exact hs)

lemma liftHom_germ {B : CxSh S} (k : Cx.NatX P B.presheaf) (p : S.pt)
    {U : S.Obj} (x : S.ptOver U p) (i s) :
    ((S.liftHom P k).app p).f i ((S.cxGerm P x).f i s) =
      (B.sectionEval (S.yon U) p x).f i ((k.app (op U)).f i s) := rfl

def assocMap {Q : S.Objᵒᵖ ⥤ Cx} (k : Cx.NatX P Q) :
    (S.assocCx P).Hom (S.assocCx Q) :=
  S.liftHom P ((S.assocUnit Q).comp k)

lemma assocMap_germ {Q : S.Objᵒᵖ ⥤ Cx} (k : Cx.NatX P Q) (p : S.pt)
    {U : S.Obj} (x : S.ptOver U p) (i s) :
    ((S.assocMap P k).app p).f i ((S.cxGerm P x).f i s) =
      (S.cxGerm Q x).f i ((k.app (op U)).f i s) := rfl

lemma from_assocCx_ext {B : CxSh S} {g h : (S.assocCx P).Hom B}
    (e : ∀ p U (x : S.ptOver U p) i s,
      (g.app p).f i ((S.cxGerm P x).f i s) = (h.app p).f i ((S.cxGerm P x).f i s)) : g = h :=
  CxSh.Hom.ext fun p => Cx.Hom.ext fun i t => by
    obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P i t
    exact e p U x i s

lemma assocMap_id :
    S.assocMap P (.id P) = .id _ :=
  S.from_assocCx_ext P (fun _ _ _ _ _ => rfl)

lemma assocMap_comp {Q : S.Objᵒᵖ ⥤ Cx} {Q' : S.Objᵒᵖ ⥤ Cx}
    (l : Cx.NatX Q Q') (k : Cx.NatX P Q) :
    S.assocMap P (l.comp k) = (S.assocMap Q l).comp (S.assocMap P k) :=
  S.from_assocCx_ext P (fun _ _ _ _ _ => rfl)

end Site

namespace CxSh

variable {S : Site} {T : Site}

/-- Applying sections over charts to a morphism. -/
def Hom.presheaf {A : CxSh S} {B : CxSh S} (u : A.Hom B) :
    Cx.NatX A.presheaf B.presheaf where
  app _ := u.onSection _
  naturality _ := rfl

def Arrow.presheaf {A : CxSh T} {B : CxSh S} (u : A.Arrow B) :
    Cx.NatX A.presheaf (u.base.pushPre B) where
  app U := u.onSection (Sh.Piece.chart (u.base.over U.unop).id)
  naturality _ := rfl

end CxSh

namespace Site

variable (S : Site) (P : S.Objᵒᵖ ⥤ Cx)

lemma liftHom_unit {B : CxSh S} (k : Cx.NatX P B.presheaf) :
    (S.liftHom P k).presheaf.comp (S.assocUnit P) = k := by
  apply Cx.NatX.app_injective
  exact funext fun _ => Cx.Hom.ext fun _ _ => CxSh.section_ext fun _ _ => rfl

lemma liftArrow_unit {R : Site} (f : Geom R S) {B : CxSh R} (k : Cx.NatX P (f.pushPre B)) :
    (S.liftArrow P f k).presheaf.comp (S.assocUnit P) = k := by
  apply Cx.NatX.app_injective
  exact funext fun _ => Cx.Hom.ext fun _ _ => CxSh.section_ext fun _ _ => rfl

lemma liftHom_ofHom {B : CxSh S} (u : (S.assocCx P).Hom B) :
    S.liftHom P (u.presheaf.comp (S.assocUnit P)) = u :=
  S.from_assocCx_ext P (fun _ _ _ _ _ => rfl)

lemma liftArrow_ofArrow {R : Site} {B : CxSh R} (u : (S.assocCx P).Arrow B) :
    S.liftArrow P u.base (u.presheaf.comp (S.assocUnit P)) = u :=
  CxSh.Arrow.ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i t => by
    obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P i t
    rfl)

end Site
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.TopSite.Diagram
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-- The site of opens as a diagram indexed by spaces. -/
abbrev topSites : Sites TopCat.{0} where
  obj X := TopSite X
  map f := TopSite.map f.hom
  map_id _ := TopSite.map_id
  map_comp _ _ := TopSite.map_comp _ _

end OAI.NumberTheory.Transcendence

end
end
end
