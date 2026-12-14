import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part015PrelogSh
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part101Chart

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
section

/-!
# Diagram coefficients in pre-log rings

`PLRingCoeffs`: a sheaf of pre-log rings over each component of the sites
diagram, contravariant. `Map` over a fixed geometric base (same index diagram).
`Hom` for identity base. Composition laws phrased via `Arrow` (total arrows).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace PLRingSh

variable {S : Site} {T : Site} {U : Site} {V : Site}

/-- Vertical map. -/
abbrev Hom (A : PLRingSh S) (B : PLRingSh S) := Map A B (.id S)

/-- Arrow (geometric base bundled). -/
structure Arrow (A : PLRingSh S) (B : PLRingSh T) where
  base : Geom T S
  toMap : Map A B base

variable {f f' : Geom T S} {g : Geom U T}
variable {A : PLRingSh S} {B : PLRingSh T} {C : PLRingSh U} {D : PLRingSh V}
variable {A' : PLRingSh S} {B' : PLRingSh T}

abbrev Arrow.stalk (u : A.Arrow B) := u.toMap.stalk

namespace Map

lemma ext_stalk {u v : Map A B f} (h : ∀ p, u.stalk p = v.stalk p) : u = v := by
  apply ext
  apply PLRing.Hom.ext
  · refine RingHom.ext fun x => funext fun p => ?_
    exact congrArg (fun φ => φ.ring (x (f p))) (h p)
  · refine MonoidHom.ext fun x => funext fun p => ?_
    exact congrArg (fun φ => φ.map (x (f p))) (h p)

def ofStalk (u : ∀ p, (A.stalk (f p)).Hom (B.stalk p))
    (h : (f.pullSheets A.A.sheets).Map B.A.sheets (fun p => (u p).ring))
    (k : (f.pullSheets A.log.sheets).Map B.log.sheets (fun p => (u p).map)) :
    Map A B f :=
  ⟨⟨fun p => (u p).ring, h⟩, ⟨fun p => (u p).log, k⟩⟩

lemma ofStalk_stalk (u : ∀ p, (A.stalk (f p)).Hom (B.stalk p)) (h k) :
    (ofStalk u h k).stalk = u := rfl

lemma congr_stalk {u v : Map A B f} (h : u = v) (p) : u.stalk p = v.stalk p :=
  h ▸ rfl

def arrow (u : Map A B f) : A.Arrow B := ⟨_, u⟩

lemma arrow_base (u : Map A B f) : u.arrow.base = f := rfl

lemma arrow_stalk (u : Map A B f) (p) : u.arrow.stalk p = u.stalk p := rfl

lemma arrow_injective : Function.Injective (arrow : Map A B f → _) := by
  intro u v h; cases h; rfl

@[simp] lemma arrow_inj {u v : Map A B f} : u.arrow = v.arrow ↔ u = v :=
  arrow_injective.eq_iff

@[simp] lemma castBase_arrow (u : Map A B f) (e : f = f') :
    (u.castBase e).arrow = u.arrow := by cases e; rfl

lemma vertical_ring (u : A.Hom A') :
    A.A.sheets.Map A'.A.sheets (fun p => (u.stalk p).ring) := by
  have h := u.ring.good
  rw [Geom.pull_id] at h
  exact h

lemma vertical_log (u : A.Hom A') :
    A.log.sheets.Map A'.log.sheets (fun p => (u.stalk p).map) := by
  have h := u.log.good
  rw [Geom.pull_id] at h
  exact h

/-- Precomposition by a vertical map. -/
def pre (u : Map A B f) (v : A'.Hom A) : Map A' B f :=
  ofStalk (fun p => (u.stalk p).comp (v.stalk (f p)))
    (u.ring.good.comp (f.pull_map v.vertical_ring))
    (u.log.good.comp (f.pull_map v.vertical_log))

/-- Postcomposition by a vertical map. -/
def post (u : Map A B f) (v : B.Hom B') : Map A B' f :=
  ofStalk (fun p => (v.stalk p).comp (u.stalk p))
    (v.vertical_ring.comp u.ring.good)
    (v.vertical_log.comp u.log.good)

lemma id_stalk (A : PLRingSh S) (p) :
    (id A).stalk p = .id (A.stalk p) := rfl

lemma comp_stalk (v : Map B C g) (u : Map A B f) (p) :
    (v.comp u).stalk p = (v.stalk p).comp (u.stalk (g p)) := rfl

lemma pre_stalk (u : Map A B f) (v : A'.Hom A) (p) :
    (u.pre v).stalk p = (u.stalk p).comp (v.stalk (f p)) := rfl

lemma post_stalk (u : Map A B f) (v : B.Hom B') (p) :
    (u.post v).stalk p = (v.stalk p).comp (u.stalk p) := rfl

/-- Point map with prescribed first point. -/
def stalk' (u : Map A B f) (p) (q) (e : f p = q) : (A.stalk q).Hom (B.stalk p) :=
  e ▸ u.stalk p

@[simp] lemma stalk'_rfl (u : Map A B f) (p) : u.stalk' p _ rfl = u.stalk p := rfl

lemma congr_stalk' {u : Map A B f} {v : Map A B f'} (h : u.arrow = v.arrow)
    (p q) (e : f p = q) (e' : f' p = q) : u.stalk' p q e = v.stalk' p q e' := by
  cases h; rfl

lemma comp_stalk' (v : Map B C g) (u : Map A B f)
    (p q r) (e : g p = q) (e' : f q = r) :
    (v.comp u).stalk' p r ((congrArg f e).trans e') =
      (v.stalk' p q e).comp (u.stalk' q r e') := by
  subst q r; rfl

end Map

namespace Arrow

lemma toMap_arrow (u : A.Arrow B) : u.toMap.arrow = u := rfl

lemma ext {u v : A.Arrow B} (e : u.base = v.base)
    (h : ∀ p, u.stalk p ≍ v.stalk p) : u = v := by
  cases u; cases v; cases e
  cases Map.ext_stalk (fun p => eq_of_heq (h p))
  rfl

lemma congr_stalk {u v : A.Arrow B} (h : u = v) (p) :
    u.stalk p ≍ v.stalk p := h ▸ .rfl

def id (A : PLRingSh S) : A.Arrow A := (Map.id A).arrow

def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C :=
  (v.toMap.comp u.toMap).arrow

lemma id_base : (id A).base = .id _ := rfl

lemma id_stalk (p) : (id A).stalk p = .id (A.stalk p) := rfl

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

lemma comp_stalk (v : B.Arrow C) (u : A.Arrow B) (p) :
    (v.comp u).stalk p = (v.stalk p).comp (u.stalk (v.base p)) := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (u.base.comp_id) fun _ => .rfl

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (u.base.id_comp) fun _ => .rfl

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (u.base.comp_assoc v.base w.base).symm fun _ => .rfl

end Arrow

namespace Map

lemma arrow_ext {u : Map A B f} {v : Map A B f'} (e : f = f')
    (h : ∀ p, u.stalk p ≍ v.stalk p) : u.arrow = v.arrow :=
  Arrow.ext e h

lemma arrow_ext' {u : Map A B f} {v : Map A B f'} (e : f = f')
    (h : ∀ p q h h', u.stalk' p q h = v.stalk' p q h') : u.arrow = v.arrow := by
  subst f'
  exact congrArg arrow (ext_stalk (fun p => h p _ rfl rfl))

@[simp] lemma id_arrow (A : PLRingSh S) : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map B C g) (u : Map A B f) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

@[simp] lemma pre_arrow (u : Map A B f) (v : A'.Hom A) :
    (u.pre v).arrow = u.arrow.comp v.arrow :=
  Arrow.ext f.id_comp.symm fun _ => .rfl

@[simp] lemma post_arrow (u : Map A B f) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext f.comp_id.symm fun _ => .rfl

end Map

abbrev Arrow.raw (u : A.Arrow B) := u.toMap.raw

lemma Arrow.raw_ext {u v : A.Arrow B} (e : u.base = v.base) (h : u.raw = v.raw) : u = v := by
  cases u; cases v; cases e; cases Map.ext h; rfl

lemma Map.const_stalk {X : PLRing} {Y : PLRing} (f : Geom T S) (u : X.Hom Y) (p) :
    (const f u).stalk p = u := rfl

end PLRingSh

universe u v w
variable {J : Type*} [Category* J] {I : Type*} [Category* I]

structure PLRingCoeffs (S : Sites.{u} J) where
  obj (i : J) : PLRingSh.{u, v, w} (S.obj i)
  move {i j : J} (f : i ⟶ j) : PLRingSh.Map (obj j) (obj i) (S.map f)
  move_id (i : J) : (move (𝟙 i)).arrow = .id _
  move_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    (move (f ≫ g)).arrow = (move f).arrow.comp (move g).arrow

namespace PLRingCoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}

/-- Map over a fixed geometric base. -/
structure Map (f : T.Map S) (A : PLRingCoeffs S) (B : PLRingCoeffs T) where
  app (i : J) : PLRingSh.Map (A.obj i) (B.obj i) (f.app i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j).arrow = (app i).arrow.comp (A.move g).arrow

abbrev Hom (A : PLRingCoeffs S) (B : PLRingCoeffs S) := Map (.id S) A B

/-- Total arrow. -/
structure Arrow (A : PLRingCoeffs S) (B : PLRingCoeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j) = (app i).comp (A.move g).arrow

variable {A : PLRingCoeffs S} {A' : PLRingCoeffs S}
  {B : PLRingCoeffs T} {B' : PLRingCoeffs T}
  {C : PLRingCoeffs U} {D : PLRingCoeffs V}
variable {f : T.Map S} {g : U.Map T}
lemma Arrow.ext {u v : A.Arrow B} (h : u.app = v.app) : u = v := by
  cases u; cases v; congr
lemma Map.ext {u v : Map f A B} (h : u.app = v.app) : u = v := by
  cases u; cases v; congr

namespace Arrow

def base (u : A.Arrow B) : T.Map S where
  app i := (u.app i).base
  naturality g := congrArg PLRingSh.Arrow.base (u.naturality g).symm

def toMap (u : A.Arrow B) : Map u.base A B where
  app i := (u.app i).toMap
  naturality g := u.naturality g

def id (A : PLRingCoeffs S) : A.Arrow A where
  app _ := .id _
  naturality _ := by simp

def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  app i := (v.app i).comp (u.app i)
  naturality g := by
    rw [← PLRingSh.Arrow.comp_assoc, v.naturality, PLRingSh.Arrow.comp_assoc, u.naturality,
      ← PLRingSh.Arrow.comp_assoc]

lemma base_app (u : A.Arrow B) (i) : u.base.app i = (u.app i).base := rfl

lemma toMap_app (u : A.Arrow B) (i) : u.toMap.app i = (u.app i).toMap := rfl

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (i) :
    (v.comp u).app i = (v.app i).comp (u.app i) := rfl

lemma id_base : (id A).base = .id _ := rfl

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  Arrow.ext (funext fun _ => PLRingSh.Arrow.id_comp _)

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  Arrow.ext (funext fun _ => PLRingSh.Arrow.comp_id _)

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  Arrow.ext (funext fun _ => PLRingSh.Arrow.comp_assoc ..)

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
  exact Map.ext (funext fun i => PLRingSh.Map.arrow_injective
    (congrFun (congrArg Arrow.app e) i))

@[simp] lemma arrow_inj {u v : Map f A B} : u.arrow = v.arrow ↔ u = v :=
  arrow_injective.eq_iff

@[simp] lemma toMap_arrow (u : A.Arrow B) : u.toMap.arrow = u := rfl

def id (A : PLRingCoeffs S) : A.Hom A := (Arrow.id A).toMap

def comp (v : Map g B C) (u : Map f A B) : Map (f.comp g) A C :=
  (v.arrow.comp u.arrow).toMap

def pre (u : Map f A B) (v : A'.Hom A) : Map f A' B where
  app i := (u.app i).pre (v.app i)
  naturality g := by
    erw [PLRingSh.Map.pre_arrow, PLRingSh.Map.pre_arrow]
    exact (u.arrow.comp v.arrow).naturality g

def post (u : Map f A B) (v : B.Hom B') : Map f A B' where
  app i := (u.app i).post (v.app i)
  naturality g := by
    erw [PLRingSh.Map.post_arrow, PLRingSh.Map.post_arrow]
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
  Arrow.ext (funext fun _ => PLRingSh.Map.pre_arrow ..)

@[simp] lemma post_arrow (u : Map f A B) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext (funext fun _ => PLRingSh.Map.post_arrow ..)

end Map

/-! ## Reindexing -/

def reindex (A : PLRingCoeffs S) (F : I ⥤ J) : PLRingCoeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move g := A.move (F.map g)
  move_id i := by
    change (A.move (F.map (𝟙 i))).arrow = .id _
    rw [F.map_id, A.move_id]
  move_comp f g := by
    change (A.move (F.map (f ≫ g))).arrow = _
    rw [F.map_comp, A.move_comp]

lemma reindex_obj (A : PLRingCoeffs S) (F : I ⥤ J) (i) :
    (A.reindex F).obj i = A.obj (F.obj i) := rfl

lemma reindex_move (A : PLRingCoeffs S) (F : I ⥤ J) {i j} (g : i ⟶ j) :
    (A.reindex F).move g = A.move (F.map g) := rfl

def preMap (A : PLRingCoeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    Map (S.preMap η) (A.reindex G) (A.reindex F) where
  app i := A.move (η.app i)
  naturality {i j} g := by
    change (A.move (F.map g)).arrow.comp (A.move (η.app j)).arrow =
      (A.move (η.app i)).arrow.comp (A.move (G.map g)).arrow
    rw [← A.move_comp, η.naturality, A.move_comp]

lemma preMap_app (A : PLRingCoeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.move (η.app i) := rfl

@[simp] lemma preMap_id (A : PLRingCoeffs S) (F : I ⥤ J) :
    (A.preMap (𝟙 F)).arrow = .id _ :=
  Arrow.ext (funext fun _ => A.move_id _)

lemma preMap_comp (A : PLRingCoeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (ε : G ⟶ H) :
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
      ((A'.move g).stalk p).comp ((u j).stalk (S.map g p)) =
      ((u i).stalk p).comp ((A.move g).stalk p)) : A.Hom A' where
  app := u
  naturality g := PLRingSh.Arrow.ext ((Sites.Map.id S).naturality g).symm fun p =>
    heq_of_eq (h g p)

lemma Map.comm (u : A.Hom A') {i j} (g : i ⟶ j) (p) :
    ((A'.move g).stalk p).comp ((u.app j).stalk (S.map g p)) =
    ((u.app i).stalk p).comp ((A.move g).stalk p) :=
  eq_of_heq (PLRingSh.Arrow.congr_stalk (u.naturality g) p)

/-- If paths differ only by pre- and post-composition by vertical arrows,
check equality on stalks without transporting. -/
lemma Map.vertical_square (u : A.Hom A') (v : B.Hom B') (i : Map f A B)
    (j : Map f A' B')
    (h : ∀ k p,
      ((v.app k).stalk p).comp ((i.app k).stalk p) =
      ((j.app k).stalk p).comp ((u.app k).stalk (f.app k p))) :
    v.arrow.comp i.arrow = j.arrow.comp u.arrow := by
  rw [← Map.post_arrow, ← Map.pre_arrow, Map.arrow_inj]
  exact Map.ext (funext fun k => PLRingSh.Map.ext_stalk (h k))

/-! ## Constant coefficients -/

def const (S : Sites J) (X : PLRing) : PLRingCoeffs S where
  obj _ := .const _ X
  move _ := PLRingSh.Map.const _ (.id X)
  move_id i := PLRingSh.Arrow.ext (S.map_id i) fun _ => .rfl
  move_comp f g := PLRingSh.Arrow.ext (S.map_comp f g) fun _ => .rfl

lemma const_obj (S : Sites J) (X : PLRing) (i) : (const S X).obj i = .const _ X := rfl

lemma const_move (S : Sites J) (X : PLRing) {i j} (f : i ⟶ j) :
    (const S X).move f = PLRingSh.Map.const _ (.id X) := rfl

variable {X : PLRing} {Y : PLRing} {Z : PLRing}

def constMap (f : T.Map S) (u : X.Hom Y) : Map f (const S X) (const T Y) where
  app _ := PLRingSh.Map.const _ u
  naturality g := PLRingSh.Arrow.ext (f.naturality g).symm fun _ => .rfl

lemma constMap_app (f : T.Map S) (u : X.Hom Y) (i) :
    (constMap f u).app i = PLRingSh.Map.const _ u := rfl

@[simp] lemma constMap_id : constMap (.id S) (.id X) = .id _ := rfl

lemma constMap_comp (f : T.Map S) (g : U.Map T) (v : Y.Hom Z) (u : X.Hom Y) :
    constMap (f.comp g) (v.comp u) = (constMap g v).comp (constMap f u) := rfl

end PLRingCoeffs

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagramGeom
section

/-!
# Prelog coefficients from diagrams

`LogSch.pls` and `LogFam.pls`: diagrams of PLRing sheaves.
Compatible charts. A diagram of families over a charted base
is itself compatibly charted.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

variable {J : Type*} [Category* J]
variable {I : Type*} [Category* I]

namespace LogSch

lemma id_pl (S : LogSch) :
    (𝟙 S : S ⟶ S).pl.arrow = .id _ := by
  refine PLRingSh.Arrow.raw_ext id_geom (PLRing.Hom.ext ?_ rfl)
  change (𝟙 S.X : S.X ⟶ S.X).rawMap = RingHom.id _
  simp

lemma comp_pl {S T U : LogSch} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).pl.arrow = f.pl.arrow.comp g.pl.arrow := by
  refine PLRingSh.Arrow.raw_ext (comp_geom f g) (PLRing.Hom.ext ?_ rfl)
  change (f.hom ≫ g.hom).rawMap = f.hom.rawMap.comp g.hom.rawMap
  ext1
  simp

def sites (X : J ⥤ LogSch) : Sites J where
  obj i := (X.obj i).site
  map f := (X.map f).geom
  map_id _ := by rw [X.map_id, id_geom]
  map_comp _ _ := by rw [X.map_comp, comp_geom]

variable {X Y Z : J ⥤ LogSch}

def sitesMap (η : X ⟶ Y) : (sites X).Map (sites Y) where
  app i := (η.app i).geom
  naturality {i j} f := by
    change (Y.map f).geom.comp (η.app i).geom =
      (η.app j).geom.comp (X.map f).geom
    rw [← comp_geom, ← η.naturality, comp_geom]

lemma sitesMap_app (η : X ⟶ Y) (i) :
    (sitesMap η).app i = (η.app i).geom := rfl

@[simp] lemma sitesMap_id : sitesMap (𝟙 X) = .id _ :=
  Sites.Map.ext (funext fun _ => id_geom)

lemma sitesMap_comp (η : X ⟶ Y) (ε : Y ⟶ Z) :
    sitesMap (η ≫ ε) = (sitesMap ε).comp (sitesMap η) :=
  Sites.Map.ext (funext fun _ => comp_geom ..)

def pls (X : J ⥤ LogSch) : PLRingCoeffs (sites X) where
  obj i := (X.obj i).PL
  move f := (X.map f).pl
  move_id i := by
    change (X.map (𝟙 i)).pl.arrow = .id _
    rw [X.map_id, id_pl]
  move_comp f g := by
    change (X.map (f ≫ g)).pl.arrow = _
    rw [X.map_comp, comp_pl]
    rfl
lemma pls_obj (i) : (pls X).obj i = (X.obj i).PL := rfl

lemma pls_move {i j} (f : i ⟶ j) : (pls X).move f = (X.map f).pl := rfl

def plsMap (η : X ⟶ Y) : PLRingCoeffs.Map (sitesMap η) (pls Y) (pls X) where
  app i := (η.app i).pl
  naturality {i j} f := by
    change (X.map f).pl.arrow.comp (η.app j).pl.arrow =
      (η.app i).pl.arrow.comp (Y.map f).pl.arrow
    rw [← comp_pl, η.naturality, comp_pl]

lemma plsMap_app (η : X ⟶ Y) (i) : (plsMap η).app i = (η.app i).pl := rfl

@[simp] lemma plsMap_id : (plsMap (𝟙 X)).arrow = .id _ :=
  PLRingCoeffs.Arrow.ext (funext fun _ => id_pl _)

lemma plsMap_comp (η : X ⟶ Y) (ε : Y ⟶ Z) :
    (plsMap (η ≫ ε)).arrow = (plsMap η).arrow.comp (plsMap ε).arrow :=
  PLRingCoeffs.Arrow.ext (funext fun _ => comp_pl ..)

lemma pls_reindex (F : I ⥤ J) :
    pls (F ⋙ X) = (pls X).reindex F := rfl

lemma sites_reindex (F : I ⥤ J) :
    sites (F ⋙ X) = (sites X).pre F := rfl

open Functor

lemma sitesMap_whiskerLeft (F : I ⥤ J) (η : X ⟶ Y) :
    sitesMap (whiskerLeft F η) = (sitesMap η).pre F := rfl

lemma plsMap_whiskerLeft (F : I ⥤ J) (η : X ⟶ Y) :
    plsMap (whiskerLeft F η) = (plsMap η).reindex F := rfl

lemma sitesMap_whiskerRight {F G : I ⥤ J} (η : F ⟶ G) :
    sitesMap (whiskerRight η X) = (sites X).preMap η := rfl

lemma plsMap_whiskerRight {F G : I ⥤ J} (η : F ⟶ G) :
    plsMap (whiskerRight η X) = (pls X).preMap η := rfl
end LogSch

namespace LogFam

variable {S T U : LogSch} {u : S ⟶ T} {v : T ⟶ U}
variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {Z : J ⥤ LogFam U}

def sites (X : J ⥤ LogFam S) := LogSch.sites (X ⋙ forget S)
def pls (X : J ⥤ LogFam S) := LogSch.pls (X ⋙ forget S)

namespace DMap

def sitesMap (η : DMap X Y u) : (sites X).Map (sites Y) := LogSch.sitesMap η.total

def plsMap (η : DMap X Y u) : PLRingCoeffs.Map η.sitesMap (pls Y) (pls X) :=
  LogSch.plsMap η.total

lemma sitesMap_app (η : DMap X Y u) (i) :
    η.sitesMap.app i = (η.app i).hom.geom := rfl

lemma plsMap_app (η : DMap X Y u) (i) :
    η.plsMap.app i = (η.app i).hom.pl := rfl

@[simp] lemma sitesMap_id : (ofHom (𝟙 X)).sitesMap = .id _ := LogSch.sitesMap_id

lemma sitesMap_comp (η : DMap X Y u) (ε : DMap Y Z v) :
    (ε.comp η).sitesMap = ε.sitesMap.comp η.sitesMap :=
  LogSch.sitesMap_comp η.total ε.total

@[simp] lemma plsMap_id : (ofHom (𝟙 X)).plsMap.arrow = .id _ := LogSch.plsMap_id

lemma plsMap_comp (η : DMap X Y u) (ε : DMap Y Z v) :
    (ε.comp η).plsMap.arrow = η.plsMap.arrow.comp ε.plsMap.arrow :=
  LogSch.plsMap_comp η.total ε.total

@[simp] lemma sitesMap_castBase (η : DMap X Y u) {u' : S ⟶ T} (e : u = u') :
    (η.castBase e).sitesMap = η.sitesMap := rfl

@[simp] lemma plsMap_castBase (η : DMap X Y u) {u' : S ⟶ T} (e : u = u') :
    (η.castBase e).plsMap.arrow = η.plsMap.arrow := rfl

lemma sitesMap_whisker (η : DMap X Y u) (F : I ⥤ J) :
    (η.whisker F).sitesMap = η.sitesMap.pre F := rfl

lemma plsMap_whisker (η : DMap X Y u) (F : I ⥤ J) :
    (η.whisker F).plsMap = η.plsMap.reindex F := rfl

lemma sitesMap_whiskerRight {F G : I ⥤ J} (η : F ⟶ G) :
    (ofHom (Functor.whiskerRight η X)).sitesMap = (sites X).preMap η := rfl

lemma plsMap_whiskerRight {F G : I ⥤ J} (η : F ⟶ G) :
    (ofHom (Functor.whiskerRight η X)).plsMap = (pls X).preMap η := rfl
end DMap
end LogFam

/-! ## Compatible charts -/

variable {B : PLRing} {A : PLRing} {C : PLRing}

lemma PLRingSh.Chart.post_congr
    {X : Site} {Y : Site} {f g : Geom Y X}
    {P : PLRingSh X} {Q : PLRingSh Y} (c : PLRingSh.Chart B P)
    {u : P.Map Q f} {v : P.Map Q g} (e : u.arrow = v.arrow) :
    c.post u = c.post v := by
  cases e; rfl

namespace PLRingCoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J}

structure Chart (B : PLRing) (P : PLRingCoeffs S) where
  app (i : J) : PLRingSh.Chart B (P.obj i)
  naturality {i j} (g : i ⟶ j) : (app j).post (P.move g) = app i

namespace Chart

@[local simp] alias projbpi185p0 := naturality

variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T} {R : PLRingCoeffs U}
variable {f : T.Map S} {g : U.Map T}
variable (c : Chart B P)
lemma ext {a b : Chart B P} (h : a.app = b.app) : a = b := by
  cases a; cases b; congr

lemma comm {i j} (g : i ⟶ j) (p) :
    ((P.move g).stalk p).comp ((c.app j).stalk (S.map g p)) = (c.app i).stalk p :=
  congrFun (congrArg PLRingSh.Chart.stalk (c.naturality g)) p

def pre (φ : A.Hom B) : Chart A P where
  app i := (c.app i).pre φ
  naturality _ := by rw [← PLRingSh.Chart.post_pre, naturality]

def post (u : Map f P Q) : Chart B Q where
  app i := (c.app i).post (u.app i)
  naturality {i j} g := by
    rw [← c.naturality g, PLRingSh.Chart.post_post, PLRingSh.Chart.post_post]
    exact (c.app j).post_congr (u.naturality g)

def reindex (F : I ⥤ J) : Chart B (P.reindex F) where
  app i := c.app (F.obj i)
  naturality g := c.naturality (F.map g)

@[simp] lemma pre_app (φ : A.Hom B) (i) : (c.pre φ).app i = (c.app i).pre φ := rfl

@[simp] lemma post_app (u : Map f P Q) (i) :
    (c.post u).app i = (c.app i).post (u.app i) := rfl

lemma reindex_app (F : I ⥤ J) (i) : (c.reindex F).app i = c.app (F.obj i) := rfl

@[simp] lemma pre_id : c.pre (.id B) = c := rfl
@[simp] lemma post_id : c.post (.id P) = c := rfl

lemma pre_pre (φ : A.Hom B) (ψ : C.Hom A) :
    (c.pre φ).pre ψ = c.pre (φ.comp ψ) := rfl

lemma post_post (u : Map f P Q) (v : Map g Q R) :
    (c.post u).post v = c.post (v.comp u) := rfl

lemma post_pre (u : Map f P Q) (φ : A.Hom B) :
    (c.post u).pre φ = (c.pre φ).post u := rfl

lemma post_congr {f' : T.Map S} {u : Map f P Q} {v : Map f' P Q}
    (h : u.arrow = v.arrow) : c.post u = c.post v :=
  Chart.ext (funext fun i => (c.app i).post_congr (congrFun (congrArg Arrow.app h) i))

lemma reindex_preMap {F G : I ⥤ J} (η : F ⟶ G) :
    (c.reindex G).post (P.preMap η) = c.reindex F :=
  Chart.ext (funext fun i => c.naturality (η.app i))

def toMapOver (g : S.Map T) : Map g (const T B) P where
  app i := (c.app i).toMapOver _
  naturality f := PLRingSh.Arrow.ext (g.naturality f).symm fun p =>
    heq_of_eq (c.comm f p)

abbrev toMap := c.toMapOver (.id S)

lemma toMapOver_app (g : S.Map T) (i) :
    (c.toMapOver g).app i = (c.app i).toMapOver (g.app i) := rfl

def const (S : Sites J) (B : PLRing) : Chart B (PLRingCoeffs.const S B) where
  app _ := .const _ B
  naturality _ := rfl

def mapEquiv (g : S.Map T) : Chart B P ≃ Map g (PLRingCoeffs.const T B) P where
  toFun c := c.toMapOver g
  invFun u := (const T B).post u
  left_inv _ := rfl
  right_inv _ := rfl

lemma square {d : Chart C Q} {u : Map f P Q} {φ : B.Hom C}
    (h : c.post u = d.pre φ) :
    u.arrow.comp c.toMap.arrow = d.toMap.arrow.comp (constMap f φ).arrow :=
  (Map.vertical_square c.toMap d.toMap (constMap f φ) u
    (fun i p => congrFun (congrArg PLRingSh.Chart.stalk
      (congrFun (congrArg Chart.app h.symm) i)) p)).symm

end Chart
end PLRingCoeffs

abbrev LogSch.DChart (B : PLRing) (X : J ⥤ LogSch) :=
  PLRingCoeffs.Chart B (pls X)

namespace PLRingCoeffs.Chart

variable {X Y Z : J ⥤ LogSch}

def pull (c : LogSch.DChart B Y) (η : X ⟶ Y) : LogSch.DChart B X := c.post (LogSch.plsMap η)

lemma pull_app (c : LogSch.DChart B Y) (η : X ⟶ Y) (i) :
    (c.pull η).app i = (c.app i).pull (η.app i) := rfl

@[simp] lemma pull_id (c : LogSch.DChart B X) : c.pull (𝟙 X) = c :=
  Chart.ext (funext fun i => (c.app i).pull_id)

lemma pull_comp (c : LogSch.DChart B Z) (η : X ⟶ Y) (ε : Y ⟶ Z) :
    c.pull (η ≫ ε) = (c.pull ε).pull η :=
  Chart.ext (funext fun i => (c.app i).pull_comp ..)

lemma pre_pull (c : LogSch.DChart B Y) (φ : A.Hom B) (η : X ⟶ Y) :
    (c.pre φ).pull η = (c.pull η).pre φ := rfl

end PLRingCoeffs.Chart

variable {S T : LogSch}

namespace PLRingSh.Chart

def fam (c : LogSch.Chart B S) (X : J ⥤ LogFam S) : PLRingCoeffs.Chart B (LogFam.pls X) where
  app i := c.pull (X.obj i).π
  naturality {i j} g := by
    change (c.pull (X.obj j).π).pull (X.map g).hom = _
    rw [← pull_comp, (X.map g).over]; rfl

variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {u : S ⟶ T}

lemma fam_app (c : LogSch.Chart B S) (i) :
    (c.fam X).app i = c.pull (X.obj i).π := rfl

lemma fam_post (c : LogSch.Chart B T) (η : LogFam.DMap X Y u) :
    (c.fam Y).post η.plsMap = (c.pull u).fam X :=
  PLRingCoeffs.Chart.ext (funext fun i => by
    change (c.pull (Y.obj i).π).pull (η.app i).hom = (c.pull u).pull (X.obj i).π
    rw [← pull_comp, (η.app i).w, pull_comp])

lemma pre_fam (c : LogSch.Chart B S) (φ : A.Hom B) :
    (c.pre φ).fam X = (c.fam X).pre φ := rfl

lemma fam_nat {c : LogSch.Chart B T} {d : LogSch.Chart C S}
    {φ : B.Hom C} (h : c.pull u = d.pre φ) (η : LogFam.DMap X Y u) :
    (c.fam Y).post η.plsMap = (d.fam X).pre φ := by rw [fam_post, h, pre_fam]

@[simp] lemma fam_ofHom {X' : J ⥤ LogFam S}
    (c : LogSch.Chart B S) (η : X ⟶ X') :
    (c.fam X').post (LogFam.DMap.ofHom η).plsMap = c.fam X := by
  rw [fam_post, pull_id]

end PLRingSh.Chart

end OAI.NumberTheory.Transcendence

end
end
end
