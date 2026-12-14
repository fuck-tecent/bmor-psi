import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part045Criterion
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part047FormsSh
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part055StrictBasis
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part081Raw
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part105PLDiagramGeom

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Log.Diagram
section

/-!
# Forms for diagrams

Over `P : PLRingCoeffs S`, `D : DiffCoeffs P` specifies differential
forms on each component compatible dot-to-dot. This yields
`D.cdga : CDGACoeffs S`, functorial for maps compatible with
differential forms (predicate `Allows`, checked componentwise, yielding
`.map`). Composition and identity hold also using the arrow API.

Everything reindexes strictly; `J` needn't be finite or even in the site's
universe. Thus one can work with all objects under consideration
and restrict for particular subdiagrams.

Also compatibility with scalar constants.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {J I : Type*} [Category* J] [Category* I]
variable {S : Sites J} {T : Sites J} {U : Sites J}

structure DiffCoeffs (P : PLRingCoeffs S) where
  obj (i : J) : DiffSh (P.obj i).log
  move {i j : J} (f : i ⟶ j) : (obj j).Allows (obj i) (P.move f).log

namespace DiffSh.Allows

variable {X : Site} {Y : Site} {Z : Site}
variable {P : PLRingSh X} {Q : PLRingSh Y} {R : PLRingSh Z}
variable {D : DiffSh P.log} {E : DiffSh Q.log} {F : DiffSh R.log}
variable {f f' : Geom Y X} {g : Geom Z Y}
variable {φ : P.Map Q f} {φ' : P.Map Q f'} {ψ : Q.Map R g}

lemma map_congr (h : D.Allows E φ.log) (h' : D.Allows E φ'.log) (e : φ.arrow = φ'.arrow) :
    h.map.arrow = h'.map.arrow := by
  cases e
  rfl

lemma plComp (k : E.Allows F ψ.log) (h : D.Allows E φ.log) :
    D.Allows F (ψ.comp φ).log := k.comp h

lemma map_plComp (k : E.Allows F ψ.log) (h : D.Allows E φ.log) :
    (k.plComp h).map.arrow = k.map.arrow.comp h.map.arrow :=
  congrArg CDGASh.Map.arrow (k.map_comp h)

lemma plId (D : DiffSh P.log) : D.Allows D (PLRingSh.Map.id P).log := .id _

lemma map_plId : (plId D).map.arrow = .id _ :=
  congrArg CDGASh.Map.arrow map_id

end DiffSh.Allows

namespace DiffCoeffs

variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T} {R : PLRingCoeffs U}
variable {D : DiffCoeffs P} {E : DiffCoeffs Q} {F : DiffCoeffs R}
variable {f f' : T.Map S} {g : U.Map T}
variable {φ : PLRingCoeffs.Map f P Q} {φ' : PLRingCoeffs.Map f' P Q}
variable {ψ : PLRingCoeffs.Map g Q R}

abbrev cdga (D : DiffCoeffs P) : CDGACoeffs S where
  obj i := (D.obj i).cdga
  move f := (D.move f).map
  move_id i := ((D.move _).map_congr (.plId _) (P.move_id i)).trans DiffSh.Allows.map_plId
  move_comp f g := ((D.move _).map_congr (.plComp (D.move f) (D.move g))
    (P.move_comp f g)).trans (DiffSh.Allows.map_plComp _ _)

def Allows (D : DiffCoeffs P) (E : DiffCoeffs Q) (φ : PLRingCoeffs.Map f P Q) : Prop :=
  ∀ i, (D.obj i).Allows (E.obj i) (φ.app i).log

namespace Allows

lemma id (D : DiffCoeffs P) : D.Allows D (.id _) := fun _ => .id _

lemma comp (k : E.Allows F ψ) (h : D.Allows E φ) : D.Allows F (ψ.comp φ) :=
  fun i => (k i).plComp (h i)

def map (h : D.Allows E φ) : CDGACoeffs.Map f D.cdga E.cdga where
  app i := (h i).map
  naturality {i j} g :=
    ((E.move g).map_plComp (h j)).symm.trans
      ((((E.move g).plComp (h j)).map_congr ((h i).plComp (D.move g)) (φ.naturality g)).trans
        ((h i).map_plComp (D.move g)))

lemma map_app (h : D.Allows E φ) (i) : h.map.app i = (h i).map := rfl

@[simp] lemma map_id : (id D).map = .id _ :=
  CDGACoeffs.Map.ext (funext fun i => DiffSh.Allows.map_id (D := D.obj i))

lemma map_comp (k : E.Allows F ψ) (h : D.Allows E φ) :
    (k.comp h).map = k.map.comp h.map :=
  CDGACoeffs.Map.ext (funext fun i => (k i).map_comp (h i))

lemma map_congr (h : D.Allows E φ) (h' : D.Allows E φ') (e : φ.arrow = φ'.arrow) :
    h.map.arrow = h'.map.arrow :=
  CDGACoeffs.Arrow.ext (funext fun i => (h i).map_congr (h' i)
    (congrFun (congrArg PLRingCoeffs.Arrow.app e) i))

lemma congr (h : D.Allows E φ) (e : φ.arrow = φ'.arrow) : D.Allows E φ' := by
  have t : f = f' := congrArg PLRingCoeffs.Arrow.base e
  cases t; cases PLRingCoeffs.Map.arrow_injective e; exact h

lemma comp_congr {g' : U.Map S} {χ : PLRingCoeffs.Map g' P R}
    (k : E.Allows F ψ) (h : D.Allows E φ) (l : D.Allows F χ)
    (e : ψ.arrow.comp φ.arrow = χ.arrow) :
    k.map.arrow.comp h.map.arrow = l.map.arrow := by
  rw [← CDGACoeffs.Map.comp_arrow, ← map_comp]
  exact (k.comp h).map_congr l e

lemma id_congr {i : S.Map S} {ι : PLRingCoeffs.Map i P P}
    (h : D.Allows D ι) (e : ι.arrow = .id _) : h.map.arrow = .id _ := by
  rw [h.map_congr (id D) e, map_id]
  rfl

end Allows

def reindex (D : DiffCoeffs P) (G : I ⥤ J) : DiffCoeffs (P.reindex G) where
  obj i := D.obj (G.obj i)
  move g := D.move (G.map g)

lemma cdga_reindex (D : DiffCoeffs P) (G : I ⥤ J) :
    (D.reindex G).cdga = D.cdga.reindex G := rfl

lemma Allows.reindex (h : D.Allows E φ) (G : I ⥤ J) :
    (D.reindex G).Allows (E.reindex G) (φ.reindex G) := fun i => h (G.obj i)

lemma Allows.map_reindex (h : D.Allows E φ) (G : I ⥤ J) :
    (h.reindex G).map = h.map.reindex G := rfl

lemma preMap (D : DiffCoeffs P) {G H : I ⥤ J} (η : G ⟶ H) :
    (D.reindex H).Allows (D.reindex G) (P.preMap η) := fun i => D.move (η.app i)

lemma map_preMap (D : DiffCoeffs P) {G H : I ⥤ J} (η : G ⟶ H) :
    (D.preMap η).map = D.cdga.preMap η := rfl

def join (D D' : DiffCoeffs P) : DiffCoeffs P where
  obj i := (D.obj i).join (D'.obj i)
  move f := (D.move f).join (D'.move f)

lemma Allows.join {D' : DiffCoeffs P} {E' : DiffCoeffs Q}
    (h : D.Allows E φ) (h' : D'.Allows E' φ) :
    (D.join D').Allows (E.join E') φ := fun i => (h i).join (h' i)

lemma join_left (D D' : DiffCoeffs P) : D.Allows (D.join D') (.id _) :=
  fun i => (D.obj i).join_left _

lemma join_right (D D' : DiffCoeffs P) : D'.Allows (D.join D') (.id _) :=
  fun i => (D.obj i).join_right _

lemma allows_join {D' : DiffCoeffs P} (h : D.Allows E φ) (h' : D'.Allows E φ) :
    (D.join D').Allows E φ :=
  fun i => DiffSh.allows_join (h i) (h' i)

end DiffCoeffs

/-! ## Relative complexes for diagrams -/

namespace DiffSh

section

variable {X : Site} {Y : Site} {X' : Site} {Y' : Site}
variable {P : PLRingSh X} {Q : PLRingSh Y} {P' : PLRingSh X'} {Q' : PLRingSh Y'}
variable {f : Geom Y X} {f' : Geom Y' X'} {g : Geom X' X} {g' : Geom Y' Y}
variable {φ : P.Map Q f} {φ' : P'.Map Q' f'} {u : P.Map P' g} {v : Q.Map Q' g'}

lemma allows_rel_square (e : v.arrow.comp φ.arrow = φ'.arrow.comp u.arrow) :
    (rel φ.log).Allows (rel φ'.log) v.log := by
  apply allows_rel
  · intro s
    have e : v.ring.rawMap (φ.ring.rawMap s) = φ'.ring.rawMap (u.ring.rawMap s) :=
      congrArg (fun ψ => ψ.raw.ring s) e
    rw [e]
    exact rel_const _ _
  · intro s
    have e : v.log.rawMap (φ.log.rawMap s) = φ'.log.rawMap (u.log.rawMap s) :=
      congrArg (fun ψ => ψ.raw.map s) e
    rw [e]
    exact rel_logConst _ _

end

end DiffSh

namespace DiffCoeffs

variable {V : Sites J}
variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T}
variable {P' : PLRingCoeffs U} {Q' : PLRingCoeffs V}
variable {f : T.Map S} {f' : V.Map U} {g : U.Map S} {g' : V.Map T}
variable {φ : PLRingCoeffs.Map f P Q} {φ' : PLRingCoeffs.Map f' P' Q'}
variable {u : PLRingCoeffs.Map g P P'} {v : PLRingCoeffs.Map g' Q Q'}

def rel (φ : PLRingCoeffs.Map f P Q) : DiffCoeffs Q where
  obj i := DiffSh.rel (φ.app i).log
  move x := DiffSh.allows_rel_square (φ.naturality x)

lemma allows_rel_square (e : v.arrow.comp φ.arrow = φ'.arrow.comp u.arrow) :
    (rel φ).Allows (rel φ') v :=
  fun i => DiffSh.allows_rel_square (u := u.app i)
    (congrFun (congrArg PLRingCoeffs.Arrow.app e) i)

end DiffCoeffs

/-! ## Constants -/

variable {R R' : Type*} [CommRing R] [CommRing R']

namespace DiffSh

variable {X : Site} {Y : Site} {A : RingSh X} {B : RingSh Y}
variable {P : PrelogSh A} {Q : PrelogSh B}
variable {D : DiffSh P} {E : DiffSh Q}
variable {f : Geom Y X} {a : RingSh.Map f A B} {φ : P.Map Q a}
variable {σ : R →+* A.Sections} {τ : R' →+* B.Sections}

def Over.constMap (h : D.Over σ) : D.cdga.ConstMap R where
  app p := ((D.stalk p).base.toRingHom.comp
    ((A.eval (Sheets.const X Unit) p ()).comp σ)).codRestrict _ (fun r => show
      (D.stalk p).cdga.d ((D.stalk p).of (σ r p ())) = 0 by
        rw [Diff.d_of, Diff.Dx_eq_zero]; exact h r p)
  global r := D.map_of.global (σ r).isGlobal

@[simp] lemma Over.constMap_app_val (h : D.Over σ) (p r) :
    (h.constMap.app p r).val = (D.stalk p).base (σ r p ()) := rfl

lemma Allows.maps (h : D.Allows E φ)
    (hs : D.Over σ) (ht : E.Over τ) (g : R →+* R')
    (e : ∀ r, a.sections (σ r) = τ (g r)) :
    hs.constMap.Maps ht.constMap g h.map.arrow := by
  refine CDGASh.ConstMap.maps_iff.mpr fun p r => Subtype.ext ?_
  change (h p).map.f0 ((D.stalk _).base _) = (E.stalk p).base (τ (g r) p ())
  rw [Diff.Allows.map_base, ← e]
  rfl

lemma Over.pre (hs : D.Over σ) (g : R' →+* R) : D.Over (σ.comp g) :=
  fun r => hs (g r)

end DiffSh

abbrev PLRingCoeffs.HasScalars (P : PLRingCoeffs S)
    (σ : ∀ i, R →+* (P.obj i).A.Sections) : Prop :=
  ∀ {i j} (f : i ⟶ j) r, (P.move f).ring.sections (σ j r) = σ i r

namespace DiffCoeffs

variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T}
variable {D : DiffCoeffs P} {E : DiffCoeffs Q}
variable {f : T.Map S} {φ : PLRingCoeffs.Map f P Q}
variable {σ : ∀ i, R →+* (P.obj i).A.Sections}
variable {τ : ∀ i, R' →+* (Q.obj i).A.Sections}

/-- The scalars act as constants. -/
structure Over (D : DiffCoeffs P) (σ : ∀ i, R →+* (P.obj i).A.Sections) : Prop where
  obj i : (D.obj i).Over (σ i)
  move : P.HasScalars σ

def Over.constMap (h : D.Over σ) : D.cdga.ConstMap R where
  app i := (h.obj i).constMap
  naturality f := (D.move f).maps (h.obj _) (h.obj _) _ (h.move f)

lemma Allows.maps (h : D.Allows E φ)
    (hs : D.Over σ) (ht : E.Over τ) (g : R →+* R')
    (e : ∀ i r, (φ.app i).ring.sections (σ i r) = τ i (g r)) :
    hs.constMap.Maps ht.constMap g h.map.arrow :=
  CDGACoeffs.ConstMap.maps_iff.mpr fun i => (h i).maps (hs.obj i) (ht.obj i) _ (e i)

lemma Over.pre (hs : D.Over σ) (g : R' →+* R) : D.Over (fun i => (σ i).comp g) :=
  ⟨fun i => (hs.obj i).pre g, fun f r => hs.move f (g r)⟩

lemma post_hasScalars (hs : P.HasScalars σ) (φ : PLRingCoeffs.Map f P Q) :
    Q.HasScalars (fun i => (φ.app i).ring.sections.comp (σ i)) := by
  intro i j g r
  dsimp only [RingHom.comp_apply]
  rw [← hs g r]
  exact congrArg (fun ψ => ψ.toMap.ring.sections (σ j r)) (φ.naturality g)

lemma Allows.over (h : D.Allows E φ) (hs : D.Over σ) :
    E.Over (fun i => (φ.app i).ring.sections.comp (σ i)) :=
  ⟨fun i => (h i).over (hs.obj i), post_hasScalars hs.move φ⟩

lemma rel_over (hs : P.HasScalars σ) (φ : PLRingCoeffs.Map f P Q) :
    (rel φ).Over (fun i => (φ.app i).ring.sections.comp (σ i)) :=
  ⟨fun _ => DiffSh.rel_over _ _, post_hasScalars hs φ⟩

/-- Diagrams of forms relative to scalar constants. -/
def coeffOver (P : PLRingCoeffs S) (σ : ∀ i, R →+* (P.obj i).A.Sections)
    (hs : P.HasScalars σ) : DiffCoeffs P where
  obj i := DiffSh.over _ (σ i)
  move {i j} f := DiffSh.allows_over (fun p r => by
    have e : (P.move f).ring p (σ j r _ ()) = σ i r p () :=
      congrArg (fun s => s p ()) (hs f r)
    rw [e]
    exact DiffSh.over_over _ (σ i) r p)

lemma over_over (hs : P.HasScalars σ) : (coeffOver P σ hs).Over σ :=
  ⟨fun _ => DiffSh.over_over _ _, hs⟩

lemma Over.reindex (h : D.Over σ) (G : I ⥤ J) :
    (D.reindex G).Over (fun i => σ (G.obj i)) :=
  ⟨fun _ => h.obj _, fun f => h.move (G.map f)⟩

lemma Over.constMap_reindex (h : D.Over σ) (G : I ⥤ J) :
    (h.reindex G).constMap = h.constMap.reindex G := rfl

end DiffCoeffs

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.Family
section

/-!
# Relative de Rham complex on families

For a family `A : LogFam S`, `A.diff` gives the relative logarithmic
de Rham complex. We package mainly for diagrams `X : J ⥤ LogFam S`:

* `diffs X`; `forms X : CDGACoeffs (sites X)`, `coeffs X : Coeffs (sites X)`.
* `DMap.formsMap` and `DMap.coeffArrow` over any change of base.
* `constMap X α`: scalar constants given ring map `α : R →+* S.X.𝒪.Sections`.

Reindexing is definitional, though unification across reindexing of the
larger expressions here can cost tens of thousands of heartbeats; we
include lemmas below that may be used instead. Schemes small,
no other hypotheses.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

variable {S T U : LogSch}

namespace LogSch

abbrev Hom.mapSec (u : S ⟶ T) : T.X.𝒪.Sections →+* S.X.𝒪.Sections :=
  u.hom.map𝒪.sections

lemma comp_mapSec (u : S ⟶ T) (v : T ⟶ U) :
    (u ≫ v).mapSec = u.mapSec.comp v.mapSec :=
  congrArg (fun a => a.toMap.ring.sections) (comp_pl u v)

lemma id_mapSec (S : LogSch) : (𝟙 S : S ⟶ S).mapSec = RingHom.id _ :=
  congrArg (fun a => a.toMap.ring.sections) (id_pl S)

end LogSch

namespace LogFam

variable {A : LogFam S} {B : LogFam T}
variable {u : S ⟶ T} {v : T ⟶ U}

abbrev diff (A : LogFam S) : DiffSh A.total.log := .rel A.π.log

lemma Map.allows (f : A.Map B u) : B.diff.Allows A.diff f.hom.log :=
  DiffSh.allows_rel_square (φ := B.π.pl) (φ' := A.π.pl)
    (u := u.pl) (v := f.hom.pl) (by rw [← LogSch.comp_pl, f.w, LogSch.comp_pl])

lemma Map.mapSec (f : A.Map B u) (x) :
    f.hom.mapSec (B.π.mapSec x) = A.π.mapSec (u.mapSec x) := by
  rw [← RingHom.comp_apply, ← LogSch.comp_mapSec, f.w, LogSch.comp_mapSec, RingHom.comp_apply]

variable {J I : Type*} [Category* J] [Category* I]
variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {Z : J ⥤ LogFam U}

abbrev diffs (X : J ⥤ LogFam S) : DiffCoeffs (pls X) where
  obj i := (X.obj i).diff
  move f := Map.allows (X.map f)

abbrev forms (X : J ⥤ LogFam S) : CDGACoeffs (sites X) :=
  (diffs X).cdga

abbrev coeffs (X : J ⥤ LogFam S) : Coeffs (sites X) :=
  (forms X).cx

lemma coeffs_reindex (X : J ⥤ LogFam S) (G : I ⥤ J) :
    coeffs (G ⋙ X) = (coeffs X).pre G := rfl

namespace DMap

lemma allows (η : DMap X Y u) : (diffs Y).Allows (diffs X) η.plsMap :=
  fun i => (η.app i).allows

def formsMap (η : DMap X Y u) : CDGACoeffs.Map η.sitesMap (forms Y) (forms X) :=
  η.allows.map

lemma formsMap_app (η : DMap X Y u) (i) :
    η.formsMap.app i = (η.app i).allows.map := rfl

@[simp] lemma formsMap_id :
    (ofHom (𝟙 X)).formsMap.arrow = .id _ :=
  (ofHom (𝟙 X)).allows.id_congr plsMap_id

lemma formsMap_comp (η : DMap X Y u) (ε : DMap Y Z v) :
    (ε.comp η).formsMap.arrow = η.formsMap.arrow.comp ε.formsMap.arrow :=
  (η.allows.comp_congr ε.allows _ (plsMap_comp ..).symm).symm

lemma formsMap_congr (η : DMap X Y u)
    {u' : S ⟶ T} (η' : DMap X Y u') (e : ∀ i, (η.app i).hom = (η'.app i).hom) :
    η.formsMap.arrow = η'.formsMap.arrow :=
  η.allows.map_congr _ (PLRingCoeffs.Arrow.ext
    (funext fun i => congrArg (fun a => a.pl.arrow) (e i)))

def coeffArrow (η : DMap X Y u) : (coeffs Y).Arrow (coeffs X) :=
  η.formsMap.arrow.cx

lemma coeffArrow_base (η : DMap X Y u) : η.coeffArrow.base = η.sitesMap := rfl

@[simp] lemma coeffArrow_id :
    (ofHom (𝟙 X)).coeffArrow = .id _ := by
  rw [coeffArrow, formsMap_id]; rfl

lemma coeffArrow_comp (η : DMap X Y u) (ε : DMap Y Z v) :
    (ε.comp η).coeffArrow = η.coeffArrow.comp ε.coeffArrow := by
  rw [coeffArrow, formsMap_comp]; rfl

lemma coeffArrow_congr (η : DMap X Y u)
    {u' : S ⟶ T} (η' : DMap X Y u') (e : ∀ i, (η.app i).hom = (η'.app i).hom) :
    η.coeffArrow = η'.coeffArrow :=
  congrArg CDGACoeffs.Arrow.cx (formsMap_congr η η' e)

@[simp] lemma coeffArrow_castBase (η : DMap X Y u) {u' : S ⟶ T} (e : u = u') :
    (η.castBase e).coeffArrow = η.coeffArrow := rfl

lemma coeffArrow_whisker (η : DMap X Y u) (G : I ⥤ J) :
    (η.whisker G).coeffArrow = η.coeffArrow.pre G := rfl

lemma coeffArrow_whiskerRight {G H : I ⥤ J} (θ : G ⟶ H) :
    (ofHom (Functor.whiskerRight θ X)).coeffArrow = (coeffs X).preMap θ := rfl

end DMap

variable {R R' : Type*} [CommRing R] [CommRing R']

abbrev scalarSection (A : LogFam S) (α : R →+* S.X.𝒪.Sections) : R →+* A.X.𝒪.Sections :=
  A.π.mapSec.comp α

lemma diffs_over (X : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections) :
    (diffs X).Over (fun i => (X.obj i).scalarSection α) where
  obj _ := DiffSh.rel_over _ α
  move f r := by
    have e := Map.mapSec (X.map f) (α r)
    rw [LogSch.id_mapSec] at e
    exact e

def constMap (X : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections) : (forms X).ConstMap R :=
  (diffs_over X α).constMap

lemma constMap_reindex (X : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections) (G : I ⥤ J) :
    constMap (G ⋙ X) α = (constMap X α).reindex G := rfl

namespace DMap

variable {α : R →+* T.X.𝒪.Sections} {β : R' →+* S.X.𝒪.Sections}

lemma maps (η : DMap X Y u) (g : R →+* R') (h : ∀ r, u.mapSec (α r) = β (g r)) :
    (constMap Y α).Maps (constMap X β) g η.formsMap.arrow :=
  η.allows.maps (diffs_over Y α) (diffs_over X β) g
    (fun i r => ((η.app i).mapSec (α r)).trans (congrArg _ (h r)))

lemma semilinear (η : DMap X Y u) (g : R →+* R') (h : ∀ r, u.mapSec (α r) = β (g r)) :
    letI : (coeffs Y).Scalar R := (constMap Y α).scalar
    letI : (coeffs X).Scalar R' := (constMap X β).scalar
    η.coeffArrow.Semilinear g :=
  (η.maps g h).semilinear

end DMap
end LogFam

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.Wedge
section

/-! # Wedge products and bases -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open GA Module

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable (D : Diff P) {n : ℕ}

def wedge (n : ℕ) : D.Omega [⋀^Fin n]→ₗ[A] D.cdga.Piece n :=
  (Exterior.power A _ n).toLinearMap.compAlternatingMap (exteriorPower.ιMulti A n)

lemma coe_wedge (v : Fin n → D.Omega) :
    (D.wedge n v : D.cdga) = (List.ofFn (D.ι ∘ v)).prod := rfl

lemma Allows.pieceMap_wedge {D : Diff P} {E : Diff Q} {f : A →+* B} {φ : P.Hom Q f}
    (h : D.Allows E φ) (v : Fin n → D.Omega) :
    h.pieceMap _ (D.wedge n v) = E.wedge n (h.omegaMap ∘ v) :=
  Piece.ext (Exterior.map_ιMulti h.omegaMap v)

lemma wedge_span {s : Set D.Omega} (hs : Submodule.span A s = ⊤) :
    Submodule.span A (D.wedge n '' {v | Set.range v ⊆ s}) = ⊤ := by
  let e : _ ≃ₗ[A] D.cdga.Piece n := Exterior.power A D.Omega n
  change Submodule.span A ((e.toLinearMap ∘ exteriorPower.ιMulti A n) '' _) = ⊤
  rw [Set.image_comp, ← Submodule.map_span, exteriorPower.ιMulti_span_of_span _ _ _ hs]
  simp

variable {ι : Type*}

section
variable [LinearOrder ι] (b : Basis ι A D.Omega)

/-- Induced basis in degree n. -/
def wedgeBasis (n : ℕ) (b : Basis ι A D.Omega) :
    Basis (Set.powersetCard ι n) A (D.cdga.Piece n) :=
  (b.exteriorPower n).map (Exterior.power A _ n)

lemma wedgeBasis_apply (s) :
    D.wedgeBasis n b s =
      D.wedge n (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
  erw [wedgeBasis, Basis.map_apply, exteriorPower.basis_apply]; rfl

end

lemma piece_subsingleton_neg {i : ℤ} (h : i < 0) : Subsingleton (D.cdga.Piece i) := by
  constructor
  intro x y
  apply Piece.ext
  have z (x : D.cdga.Piece i) : x.val = 0 := by
    have hx := x.property
    rwa [D.cdga_nonneg i h] at hx
  rw [z, z]

lemma piece_free (b : Basis ι A D.Omega) (i : ℤ) : Module.Free A (D.cdga.Piece i) := by
  classical
  cases i with
  | ofNat n =>
    let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    exact Free.of_basis (D.wedgeBasis n b)
  | negSucc n =>
    have := D.piece_subsingleton_neg (Int.negSucc_lt_zero n)
    infer_instance

lemma piece_subsingleton [Finite ι] (b : Basis ι A D.Omega) {i : ℤ}
    (h : Nat.card ι < i) : Subsingleton (D.cdga.Piece i) := by
  classical
  lift i to ℕ using by omega
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  constructor
  intro x y
  apply (D.wedgeBasis i b).repr.injective
  ext s
  have e : i ≤ Nat.card ι :=
    Nat.card_fin i ▸ Nat.card_le_card_of_injective _
      (Set.powersetCard.ofFinEmbEquiv.symm s).injective
  omega

end OAI.NumberTheory.Transcendence.Diff

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
section

/-! # Relative differentials of a strict smooth morphism

Stalkwise coordinate bases, rank bounds, and spanning by global
differentials on affines.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Diff

lemma span_rel_dx_localization {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {P : Prelog A} {Q : Prelog B} {φ : P.Hom Q f} (s : φ.IsStrict)
    [Algebra C B] (S : Submonoid C) [IsLocalization S B] :
    Submodule.span B (Set.range ((rel φ).dx ∘ algebraMap C B)) = ⊤ := by
  let M := Submodule.span B (Set.range ((rel φ).dx ∘ algebraMap C B))
  have z (c : C) : M.mkQ ((rel φ).dx (algebraMap C B c)) = 0 :=
    (Submodule.Quotient.mk_eq_zero M).mpr (Submodule.subset_span ⟨c,rfl⟩)
  suffices M.mkQ = 0 by
    simpa using congrArg LinearMap.ker this
  refine omega_ext_strict s (fun b => ?_) (by simp)
  obtain ⟨⟨a,t⟩, e⟩ := IsLocalization.surj S b
  apply (IsLocalization.map_units B t).smul_eq_zero.mp
  have h := z a
  rw [← e, dx_mul, map_add, map_smul, map_smul, z, smul_zero, zero_add] at h
  exact h

end Diff

namespace LogFam

open Module

variable {S : LogSch} (A : LogFam S) {x : A.X}

/-- A coordinate basis for the strict relative differentials. -/
def strictBasis (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) : Basis ι (A.X.𝒪 x) (A.diff.stalk x).Omega :=
  c.formal.relBasis s

lemma strictBasis_apply (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) (i) :
    A.strictBasis s c i = (A.diff.stalk x).dx (z i) :=
  c.formal.relBasis_apply s i

lemma exists_strict_basis (s : (A.π.log.stalk x).IsStrict) (h : A.π.hom.SmoothAt x) :
    Nonempty (Basis (Fin (A.π.hom.rdim x)) (A.X.𝒪 x) (A.diff.stalk x).Omega) := by
  obtain ⟨z,c⟩ := h.exists_chart
  exact ⟨A.strictBasis s c⟩

lemma piece_subsingleton_of_strict (s : (A.π.log.stalk x).IsStrict)
    (h : A.π.hom.SmoothAt x) {i : ℤ} (hi : A.π.hom.rdim x < i) :
    Subsingleton ((A.diff.stalk x).cdga.Piece i) := by
  obtain ⟨b⟩ := A.exists_strict_basis s h
  apply Diff.piece_subsingleton (A.diff.stalk x) b
  simpa

lemma span_dx_of_strict (s : (A.π.log.stalk x).IsStrict)
    {U : A.X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    Submodule.span (A.X.𝒪 x)
      (Set.range ((A.diff.stalk x).dx ∘ A.X.germOs U x hx)) = ⊤ := by
  letI : Algebra Γ(A.X, U) (A.X.𝒪 x) := (A.X.germOs U x hx).toAlgebra
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization.AtPrime (A.X.𝒪 x) p := hU.isLocalization_stalk ⟨x,hx⟩
  exact Diff.span_rel_dx_localization (B := A.X.𝒪 x) s p.primeCompl

end LogFam
end OAI.NumberTheory.Transcendence

end
end
end
