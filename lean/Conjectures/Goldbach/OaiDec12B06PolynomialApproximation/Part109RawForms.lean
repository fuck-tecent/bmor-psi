import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part069DiagramRG
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part081Raw
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part107StrictSmooth

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Log.Space
section

/-!
# A total category for spaces with differential forms

`DiffSpace`: small stalks. Packing and unpacking diagrams.
`Theory`: a presheaf of complexes, with scalar actions for scalar
constants. `derived` for de Rham hypercohomology, `sections` for global
forms.

Also a performance device: high-level users can stay at this level of
abstraction rather than reducing to diagram operations. In particular
consider setting

    tag [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into

where unfolding the internals isn't needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {J I : Type*} [Category* J] [Category* I]

/-- A site with a sheaf of prelog rings and a theory of differential forms. -/
structure DiffSpace where
  site : Site
  pl : PLRingSh site
  diff : DiffSh pl.log

namespace DiffSpace

variable {A B C : DiffSpace}

structure Hom (A B : DiffSpace) where
  arrow : B.pl.Arrow A.pl
  allows : B.diff.Allows A.diff arrow.toMap.log

instance : Quiver DiffSpace := ⟨Hom⟩

lemma hom_ext {f g : A ⟶ B} (h : f.arrow = g.arrow) : f = g := by
  cases f; cases g; cases h; rfl

instance : LargeCategory DiffSpace where
  id _ := ⟨.id _, .plId _⟩
  comp f g := ⟨f.arrow.comp g.arrow, f.allows.plComp g.allows⟩
  id_comp _ := hom_ext (PLRingSh.Arrow.id_comp _)
  comp_id _ := hom_ext (PLRingSh.Arrow.comp_id _)
  assoc _ _ _ := hom_ext (PLRingSh.Arrow.comp_assoc ..)

lemma id_arrow : (𝟙 A : A ⟶ A).arrow = .id _ := rfl

lemma comp_arrow (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).arrow = f.arrow.comp g.arrow := rfl

/-! ### Diagrams -/

variable {X Y : J ⥤ DiffSpace}

abbrev sites (X : J ⥤ DiffSpace) : Sites J where
  obj i := (X.obj i).site
  map f := (X.map f).arrow.base
  map_id i := congrArg (fun a => a.arrow.base) (X.map_id i)
  map_comp f g := congrArg (fun a => a.arrow.base) (X.map_comp f g)

abbrev pls (X : J ⥤ DiffSpace) : PLRingCoeffs (sites X) where
  obj i := (X.obj i).pl
  move f := (X.map f).arrow.toMap
  move_id i := congrArg Hom.arrow (X.map_id i)
  move_comp f g := congrArg Hom.arrow (X.map_comp f g)

abbrev diffs (X : J ⥤ DiffSpace) : DiffCoeffs (pls X) where
  obj i := (X.obj i).diff
  move f := (X.map f).allows

def plsArrow (η : X ⟶ Y) : (pls Y).Arrow (pls X) where
  app i := (η.app i).arrow
  naturality f := congrArg Hom.arrow (η.naturality f)

lemma allows (η : X ⟶ Y) : (diffs Y).Allows (diffs X) (plsArrow η).toMap :=
  fun i => (η.app i).allows

end DiffSpace

namespace DiffCoeffs

variable {S T : Sites J} {P : PLRingCoeffs S} {Q : PLRingCoeffs T}
  {D : DiffCoeffs P} {E : DiffCoeffs Q}

def spaces (D : DiffCoeffs P) : J ⥤ DiffSpace where
  obj i := ⟨_, P.obj i, D.obj i⟩
  map f := ⟨(P.move f).arrow, D.move f⟩
  map_id i := DiffSpace.hom_ext (P.move_id i)
  map_comp f g := DiffSpace.hom_ext (P.move_comp f g)

def Allows.transformation {f : T.Map S} {φ : PLRingCoeffs.Map f P Q} (h : D.Allows E φ) :
    E.spaces ⟶ D.spaces where
  app i := ⟨(φ.app i).arrow, h i⟩
  naturality _ _ g := DiffSpace.hom_ext (φ.naturality g)

lemma diffs_spaces (D : DiffCoeffs P) : DiffSpace.diffs D.spaces = D := rfl

lemma spaces_diffs (X : J ⥤ DiffSpace) : (DiffSpace.diffs X).spaces = X := rfl

end DiffCoeffs

namespace DiffSpace

variable {A B C : DiffSpace} {X Y : J ⥤ DiffSpace}
variable {R L : Type} [CommRing R] [CommRing L]

/-! ### Scalars -/

structure Scalar (A : DiffSpace) (R : Type) [CommRing R] where
  val : R →+* A.pl.A.Sections
  isOver : A.diff.Over val

namespace Scalar

/-- Scalars on spaces compatible with pullback. -/
def Maps (s : B.Scalar R) (t : A.Scalar L) (σ : R →+* L) (f : A ⟶ B) : Prop :=
  ∀ r, f.arrow.toMap.ring.sections (s.val r) = t.val (σ r)

def pre (s : A.Scalar L) (σ : R →+* L) : A.Scalar R :=
  ⟨_, s.isOver.pre σ⟩

lemma maps_pre (s : A.Scalar L) (σ : R →+* L) :
    (s.pre σ).Maps s σ (𝟙 A) := fun _ => rfl

def pull (s : B.Scalar R) (f : A ⟶ B) : A.Scalar R :=
  ⟨_, f.allows.over s.isOver⟩

lemma maps_pull (s : B.Scalar R) (f : A ⟶ B) :
    s.Maps (s.pull f) (RingHom.id _) f := fun _ => rfl

end Scalar

structure Scalars (X : J ⥤ DiffSpace) (R : Type) [CommRing R] where
  app (i : J) : (X.obj i).Scalar R
  natural {i j : J} (f : i ⟶ j) : (app j).Maps (app i) (RingHom.id _) (X.map f)

lemma Scalars.over (s : Scalars X R) : (diffs X).Over (fun i => (s.app i).val) where
  obj i := (s.app i).isOver
  move f := s.natural f

def Scalars.ofOver {r : ∀ i, R →+* (X.obj i).pl.A.Sections} (h : (diffs X).Over r) :
    Scalars X R where
  app i := ⟨_, h.obj i⟩
  natural f := h.move f

def Scalars.Maps (s : Scalars Y R) (t : Scalars X L) (σ : R →+* L) (η : X ⟶ Y) : Prop :=
  ∀ i, (s.app i).Maps (t.app i) σ (η.app i)

def Scalars.reindex (s : Scalars X R) (G : I ⥤ J) : Scalars (G ⋙ X) R where
  app i := s.app (G.obj i)
  natural f := s.natural (G.map f)

/-! ### Forms -/

abbrev cdga (A : DiffSpace) : CDGASh A.site := A.diff.cdga

def Hom.forms (f : A ⟶ B) : B.cdga.Arrow A.cdga := f.allows.map.arrow

lemma forms_comp (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).forms = f.forms.comp g.forms :=
  DiffSh.Allows.map_plComp (φ := g.arrow.toMap) (ψ := f.arrow.toMap) f.allows g.allows

lemma forms_id : (𝟙 A : A ⟶ A).forms = .id _ :=
  DiffSh.Allows.map_plId (P := A.pl) (D := A.diff)

def Scalar.constMap (s : A.Scalar R) : A.cdga.ConstMap R := s.isOver.constMap

lemma Scalar.Maps.constMap {s : B.Scalar R} {t : A.Scalar L} {σ : R →+* L} {f : A ⟶ B}
    (h : s.Maps t σ f) :
    s.constMap.Maps t.constMap σ f.forms :=
  f.allows.maps s.isOver t.isOver _ h

/-! ### Sheaf theories -/

/-- Functorial complexes of sheaves, with scalar action.
-/
structure SheafTheory where
  data : Coeffs.{0, 0} (sites (𝟭 DiffSpace))
  scalar {A : DiffSpace} {R : Type} [CommRing R] (s : A.Scalar R) : (data.obj A).Scalar R
  semi {A B : DiffSpace} {R L : Type} [CommRing R] [CommRing L] {σ : R →+* L}
    {s : B.Scalar R} {t : A.Scalar L} {f : A ⟶ B} (h : s.Maps t σ f) :
    letI := scalar s
    letI := scalar t
    (data.map f).Semilinear σ

def deRham : SheafTheory where
  data := (diffs (𝟭 DiffSpace)).cdga.cx
  scalar s := s.constMap.scalar
  semi h := h.constMap.semilinear

namespace SheafTheory

variable (S : SheafTheory)

abbrev coeffs (X : J ⥤ DiffSpace) : Coeffs (sites X) := S.data.pre X

def nat (η : X ⟶ Y) : (S.coeffs Y).Arrow (S.coeffs X) := S.data.preMap η

def scalars (s : Scalars X R) : (S.coeffs X).Scalar R where
  scalar i := S.scalar (s.app i)
  linear f := S.semi (s.natural f)

lemma semi_nat {s : Scalars Y R} {t : Scalars X L} {σ : R →+* L} {η : X ⟶ Y}
    (h : s.Maps t σ η) :
    letI := S.scalars s
    letI := S.scalars t
    (S.nat η).Semilinear σ :=
  fun i => S.semi (h i)

end SheafTheory

/-! ### Theory: presheaf of complexes with scalars -/

structure Theory where
  obj' (A : DiffSpace) : Cx.{0}
  map' {A B : DiffSpace} (f : A ⟶ B) : (OAI.NumberTheory.Transcendence.Cx.Hom (obj' B) (obj' A))
  id' (A : DiffSpace) : map' (𝟙 A) = .id _
  comp' {A B C : DiffSpace} (f : A ⟶ B) (g : B ⟶ C) : map' (f ≫ g) = (map' f).comp (map' g)
  scalar' {A : DiffSpace} {R : Type} [CommRing R] (s : A.Scalar R) : (obj' A).Scalar R
  semi' {A B : DiffSpace} {R L : Type} [CommRing R] [CommRing L] {σ : R →+* L}
    {s : B.Scalar R} {t : A.Scalar L} {f : A ⟶ B} (h : s.Maps t σ f) :
    letI := scalar' s
    letI := scalar' t
    (map' f).Semilinear σ

namespace Theory

variable (P : Theory)

-- Non-projection aliases.
def obj (A : DiffSpace) : Cx := P.obj' A

def map (f : A ⟶ B) : (OAI.NumberTheory.Transcendence.Cx.Hom (P.obj B) (P.obj A)) := P.map' f

@[simp] lemma map_id : P.map (𝟙 A) = .id _ := P.id' _

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) :
    P.map (f ≫ g) = (P.map f).comp (P.map g) := P.comp' f g

def scalar (s : A.Scalar R) : (P.obj A).Scalar R := P.scalar' s

lemma semi {s : B.Scalar R} {t : A.Scalar L} {σ : R →+* L} {f : A ⟶ B}
    (h : s.Maps t σ f) :
    letI := P.scalar s
    letI := P.scalar t
    (P.map f).Semilinear σ := P.semi' h

def eval (X : J ⥤ DiffSpace) : Jᵒᵖ ⥤ Cx where
  obj i := P.obj (X.obj i.unop)
  map f := P.map (X.map f.unop)
  map_id i := by rw [unop_id, X.map_id, map_id]; rfl
  map_comp f g := by rw [unop_comp, X.map_comp, map_comp]; rfl

lemma eval_obj (X : J ⥤ DiffSpace) (i) : (P.eval X).obj i = P.obj (X.obj i.unop) := rfl

lemma eval_map (X : J ⥤ DiffSpace) {i j} (f : i ⟶ j) :
    (P.eval X).map f = P.map (X.map f.unop) := rfl

lemma eval_reindex (X : J ⥤ DiffSpace) (G : I ⥤ J) :
    P.eval (G ⋙ X) = G.op ⋙ P.eval X := rfl

def nat (η : X ⟶ Y) : Cx.NatX (P.eval Y) (P.eval X) where
  app i := P.map (η.app i.unop)
  naturality f := by erw [eval_map, eval_map, ← map_comp, ← map_comp, η.naturality]

lemma nat_app (η : X ⟶ Y) (i) : (P.nat η).app i = P.map (η.app i.unop) := rfl

@[simp] lemma nat_id : P.nat (𝟙 X) = .id _ := Cx.NatX.ext fun _ => P.map_id

lemma nat_comp {Z : J ⥤ DiffSpace} (η : X ⟶ Y) (θ : Y ⟶ Z) :
    P.nat (η ≫ θ) = (P.nat η).comp (P.nat θ) :=
  Cx.NatX.ext fun i => P.map_comp (η.app i.unop) (θ.app i.unop)

lemma nat_reindex (η : X ⟶ Y) (G : I ⥤ J) :
    P.nat (Functor.whiskerLeft G η) = (P.nat η).whisker G.op := rfl

lemma nat_whiskerRight (X : J ⥤ DiffSpace) {G H : I ⥤ J} (θ : G ⟶ H) :
    P.nat (Functor.whiskerRight θ X) =
      .ofNatTrans (Functor.whiskerRight (NatTrans.op θ) (P.eval X)) := rfl

def scalars (s : Scalars X R) : Cx.ScalarF R (P.eval X) where
  scalar i := P.scalar (s.app i.unop)
  linear f := P.semi (s.natural f.unop)

lemma semi_nat {s : Scalars Y R} {t : Scalars X L} {σ : R →+* L} {η : X ⟶ Y}
    (h : s.Maps t σ η) :
    letI := P.scalars s
    letI := P.scalars t
    (P.nat η).Semilinear σ :=
  fun i => P.semi (h i.unop)

end Theory

/-- Morphism between theories. -/
structure TheoryMap (P Q : Theory) where
  app (A : DiffSpace) : (OAI.NumberTheory.Transcendence.Cx.Hom (P.obj A) (Q.obj A))
  naturality {A B : DiffSpace} (f : A ⟶ B) :
    (Q.map f).comp (app B) = (app A).comp (P.map f)
  linear {A : DiffSpace} {R : Type} [CommRing R] (s : A.Scalar R) :
    letI := P.scalar s
    letI := Q.scalar s
    (app A).Linear R

namespace TheoryMap

variable {P Q : Theory}

-- Alias for performance
def obj (u : TheoryMap P Q) (A : DiffSpace) : (OAI.NumberTheory.Transcendence.Cx.Hom (P.obj A) (Q.obj A)) := u.app A

def eval (u : TheoryMap P Q) (X : J ⥤ DiffSpace) :
    Cx.NatX (P.eval X) (Q.eval X) where
  app i := u.obj (X.obj i.unop)
  naturality _ := u.naturality _

lemma eval_app (u : TheoryMap P Q) (X : J ⥤ DiffSpace) (i) :
    (u.eval X).app i = u.obj (X.obj i.unop) := rfl

lemma eval_linear (u : TheoryMap P Q) (s : Scalars X R) :
    letI := P.scalars s
    letI := Q.scalars s
    (u.eval X).Linear R :=
  fun _ => u.linear (s.app _)

lemma eval_nat (u : TheoryMap P Q) (η : X ⟶ Y) :
    (Q.nat η).comp (u.eval Y) = (u.eval X).comp (P.nat η) :=
  Cx.NatX.ext fun _ => u.naturality _

lemma eval_reindex (u : TheoryMap P Q) (X : J ⥤ DiffSpace) (G : I ⥤ J) :
    u.eval (G ⋙ X) = (u.eval X).whisker G.op := rfl

end TheoryMap

/-! ### Sections and derived sections -/

namespace SheafTheory

variable (S : SheafTheory)

def global : Theory where
  obj' A := (S.data.obj A).globalCx
  map' f := (S.data.map f).global
  id' A := by rw [S.data.map_id]; rfl
  comp' f g := by rw [S.data.map_comp]; rfl
  scalar' {A} {R} _ s := letI := S.scalar s; inferInstance
  semi' {A B R L} _ _ {σ s t f} h := by
    let := S.scalar s
    let := S.scalar t
    have hf : (S.data.map f).Semilinear σ := S.semi h
    exact hf.onSection _

def hyper : Theory where
  obj' A := (S.data.obj A).Rsections
  map' f := (S.data.map f).rg
  id' A := by rw [S.data.map_id, CxSh.Arrow.rg_id]
  comp' f g := by rw [S.data.map_comp, CxSh.Arrow.rg_comp]
  scalar' {A} {R} _ s := letI := S.scalar s; inferInstance
  semi' {A B R L} _ _ {σ s t f} h := by
    let := S.scalar s
    let := S.scalar t
    have hf : (S.data.map f).Semilinear σ := S.semi h
    exact hf.rg

def into : TheoryMap S.global S.hyper where
  app A := (S.data.obj A).intoRsections
  naturality f := (S.data.map f).intoRsections.symm
  linear {A} {_} _ s := letI := S.scalar s; CxSh.intoRsections_linear (S.data.obj A)

end SheafTheory

/-- Derived global sections of differential forms. -/
def derived : Theory := deRham.hyper

/-- Global sections of differential forms. -/
def sections : Theory := deRham.global

/-- Map from sections to derived sections. -/
def into : TheoryMap sections derived := deRham.into

end DiffSpace
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.DR
section

/-!
# Relative logarithmic de Rham complexes

* `LogFam.spaces` lifts diagrams of log families to `DiffSpace`.
* `LogFam.DR` the resulting presheaf of relative de Rham cochains.
* `LogFam.DMap.dr` maps across varying base.
* `LogFam.drScalar` action of scalar constants given on the base.

-/

section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.LogFam

variable {J I : Type*} [Category* J] [Category* I]
variable {S T U : LogSch}
variable {A : LogFam S} {B : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}
variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {Z : J ⥤ LogFam U}

def space (A : LogFam S) : DiffSpace :=
  ⟨_, A.total.PL, A.diff⟩

namespace Map

def space (f : A.Map B u) : A.space ⟶ B.space :=
  ⟨f.hom.pl.arrow, f.allows⟩

lemma space_congr {f : A.Map B u} {u' : S ⟶ T} {g : A.Map B u'}
    (e : f.hom = g.hom) : f.space = g.space :=
  DiffSpace.hom_ext (congrArg (fun a => a.pl.arrow) e)

lemma space_id : space (𝟙 A) = 𝟙 _ :=
  DiffSpace.hom_ext (LogSch.id_pl _)

lemma space_comp (f : A.Map B u) (g : B.Map C v) :
    (g.comp f).space = f.space ≫ g.space :=
  DiffSpace.hom_ext (LogSch.comp_pl ..)

end Map

variable {R L : Type} [CommRing R] [CommRing L]
variable {α : R →+* T.X.𝒪.Sections} {β : L →+* S.X.𝒪.Sections}

def spaceScalar (A : LogFam S) (β : L →+* S.X.𝒪.Sections) : A.space.Scalar L :=
  ⟨A.scalarSection β, DiffSh.rel_over _ β⟩

lemma Map.spaceScalar_maps (f : A.Map B u) (σ : R →+* L)
    (h : ∀ r, u.mapSec (α r) = β (σ r)) :
    (B.spaceScalar α).Maps (A.spaceScalar β) σ f.space :=
  fun r => (f.mapSec (α r)).trans (congrArg _ (h r))

section

def spaces (X : J ⥤ LogFam S) : J ⥤ DiffSpace where
  obj i := (X.obj i).space
  map f := (X.map f).space
  map_id i := by rw [X.map_id]; exact Map.space_id
  map_comp f g := by
    rw [X.map_comp]
    exact (Map.space_congr rfl).trans (Map.space_comp (X.map f) (X.map g))

def DMap.spacesMap (f : DMap X Y u) : spaces X ⟶ spaces Y where
  app i := (f.app i).space
  naturality _ _ g :=
    (Map.space_comp _ _).symm.trans
      ((Map.space_congr (f.naturality g)).trans (Map.space_comp _ _))

def spaceScalars (X : J ⥤ LogFam S) (β : L →+* S.X.𝒪.Sections) :
    DiffSpace.Scalars (spaces X) L where
  app i := (X.obj i).spaceScalar β
  natural f := (X.map f).spaceScalar_maps _ (fun _ => by rw [LogSch.id_mapSec]; rfl)

namespace DMap

lemma spacesMap_congr {f : DMap X Y u} {u' : S ⟶ T} {g : DMap X Y u'}
    (h : ∀ i, (f.app i).hom = (g.app i).hom) :
    f.spacesMap = g.spacesMap :=
  NatTrans.ext (funext fun i => Map.space_congr (h i))

@[simp] lemma spacesMap_id : (ofHom (𝟙 X)).spacesMap = 𝟙 _ :=
  NatTrans.ext (funext fun _ => Map.space_id)

lemma spacesMap_comp (f : DMap X Y u) (g : DMap Y Z v) :
    (g.comp f).spacesMap = f.spacesMap ≫ g.spacesMap :=
  NatTrans.ext (funext fun i => Map.space_comp (f.app i) (g.app i))

lemma spacesMap_whisker (f : DMap X Y u) (G : I ⥤ J) :
    (f.whisker G).spacesMap = Functor.whiskerLeft G f.spacesMap := rfl

lemma spaceScalars_maps (f : DMap X Y u) (σ : R →+* L)
    (h : ∀ r, u.mapSec (α r) = β (σ r)) :
    (spaceScalars Y α).Maps (spaceScalars X β) σ f.spacesMap :=
  fun i => (f.app i).spaceScalar_maps σ h

end DMap

/-- Relative log de Rham cochains on each log family in a diagram. -/
def DR (X : J ⥤ LogFam S) : Jᵒᵖ ⥤ Cx :=
  DiffSpace.derived.eval (spaces X)

/-- The scalar action. -/
def drScalar (X : J ⥤ LogFam S) (β : L →+* S.X.𝒪.Sections) :
    Cx.ScalarF L (DR X) :=
  DiffSpace.derived.scalars (spaceScalars X β)

namespace DMap

def dr (f : DMap X Y u) : Cx.NatX (DR Y) (DR X) :=
  DiffSpace.derived.nat f.spacesMap

end DMap
end

end OAI.NumberTheory.Transcendence.LogFam

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.RawForms
section

/-!
# Raw forms

Working directly with all families of stalk elements in differential
forms, e.g. writing a formula in terms of raw functions without
committing to open sets. Global homogeneous elements and their
identification with the complex of sections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace DiffSpace

variable (X : DiffSpace)

/-- Raw forms are arbitrary stalk assignments. -/
abbrev raw := X.cdga.raw

def rawOf : X.pl.A.Raw →+* X.raw where
  toFun a p := (X.diff.stalk p).of (a p)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun p => map_add (X.diff.stalk p).of ..
  map_mul' _ _ := funext fun p => map_mul (X.diff.stalk p).of ..

lemma rawOf_apply (a : X.pl.A.Raw) (p) :
    X.rawOf a p = (X.diff.stalk p).of (a p) := rfl

lemma rawOf_mem (a : X.pl.A.Raw) : X.rawOf a ∈ X.raw.deg 0 :=
  fun p => (X.diff.stalk p).of_mem _

lemma rawOf_global {a : X.pl.A.Raw} (ha : X.pl.A.sheets.Global a) :
    X.cdga.sheets.Global (X.rawOf a) :=
  X.diff.map_of.global ha

def rawVal (i : ℤ) : (sections.obj X).E i →+ X.raw :=
  X.cdga.rawVal i

lemma rawVal_injective (i : ℤ) : Function.Injective (X.rawVal i) :=
  X.cdga.rawVal_injective i

variable {i j : ℤ}

lemma rawVal_global (x : (sections.obj X).E i) :
    X.cdga.sheets.Global (X.rawVal i x) :=
  X.cdga.rawVal_global x

lemma rawVal_deg (x : (sections.obj X).E i) :
    X.rawVal i x ∈ X.raw.deg i :=
  X.cdga.rawVal_deg x

lemma rawVal_d (h : i + 1 = j) (x : (sections.obj X).E i) :
    X.rawVal j ((sections.obj X).d h x) = X.raw.d (X.rawVal i x) :=
  X.cdga.rawVal_d h x

lemma rawVal_smul {R : Type} [CommRing R] (s : X.Scalar R) (r : R)
    (x : (sections.obj X).E i) :
    letI := sections.scalar s
    X.rawVal i (r • x) = X.rawOf (fun p => s.val r p ()) * X.rawVal i x := rfl

lemma exists_rawVal (ω : X.raw) (hd : ω ∈ X.raw.deg i) (hg : X.cdga.sheets.Global ω) :
    ∃ x, X.rawVal i x = ω :=
  X.cdga.exists_rawVal ω hd hg

variable {X} {Y Z : DiffSpace}

def Hom.raw (f : X ⟶ Y) : Y.raw.Hom X.raw := f.forms.raw

lemma Hom.raw_apply (f : X ⟶ Y) (ω : Y.raw) (p : X.site.pt) :
    f.raw.f ω p = (f.allows p).map.f (ω (f.arrow.base p)) := rfl

lemma Hom.raw_of (f : X ⟶ Y) (a : Y.pl.A.Raw) :
    f.raw.f (Y.rawOf a) = X.rawOf (f.arrow.toMap.ring.rawMap a) :=
  funext fun p => (f.allows p).map_of _

lemma Hom.raw_global (f : X ⟶ Y) {ω : Y.raw} (h : Y.cdga.sheets.Global ω) :
    X.cdga.sheets.Global (f.raw.f ω) :=
  f.forms.raw_global h

lemma rawVal_map (f : X ⟶ Y) (x : (sections.obj Y).E i) :
    X.rawVal i ((sections.map f).f i x) = f.raw.f (Y.rawVal i x) := rfl

lemma id_raw (ω : X.raw) : (𝟙 X : X ⟶ X).raw.f ω = ω := by
  rw [Hom.raw, forms_id]
  rfl

lemma comp_raw (f : X ⟶ Y) (g : Y ⟶ Z) (ω : Z.raw) :
    (f ≫ g).raw.f ω = f.raw.f (g.raw.f ω) := by
  rw [Hom.raw, forms_comp]
  rfl

end DiffSpace

namespace LogFam

open AlgebraicGeometry DiffSpace

variable {S T U : LogSch}
variable (X : LogFam S)

/-- Raw forms. -/
abbrev raw := X.diff.cdga.raw

def rawOf : X.total.X.Raw →+* X.raw := X.space.rawOf

/-- Section complex. -/
abbrev secCx := sections.obj X.space

def rawVal (i : ℤ) : X.secCx.E i →+ X.raw := X.space.rawVal i

/-- Local regularity. -/
abbrev RawRegAt (p : X.total.X) (ω : X.raw) : Prop :=
  X.diff.cdga.sheets.RegAt p ω

abbrev RawRegOn (s : Set X.total.X) (ω : X.raw) : Prop :=
  X.diff.cdga.sheets.RegOn s ω

lemma rawOf_apply (a : X.total.X.Raw) (p) :
    X.rawOf a p = (X.diff.stalk p).of (a p) := rfl

lemma rawOf_mem (a : X.total.X.Raw) : X.rawOf a ∈ X.raw.deg 0 :=
  X.space.rawOf_mem a

lemma regAt_rawOf {p} {a : X.total.X.Raw} (h : X.total.X.RegAt p a) :
    X.RawRegAt p (X.rawOf a) :=
  X.diff.map_of.regAt (X.total.X.regAt_𝒪.mpr h)

variable {X} {Y : LogFam T} {Z : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

lemma RawRegAt.d {p : X.total.X} {ω : X.raw} (h : X.RawRegAt p ω) :
    X.RawRegAt p (X.raw.d ω) :=
  X.diff.cdga.map_d.regAt h

lemma RawRegOn.d {s : Set X.total.X} {ω : X.raw} (h : X.RawRegOn s ω) :
    X.RawRegOn s (X.raw.d ω) :=
  fun _ hp => RawRegAt.d (h hp)

def Map.raw (f : X.Map Y u) : Y.raw.Hom X.raw := f.space.raw

lemma Map.raw_apply (f : X.Map Y u) (ω : Y.raw) (p) :
    f.raw.f ω p = (f.allows p).map.f (ω (f.hom.hom p)) := rfl

lemma Map.raw_of (f : X.Map Y u) (a : Y.total.X.Raw) :
    f.raw.f (Y.rawOf a) = X.rawOf (f.hom.hom.rawMap a) :=
  f.space.raw_of a

lemma Map.regAt_raw (f : X.Map Y u) {p} {ω : Y.raw}
    (h : Y.RawRegAt (f.hom.hom p) ω) :
    X.RawRegAt p (f.raw.f ω) :=
  f.allows.map.map.regAt (Sheets.RegAt.pull f.hom.hom.base.hom h)

lemma Map.raw_id (ω : X.raw) :
    (Map.raw (𝟙 X)).f ω = ω := by
  rw [Map.raw, Map.space_id]
  exact DiffSpace.id_raw (X := X.space) ω

lemma Map.raw_comp (f : X.Map Y u) (g : Y.Map Z v) (ω : Z.raw) :
    (g.comp f).raw.f ω = f.raw.f (g.raw.f ω) := by
  rw [Map.raw, Map.space_comp]
  exact DiffSpace.comp_raw ..

lemma Map.raw_congr (f : X.Map Y u) {u' : S ⟶ T} (f' : X.Map Y u')
    (h : f.hom = f'.hom) :
    f.raw = f'.raw :=
  congrArg DiffSpace.Hom.raw (Map.space_congr h)

variable (X)
variable {i j : ℤ}

lemma rawVal_injective (i : ℤ) : Function.Injective (X.rawVal i) :=
  X.space.rawVal_injective i

lemma rawVal_deg (x : X.secCx.E i) : X.rawVal i x ∈ X.raw.deg i :=
  X.space.rawVal_deg x

lemma rawVal_reg (x : X.secCx.E i) : X.RawRegOn Set.univ (X.rawVal i x) :=
  Sheets.regOn_univ.mpr (X.space.rawVal_global x)

lemma exists_rawVal (ω : X.raw) (hd : ω ∈ X.raw.deg i) (hg : X.RawRegOn Set.univ ω) :
    ∃ x, X.rawVal i x = ω :=
  X.space.exists_rawVal ω hd (show X.diff.cdga.sheets.Global ω from Sheets.regOn_univ.mp hg)

lemma rawVal_d (h : i + 1 = j) (x : X.secCx.E i) :
    X.rawVal j (X.secCx.d h x) = X.raw.d (X.rawVal i x) :=
  X.space.rawVal_d h x

variable {X} in
lemma rawVal_map (f : X.Map Y u) (x : Y.secCx.E i) :
    X.rawVal i ((sections.map f.space).f i x) = f.raw.f (Y.rawVal i x) := rfl

lemma rawVal_smul {R : Type} [CommRing R] (β : R →+* S.X.𝒪.Sections) (r : R)
    (x : X.secCx.E i) :
    letI := sections.scalar (X.spaceScalar β)
    X.rawVal i (r • x) =
      X.rawOf (X.π.hom.rawMap (fun p => β r p ())) * X.rawVal i x := rfl

end LogFam
end OAI.NumberTheory.Transcendence

end
end
end
