import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part011Finite
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part015PrelogSh
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part055StrictBasis
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part088Scheme

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Log.AssocSh
section

/-!
# Associated log structure and strictness on sites

For a sheaf of pre-log rings we construct its associated log structure.
Apply logification stalkwise; construct sheets via the induced coaction
of the Godement comonad on the family of monoids.
For morphisms over a geometric map we define strictness, prove its
universal mapping property, and construct log pullback.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

namespace Site.G

section

variable {R : X.pt → Type*} [∀ p, CommRing (R p)]
variable (P : ∀ p, Prelog (R p))
variable {p : X.pt}

/-- The Godement comonad applied to a family of pre-log rings. -/
abbrev prelog (p : X.pt) : Prelog (G R p) where
  M := G (fun p => (P p).M) p
  α := mapMulHom (fun p => (P p).α)

lemma prelog_α (m : (prelog P p).M) :
    (prelog P p).α m = map (fun q => (P q).α) m := rfl

abbrev extractPrelog : (prelog P p).Hom (P p) extractRingHom :=
  ⟨extractMulHom, fun m => (extract_map (fun q => (P q).α) m).symm⟩

abbrev dupPrelog : (prelog P p).Hom (prelog (prelog P) p) dupRingHom :=
  ⟨dupMulHom, fun m => (dup_map (fun q => (P q).α) m).symm⟩

variable {P} {S : X.pt → Type*} [∀ q, CommRing (S q)] {Q : ∀ q, Prelog (S q)}

abbrev mapPrelog {a : ∀ q, R q →+* S q} (φ : ∀ q, (P q).Hom (Q q) (a q)) :
    (prelog P p).Hom (prelog Q p) (mapRingHom a) where
  map := mapMulHom (fun q => (φ q).map)
  comm m := by
    simp only [mapRingHom_apply, mapMulHom_apply, map_map, Prelog.Hom.comm]

variable {T : Y.pt → Type*} [∀ q, CommRing (T q)] {U : ∀ q, Prelog (T q)}

abbrev gOverPrelog (f : Geom Y X)
    {a : ∀ q, R (f q) →+* T q} (φ : ∀ q, (P (f q)).Hom (U q) (a q)) {p : Y.pt} :
    (prelog P (f p)).Hom (prelog U p) (f.gOverRingHom a) where
  map := f.gOverMulHom (fun q => (φ q).map)
  comm m := by
    simp only [mapMulHom_apply, Geom.gOverRingHom_apply, Geom.gOverMulHom_apply,
      f.map_gOver, f.gOver_map, Prelog.Hom.comm]

lemma prelog_isLog (h : ∀ q, (P q).IsLog) (p : X.pt) : (prelog P p).IsLog := by
  classical
  let l (q) (x : R q) := if hx : IsUnit x then (h q).unit hx.unit else 1
  intro u
  have hu : Pred (fun q => IsUnit (M := R q)) (u : G R p) := by
    suffices ∀ v w : G R p, v * w = 1 → Pred (fun q => IsUnit (M := R q)) v from
      this _ _ u.mul_inv
    intro v w
    induction v, w using inductionOn₂ with | _ V s t x =>
    intro e
    rw [← germ_mul, ← germ_one x, germ_eq] at e
    obtain ⟨W, y, i, he, e⟩ := e
    exact (pred_germ_iff ..).mpr ⟨W, y, i, he, fun q z =>
      (Units.mkOfMulEqOne _ _ (e q z)).isUnit⟩
  refine ⟨map l u, ?_, ?_⟩
  · beta_reduce
    rw [prelog_α, map_map]
    refine Eq.trans ?_ (map_id (u : G R p))
    rw [← pred_eq_iff]
    exact hu.mono fun q x hx => by simp [l, hx]
  · intro m hm
    rw [prelog_α] at hm
    rw [← hm, map_map]
    rw [← hm, pred_map_iff] at hu
    exact (map_id m).symm.trans ((pred_eq_iff ..).mp
      (hu.mono fun q x hx => by simp [l, hx]))

end

end Site.G

namespace Sheets

variable {R : X.pt → Type*} [∀ p, MulOneClass (R p)] (a : Sheets R) [h : a.HasMul]

def coactMulHom (p : X.pt) : R p →* G R p where
  toFun := a.coact p
  map_one' := h.one.coact p
  map_mul' := h.mul.coact p

lemma coactMulHom_apply (p : X.pt) (x : R p) :
    a.coactMulHom p x = a.coact p x := rfl

end Sheets

def RingSh.coact (A : RingSh X) (p : X.pt) : A p →+* G A p where
  __ := A.sheets.coactAddHom p
  __ := A.sheets.coactMulHom p

lemma RingSh.coact_apply (A : RingSh X) (p : X.pt) (x : A p) :
    A.coact p x = A.sheets.coact p x := rfl

variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}

lemma RingSh.Map.coact (a : RingSh.Map f A B) (p : Y.pt) (x : A (f p)) :
    B.coact p (a p x) = f.gOver (fun p => a p) (A.coact (f p) x) :=
  (f.map_pull_iff_coact ..).mp a.good p x

lemma Prelog.Hom.IsStrict.map_ext {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {P : Prelog R} {Q : Prelog S} {U : Prelog T}
    {f : R →+* S} {g g' : S →+* T} {φ : P.Hom Q f}
    (h : φ.IsStrict) (hu : U.IsLog) (ψ : Q.Hom U g) (τ : Q.Hom U g')
    (hg : ∀ x, g x = g' x) (h' : ∀ m, ψ.map (φ.map m) = τ.map (φ.map m))
    (x) : ψ.map x = τ.map x := by
  obtain rfl := RingHom.ext hg
  rw [h.ext hu h']

namespace PrelogSh

variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}

def coact (P : PrelogSh A) (p : X.pt) :
    (P.stalk p).Hom (G.prelog P.stalk p) (A.coact p) :=
  ⟨P.sheets.coactMulHom p, fun x => (P.good.coact p x).symm⟩

lemma coact_map_apply (P : PrelogSh A) (p : X.pt) (m : P.M p) :
    (P.coact p).map m = P.sheets.coact p m := rfl

lemma Map.coact (φ : P.Map Q a) (p : Y.pt) (m : P.M (f p)) :
    Q.sheets.coact p (φ.map p m) =
      f.gOver (fun p => φ.map p) (P.sheets.coact (f p) m) :=
  (f.map_pull_iff_coact ..).mp φ.good p m

section

variable (P)

def assocCoact (p : X.pt) :
    (P.stalk p).assoc.Hom (G.prelog (fun q => (P.stalk q).assoc) p) (A.coact p) := by
  let φ := (G.mapPrelog (fun q => (P.stalk q).toAssoc)).comp (P.coact p)
  exact (φ.ofEq (f' := A.coact p) (RingHom.ext fun x => G.map_id (A.coact p x))).liftAssoc
    (G.prelog_isLog (fun q => (P.stalk q).assoc_isLog) p)

lemma assocCoact_toAssoc (p : X.pt) (m : P.M p) :
    (P.assocCoact p).map ((P.stalk p).toAssoc.map m) =
      G.map (fun q => (P.stalk q).toAssoc.map) (P.sheets.coact p m) := by
  rw [assocCoact, Prelog.Hom.liftAssoc_toAssoc]; rfl

lemma assocCoact_isCoaction :
    G.IsCoaction (fun p x => (P.assocCoact p).map x) := by
  let L (p : X.pt) := (P.stalk p).assoc
  have hl (p : X.pt) : (L p).IsLog := (P.stalk p).assoc_isLog
  constructor
  · intro p x
    refine (P.stalk p).toAssoc_strict.map_ext (hl p)
      ((G.extractPrelog L).comp (P.assocCoact p)) (.id _)
      (A.sheets.extract_coact p) ?_ x
    intro m
    change G.extract ((P.assocCoact p).map _) = (P.stalk p).toAssoc.map m
    rw [assocCoact_toAssoc, G.extract_map, Sheets.extract_coact]
  · intro p x
    refine (P.stalk p).toAssoc_strict.map_ext (G.prelog_isLog (G.prelog_isLog hl) p)
      ((G.dupPrelog L).comp (P.assocCoact p))
      ((G.mapPrelog P.assocCoact).comp (P.assocCoact p))
      (A.sheets.dup_coact p) ?_ x
    intro m
    change G.dup ((P.assocCoact p).map _) =
      G.map (fun q => (P.assocCoact q).map) ((P.assocCoact p).map _)
    rw [assocCoact_toAssoc, G.dup_map, Sheets.dup_coact, G.map_map, G.map_map]
    exact congrArg (fun f => G.map f (P.sheets.coact p m))
      (funext fun q => funext fun n => (P.assocCoact_toAssoc q n).symm)

/-- Associated log structure. -/
def assoc : PrelogSh A where
  stalk p := (P.stalk p).assoc
  sheets := Sheets.ofCoalgebra _ P.assocCoact_isCoaction
  hasMul := {
    one := by
      rw [Sheets.global_iff_coact, Sheets.coact_ofCoalgebra]
      exact fun p => map_one (P.assocCoact p).map
    mul := by
      rw [Sheets.map₂_iff_coact, Sheets.coact_ofCoalgebra]
      exact fun p x y => map_mul (P.assocCoact p).map x y }
  good := by
    rw [Sheets.map_iff_coact, Sheets.coact_ofCoalgebra]
    exact fun p m => ((P.assocCoact p).comm m).symm

lemma assoc_isLog : P.assoc.IsLog := fun _ => Prelog.assoc_isLog _

def toAssoc : P.Map P.assoc (RingSh.Map.id A) where
  stalk p := (P.stalk p).toAssoc
  good := by
    erw [Geom.pull_id, Sheets.map_iff_coact]
    simp only [assoc, Sheets.coact_ofCoalgebra]
    exact P.assocCoact_toAssoc

lemma toAssoc_stalk (p : X.pt) : P.toAssoc.stalk p = (P.stalk p).toAssoc := rfl

end

namespace Map

/-- Strict on every stalk (after logification). -/
def IsStrict (φ : P.Map Q a) : Prop := ∀ p, (φ.stalk p).IsStrict

variable {φ : P.Map Q a} {ψ : Q.Map R b}

namespace IsStrict

lemma stalk' (h : φ.IsStrict) (p : Y.pt) (q : X.pt) (e : f p = q) :
    (φ.stalk' p q e).IsStrict := by subst q; exact h p

lemma id (P : PrelogSh A) : (Map.id P).IsStrict :=
  fun p => Prelog.Hom.IsStrict.id (P.stalk p)

lemma comp (k : ψ.IsStrict) (h : φ.IsStrict) : (ψ.comp φ).IsStrict :=
  fun p => (k p).comp (h (g p))

lemma of_comp (k : (ψ.comp φ).IsStrict) (h : φ.IsStrict) : ψ.IsStrict :=
  fun p => (k p).of_comp (h (g p))

lemma castBase_iff {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (ha : ∀ s, a'.rawMap s = a.rawMap s) :
    (φ.castBase a' e ha).IsStrict ↔ φ.IsStrict := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw ha; rfl

lemma castBase (h : φ.IsStrict) {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (ha : ∀ s, a'.rawMap s = a.rawMap s) : (φ.castBase a' e ha).IsStrict :=
  (castBase_iff ..).mpr h

lemma of_raw (h : φ.IsStrict) {f' : Geom Y X} {a' : RingSh.Map f' A B}
    {φ' : P.Map Q a'} (e : f = f') (ea : ∀ s, a.rawMap s = a'.rawMap s)
    (em : ∀ m, φ.rawMap m = φ'.rawMap m) : φ'.IsStrict := by
  subst f'; cases RingSh.Map.ext_raw ea; cases Map.ext_raw em
  exact h

lemma of_trivial (φ : P.Map Q a) (hq : ∀ p m, IsUnit (Q.α p m)) : φ.IsStrict :=
  fun p => .of_trivial _ (fun m => (φ.comm p m) ▸ hq p _) (hq p)

lemma ext (h : φ.IsStrict) (hr : R.IsLog) {ψ τ : Q.Map R b}
    (he : ∀ m, ψ.rawMap (φ.rawMap m) = τ.rawMap (φ.rawMap m)) :
    ψ = τ := by
  have e : ψ.comp φ = τ.comp φ := Map.ext_raw he
  exact Map.ext (funext fun p => (h (g p)).ext (hr p) fun m =>
    congrArg (fun u => Map.map u p m) e)

lemma raw_ext (h : φ.IsStrict) (hr : R.IsLog) {g' : Geom Z Y} {b' : RingSh.Map g' B C}
    (ψ : Q.Map R b) (τ : Q.Map R b')
    (e : g = g') (eb : ∀ s, b.rawMap s = b'.rawMap s)
    (he : ∀ m, ψ.rawMap (φ.rawMap m) = τ.rawMap (φ.rawMap m))
    (n : Q.Raw) : ψ.rawMap n = τ.rawMap n := by
  subst g'
  cases RingSh.Map.ext_raw eb
  rw [h.ext hr he]

/-- A would-be morphism to a sheaf log ring is regular if it is after
precomposition with a strict morphism. -/
lemma good (h : φ.IsStrict) (hr : R.IsLog)
    (τ : ∀ p, (Q.stalk (g p)).Hom (R.stalk p) (b p))
    (ht : ((f.comp g).pullSheets P.sheets).Map R.sheets
      (fun p x => (τ p).map (φ.map (g p) x))) :
    (g.pullSheets Q.sheets).Map R.sheets (fun p => (τ p).map) := by
  rw [Geom.map_pull_iff_coact] at ht ⊢
  intro p x
  refine (h (g p)).map_ext (G.prelog_isLog hr p)
    ((R.coact p).comp (τ p)) ((Site.G.gOverPrelog g τ).comp (Q.coact (g p)))
    (b.coact p) ?_ x
  intro m
  change R.sheets.coact p ((τ p).map (φ.map (g p) m)) =
    g.gOver (fun q => (τ q).map) (Q.sheets.coact (g p) (φ.map (g p) m))
  refine (ht p m).trans ?_
  erw [φ.coact, Geom.gOver_gOver]
  rfl

/-- Descent across a strict map. -/
def desc (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    (τ : P.Map R (b.comp a)) : Q.Map R b where
  stalk p := (h (g p)).desc (hr p) (b p) (τ.stalk p)
  good := h.good hr _ fun _ _ hg => (τ.good hg).congr fun p _ =>
    ((h (g p)).desc_apply (hr p) (b p) (τ.stalk p) _).symm

@[simp] lemma desc_rawMap (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    (τ : P.Map R (b.comp a)) (m : P.Raw) :
    (h.desc hr b τ).rawMap (φ.rawMap m) = τ.rawMap m :=
  funext fun p => (h (g p)).desc_apply (hr p) (b p) (τ.stalk p) _

def descOf (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    {g' : Geom Z X} {c : RingSh.Map g' A C}
    (τ : P.Map R c) (e : g' = f.comp g) (he : ∀ s, b.rawMap (a.rawMap s) = c.rawMap s) :
    Q.Map R b :=
  h.desc hr b (τ.castBase _ e he)

@[simp] lemma descOf_rawMap (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    {g' : Geom Z X} {c : RingSh.Map g' A C}
    (τ : P.Map R c) (e : g' = f.comp g) (he : ∀ s, b.rawMap (a.rawMap s) = c.rawMap s)
    (m : P.Raw) : (h.descOf hr b τ e he).rawMap (φ.rawMap m) = τ.rawMap m := by
  erw [descOf, desc_rawMap, castBase_rawMap]

end IsStrict

end Map

lemma unitsMap_strict (a : RingSh.Map f A B) : (unitsMap a).IsStrict :=
  .of_trivial _ (fun _ _ => Units.isUnit _)

lemma toAssoc_strict (P : PrelogSh A) : P.toAssoc.IsStrict :=
  fun p => (P.stalk p).toAssoc_strict

lemma pushMap_strict (P : PrelogSh A) (a : RingSh.Map f A B) :
    (P.pushMap a).IsStrict :=
  fun p => (P.stalk (f p)).pushHom_strict (a p)

abbrev Vertical (P P' : PrelogSh A) := P.Map P' (RingSh.Map.id A)

namespace Map

lemma good_id {P' : PrelogSh A} (φ : P.Vertical P') :
    P.sheets.Map P'.sheets (fun p => φ.map p) := by
  have h := φ.good
  rw [Geom.pull_id] at h
  exact h

def pre {P' : PrelogSh A} (φ : P.Map Q a) (u : P'.Vertical P) : P'.Map Q a where
  stalk p := (φ.stalk p).comp (u.stalk (f p))
  good := φ.good.comp (f.pull_map u.good_id)

def post {Q' : PrelogSh B} (φ : P.Map Q a) (v : Q.Vertical Q') : P.Map Q' a where
  stalk p := (v.stalk p).comp (φ.stalk p)
  good := v.good_id.comp φ.good

@[simp] lemma pre_rawMap_apply {P' : PrelogSh A} (φ : P.Map Q a) (u : P'.Vertical P)
    (m : P'.Raw) :
    (φ.pre u).rawMap m = φ.rawMap (u.rawMap m) := rfl

@[simp] lemma post_rawMap_apply {Q' : PrelogSh B} (φ : P.Map Q a) (v : Q.Vertical Q')
    (m : P.Raw) :
    (φ.post v).rawMap m = v.rawMap (φ.rawMap m) := rfl

def liftAssoc (φ : P.Map Q a) (hq : Q.IsLog) : P.assoc.Map Q a where
  stalk p := (φ.stalk p).liftAssoc (hq p)
  good := P.toAssoc_strict.good hq _ (by
    rw [Geom.pull_comp, Geom.pull_id]
    exact fun _ _ hg => (φ.good hg).congr fun p _ =>
      ((φ.stalk p).liftAssoc_toAssoc (hq p) _).symm)

lemma liftAssoc_stalk (φ : P.Map Q a) (hq : Q.IsLog) (p : Y.pt) :
    (φ.liftAssoc hq).stalk p = (φ.stalk p).liftAssoc (hq p) := rfl

@[simp] lemma liftAssoc_rawMap (φ : P.Map Q a) (hq : Q.IsLog) (m : P.Raw) :
    (φ.liftAssoc hq).rawMap (P.toAssoc.rawMap m) = φ.rawMap m :=
  funext fun p => (φ.stalk p).liftAssoc_toAssoc _ _

def assoc (φ : P.Map Q a) : P.assoc.Map Q.assoc a :=
  (φ.post Q.toAssoc).liftAssoc Q.assoc_isLog

lemma assoc_stalk (φ : P.Map Q a) (p : Y.pt) :
    φ.assoc.stalk p = (φ.stalk p).assoc := rfl

@[simp] lemma assoc_rawMap (φ : P.Map Q a) (m : P.Raw) :
    φ.assoc.rawMap (P.toAssoc.rawMap m) = Q.toAssoc.rawMap (φ.rawMap m) :=
  liftAssoc_rawMap ..

@[simp] lemma assoc_id (P : PrelogSh A) : (id P).assoc = id P.assoc :=
  Map.ext (funext fun p => Prelog.Hom.assoc_id (P.stalk p))

lemma assoc_comp (ψ : Q.Map R b) (φ : P.Map Q a) :
    (ψ.comp φ).assoc = ψ.assoc.comp φ.assoc :=
  Map.ext (funext fun _ => Prelog.Hom.assoc_comp ..)

end Map

/-- Log pullback (even from pre-log structures). -/
def pull (P : PrelogSh A) (a : RingSh.Map f A B) : PrelogSh B :=
  (P.push a).assoc

lemma pull_isLog (P : PrelogSh A) (a : RingSh.Map f A B) : (P.pull a).IsLog :=
  (P.push a).assoc_isLog

def pullMap (P : PrelogSh A) (a : RingSh.Map f A B) : P.Map (P.pull a) a :=
  (P.pushMap a).post (P.push a).toAssoc

lemma pullMap_strict (P : PrelogSh A) (a : RingSh.Map f A B) :
    (P.pullMap a).IsStrict :=
  fun p => ((P.push a).toAssoc_strict p).comp (P.pushMap_strict a p)

lemma pullMap_map (P : PrelogSh A) (a : RingSh.Map f A B) (p : Y.pt) :
    (P.pullMap a).map p = ((P.stalk (f p)).push (a p)).toAssoc.map := rfl

def Map.liftPull (φ : P.Map Q a) (hq : Q.IsLog) : (P.pull a).Vertical Q :=
  φ.push.liftAssoc hq

@[simp] lemma Map.liftPull_rawMap (φ : P.Map Q a) (hq : Q.IsLog) (m : P.Raw) :
    (φ.liftPull hq).rawMap ((P.pullMap a).rawMap m) = φ.rawMap m :=
  liftAssoc_rawMap φ.push hq ((P.pushMap a).rawMap m)

lemma Map.strict_iff (φ : P.Map Q a) (hq : Q.IsLog) :
    φ.IsStrict ↔ ∀ p, Function.Bijective ((φ.liftPull hq).map p) :=
  forall_congr' fun p => Prelog.Hom.IsStrict.iff_lift_bijective (hq p)

end PrelogSh

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.LogSch
section

/-!
# Log schemes

`LogSch` bundles a small scheme with a Zariski log structure, no further
hypotheses. We give the category, log pullback (`LogSch.pull`) and its
cartesian property, as well as trivial and divisorial examples.

`LogFam S` is the category of log schemes over S. `A.Map B u` are morphisms
over varying base, `DMap` for diagrams thereof.

Morphisms `f` have fields `f.hom`, `f.log`. Use `f.rawMap` on discontinuous
monoid sections and `f.hom.rawMap` on discontinuous ring sections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Filter Topology

namespace PrelogSh

section Top

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : RingSh (TopSite X)} {B : RingSh (TopSite Y)}
variable {P : PrelogSh A} {Q : PrelogSh B}
variable {f : C(Y, X)} {a : RingSh.Map (TopSite.map f) A B}

abbrev RegAt (P : PrelogSh A) := P.sheets.RegAt
abbrev RegOn (P : PrelogSh A) := P.sheets.RegOn

lemma raw_regAt {x : X} {m : P.Raw} (h : P.RegAt x m) : A.RegAt x (P.raw m) :=
  P.good.regAt h

lemma raw_regOn {W : Set X} {m : P.Raw} (h : P.RegOn W m) : A.RegOn W (P.raw m) :=
  P.good.regOn h

lemma Map.regAt (φ : P.Map Q a) {y : Y} {m : P.Raw} (h : P.RegAt (f y) m) :
    Q.RegAt y (φ.rawMap m) :=
  φ.good.regAt (h.pull f)

lemma Map.regOn (φ : P.Map Q a) {W : Set X} {m : P.Raw} (h : P.RegOn W m) :
    Q.RegOn (f ⁻¹' W) (φ.rawMap m) :=
  fun _ hx => φ.regAt (h hx)

lemma Injective.regAt_iff (h : P.Injective) {x : X} {m : P.Raw} :
    P.RegAt x m ↔ A.RegAt x (P.raw m) :=
  ⟨raw_regAt, P.good.reflect_regAt (Eventually.of_forall h)⟩

lemma exists_regAt (P : PrelogSh A) {x : X} (m : P.M x) :
    ∃ s, P.RegAt x s ∧ s x = m :=
  P.sheets.exists_regAt m

lemma isOpenSub_of_eventually {S : ∀ x, Submonoid (A x)}
    (h : ∀ x s, A.RegAt x s → s x ∈ S x → ∀ᶠ y in 𝓝 x, s y ∈ S y) :
    IsOpenSub S := by
  intro x a ha
  obtain ⟨s, hs, rfl⟩ := A.sheets.exists_regAt a
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (hs.eventually.and (h x s hs ha))
  let V : TopologicalSpace.Opens X := ⟨U, ho⟩
  have hreg : A.RegOn V s := fun _ hy => (hu hy).1
  exact ⟨V, ⟨hx⟩, _, hreg.good, rfl, fun _ hy => (hu hy.down).2⟩

end Top

section Scheme

variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {g : Z ⟶ Y}
variable {P : PrelogSh X.𝒪} {Q : PrelogSh Y.𝒪} {R : PrelogSh Z.𝒪}

def Map.schemeComp (ψ : Q.Map R g.map𝒪) (φ : P.Map Q f.map𝒪) :
    P.Map R (g ≫ f).map𝒪 where
  stalk z := ((ψ.stalk z).comp (φ.stalk (g z))).ofEq (g.comp_mapOs f z).symm
  good := Sheets.map_pull_iff.mpr fun _ _ h => ψ.regAt (φ.regAt h)

def Map.schemeId (P : PrelogSh X.𝒪) : P.Map P (𝟙 X : X ⟶ X).map𝒪 where
  stalk x := (Prelog.Hom.id (P.stalk x)).ofEq (Scheme.Hom.id_mapOs x).symm
  good := Sheets.map_pull_iff.mpr fun _ _ h => h

@[simp] lemma Map.schemeComp_rawMap_apply (ψ : Q.Map R g.map𝒪) (φ : P.Map Q f.map𝒪)
    (m : P.Raw) :
    (ψ.schemeComp φ).rawMap m = ψ.rawMap (φ.rawMap m) := rfl

@[simp] lemma Map.schemeId_rawMap : (Map.schemeId P).rawMap = MonoidHom.id _ := rfl

end Scheme

end PrelogSh

/-- A scheme equipped with a Zariski log structure. -/
structure LogSch where
  X : Scheme.{0}
  log : PrelogSh.{0,0,0} X.𝒪
  isLog : log.IsLog

namespace LogSch

structure Hom (S T : LogSch) where
  hom : S.X ⟶ T.X
  log : T.log.Map S.log hom.map𝒪

instance : Quiver LogSch := ⟨Hom⟩

variable {S T U : LogSch}

abbrev PL (S : LogSch) := S.log.bundle
abbrev M (S : LogSch) := S.log.M
abbrev α (S : LogSch) := S.log.α

abbrev site (S : LogSch) := TopSite S.X

abbrev Hom.geom (f : S ⟶ T) : Geom S.site T.site := TopSite.map f.hom.cts

abbrev Hom.pl (f : S ⟶ T) : T.PL.Map S.PL f.geom := f.log.bundle

def Hom.rawMap (f : S ⟶ T) : T.log.Raw →* S.log.Raw := f.log.rawMap

abbrev Hom.map (f : S ⟶ T) (x : S.X) : T.M (f.hom x) →* S.M x :=
  f.log.map x

lemma Hom.rawMap_apply (f : S ⟶ T) (m : T.log.Raw) (x : S.X) :
    f.rawMap m x = f.map x (m (f.hom x)) := rfl

lemma Hom.ext {f g : S ⟶ T} (h : f.hom = g.hom)
    (h' : ∀ m, f.rawMap m = g.rawMap m) : f = g := by
  rcases f with ⟨f, φ⟩; rcases g with ⟨g, ψ⟩
  cases h
  cases PrelogSh.Map.ext_raw (φ := φ) (φ' := ψ) h'
  rfl

instance : LargeCategory LogSch where
  id _ := ⟨𝟙 _, .schemeId _⟩
  comp f g := ⟨f.hom ≫ g.hom, f.log.schemeComp g.log⟩
  id_comp _ := Hom.ext (Category.id_comp _) (fun _ => rfl)
  comp_id _ := Hom.ext (Category.comp_id _) (fun _ => rfl)
  assoc _ _ _ := Hom.ext (Category.assoc ..) (fun _ => rfl)

@[simp] lemma id_hom : (𝟙 S : S ⟶ S).hom = 𝟙 S.X := rfl
@[simp] lemma comp_hom (f : S ⟶ T) (g : T ⟶ U) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[simp] lemma id_rawMap : (𝟙 S : S ⟶ S).rawMap = MonoidHom.id _ := rfl
@[simp] lemma comp_rawMap (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).rawMap = f.rawMap.comp g.rawMap := rfl

@[simp] lemma id_geom : (𝟙 S : S ⟶ S).geom = Geom.id _ := TopSite.map_id
@[simp] lemma comp_geom (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).geom = g.geom.comp f.geom := TopSite.map_comp g.hom.cts f.hom.cts

def forget : LogSch ⥤ Scheme where
  obj S := S.X
  map f := f.hom

namespace Hom

@[simp] lemma comm_raw (f : S ⟶ T) (m : T.log.Raw) :
    S.log.raw (f.rawMap m) = f.hom.rawMap (T.log.raw m) := f.log.comm_raw m

lemma ext_of_inj (h : S.log.Injective) {f g : S ⟶ T} (e : f.hom = g.hom) : f = g :=
  Hom.ext e (fun _ => h.raw (by rw [comm_raw, comm_raw, e]))

def IsStrict (f : S ⟶ T) : Prop := f.log.IsStrict

namespace IsStrict

variable {f : S ⟶ T} {g : T ⟶ U}

lemma id (S : LogSch) : (𝟙 S : S ⟶ S).IsStrict :=
  fun x => (Prelog.Hom.IsStrict.id _).ofEq (Scheme.Hom.id_mapOs x).symm

lemma comp (hf : f.IsStrict) (hg : g.IsStrict) : (f ≫ g).IsStrict :=
  fun x => ((hf x).comp (hg (f.hom x))).ofEq (f.hom.comp_mapOs g.hom x).symm

lemma of_comp (h : (f ≫ g).IsStrict) (hg : g.IsStrict) : f.IsStrict :=
  fun x => Prelog.Hom.IsStrict.of_comp ((h x).ofEq (f.hom.comp_mapOs g.hom x)) (hg _)

lemma cartesian (hg : g.IsStrict) {f f' : S ⟶ T}
    (e : f.hom = f'.hom) (h : f ≫ g = f' ≫ g) : f = f' :=
  Hom.ext e <| PrelogSh.Map.IsStrict.raw_ext hg S.isLog f.log f'.log
    (by rw [e]) (by rw [e]; intros; rfl)
    (fun m => congrArg (fun k : S ⟶ U => k.rawMap m) h)

/-- Unique lift along a strict morphism. -/
def lift (hg : g.IsStrict) (u : S ⟶ U) (i : S.X ⟶ T.X) (hi : i ≫ g.hom = u.hom) :
    S ⟶ T :=
  ⟨i, PrelogSh.Map.IsStrict.descOf hg S.isLog i.map𝒪 u.log
    (by rw [← hi]; exact TopSite.map_comp g.hom.cts i.cts)
    (by intro; rw [← hi, Scheme.Hom.map𝒪_comp]; rfl)⟩

@[simp] lemma lift_hom (hg : g.IsStrict) (u : S ⟶ U) (i : S.X ⟶ T.X) (hi) :
    (hg.lift u i hi).hom = i := rfl

lemma lift_comp (hg : g.IsStrict) (u : S ⟶ U) (i : S.X ⟶ T.X) (hi) :
    hg.lift u i hi ≫ g = u := by
  refine Hom.ext hi ?_
  exact PrelogSh.Map.IsStrict.descOf_rawMap hg S.isLog i.map𝒪 u.log _ _

lemma lift_strict (hg : g.IsStrict) {u : S ⟶ U} (hu : u.IsStrict)
    (i : S.X ⟶ T.X) (hi) : (hg.lift u i hi).IsStrict :=
  of_comp (by rw [lift_comp]; exact hu) hg

lemma mono (hg : g.IsStrict) [Mono g.hom] : Mono g :=
  ⟨fun _ _ h => hg.cartesian ((cancel_mono g.hom).mp (congrArg hom h)) h⟩

lemma isIso (hg : g.IsStrict) [IsIso g.hom] : IsIso g := by
  let := hg.mono
  let j := hg.lift (𝟙 U) (inv g.hom) (by simp)
  have e : j ≫ g = 𝟙 U := hg.lift_comp ..
  exact ⟨j, by rw [← cancel_mono g, Category.assoc, e]; simp, e⟩

lemma isPullback (hg : g.IsStrict) {r : S ⟶ U} {D : LogSch}
    {i : D ⟶ S} {j : D ⟶ T} (hi : i.IsStrict)
    (w : i ≫ r = j ≫ g) (sq : IsPullback i.hom j.hom r.hom g.hom) :
    IsPullback i j r g := by
  refine IsPullback.mk' w (fun _ _ _ e e' =>
    hi.cartesian (sq.hom_ext (congrArg hom e) (congrArg hom e')) e) ?_
  intro V a b hab
  obtain ⟨k, e, e'⟩ := sq.exists_lift a.hom b.hom (congrArg hom hab)
  refine ⟨hi.lift a k e, hi.lift_comp .., hg.cartesian e' ?_⟩
  rw [Category.assoc, ← w, ← Category.assoc, hi.lift_comp, hab]

end IsStrict

end Hom

variable {X Y Z : Scheme.{0}}

/-- Pullback of a log structure. -/
def pull (T : LogSch) (i : X ⟶ T.X) : LogSch where
  X := X
  log := T.log.pull i.map𝒪
  isLog := T.log.pull_isLog _

def pullMap (T : LogSch) (i : X ⟶ T.X) : T.pull i ⟶ T :=
  ⟨i, T.log.pullMap i.map𝒪⟩

@[simp] lemma pullMap_hom (T : LogSch) (i : X ⟶ T.X) : (T.pullMap i).hom = i := rfl

lemma pullMap_strict (T : LogSch) (i : X ⟶ T.X) : (T.pullMap i).IsStrict :=
  T.log.pullMap_strict _

def units (X : Scheme.{0}) : LogSch :=
  ⟨X, .units _, PrelogSh.units_isLog _⟩

lemma units_injective (X : Scheme.{0}) : (units X).log.Injective :=
  PrelogSh.units_injective _

def unitsMap (f : X ⟶ Y) : units X ⟶ units Y :=
  ⟨f, PrelogSh.unitsMap f.map𝒪⟩

@[simp] lemma unitsMap_hom (f : X ⟶ Y) : (unitsMap f).hom = f := rfl

lemma unitsMap_strict (f : X ⟶ Y) : (unitsMap f).IsStrict :=
  PrelogSh.unitsMap_strict f.map𝒪

def toUnits (S : LogSch) (f : S.X ⟶ X) : S ⟶ units X :=
  ⟨f, PrelogSh.fromUnits S.isLog _⟩

@[simp] lemma toUnits_hom (S : LogSch) (f : S.X ⟶ X) : (S.toUnits f).hom = f := rfl

lemma toUnits_ext {f g : S ⟶ units X} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨f, φ⟩; rcases g with ⟨g, ψ⟩
  cases h
  cases S.isLog.unique_units φ ψ
  rfl

@[simp] lemma unitsMap_id (X : Scheme.{0}) : unitsMap (𝟙 X) = 𝟙 _ :=
  toUnits_ext rfl

lemma unitsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    unitsMap (f ≫ g) = unitsMap f ≫ unitsMap g :=
  toUnits_ext rfl

def unitsFunctor : Scheme ⥤ LogSch where
  obj := units
  map := unitsMap
  map_id := unitsMap_id
  map_comp := unitsMap_comp

/-- Triviality at a point. -/
def TrivialAt (S : LogSch) (x : S.X) : Prop := ∀ m, IsUnit (S.α x m)

lemma trivialAt_units (X : Scheme.{0}) (x : X) : (units X).TrivialAt x :=
  fun m => Units.isUnit (m : (X.𝒪 x)ˣ)

lemma Hom.trivialAt (f : S ⟶ T) {x : S.X} (h : S.TrivialAt x) :
    T.TrivialAt (f.hom x) := by
  intro m
  have hn := h (f.map x m)
  have e : S.α x (f.map x m) = f.hom.mapOs x (T.α (f.hom x) m) := f.log.comm x m
  rw [e] at hn
  exact (isUnit_map_iff (f.hom.mapOs x) _).mp hn

lemma Hom.IsStrict.trivialAt_iff {f : S ⟶ T} (hf : f.IsStrict) (x : S.X) :
    S.TrivialAt x ↔ T.TrivialAt (f.hom x) := by
  refine ⟨f.trivialAt, fun h m => ?_⟩
  obtain ⟨n, u, rfl⟩ := (hf x).surj (S.isLog x) m
  rw [map_mul, Prelog.IsLog.α_unit, Prelog.Hom.comm]
  exact ((h n).map _).mul u.isUnit

lemma Hom.IsStrict.of_trivial (f : S ⟶ T) (h : ∀ x, S.TrivialAt x) :
    f.IsStrict :=
  PrelogSh.Map.IsStrict.of_trivial f.log h

lemma strict_from_units (f : units X ⟶ T) : f.IsStrict :=
  .of_trivial f (trivialAt_units X)

/-- Map landing in the trivial locus. -/
def fromUnits (T : LogSch) (f : X ⟶ T.X) (h : ∀ x, T.TrivialAt (f x)) : units X ⟶ T :=
  ⟨f, PrelogSh.Map.ofInj f.map𝒪 (fun x m => ((h x m).map (f.map𝒪 x)).unit)
    (fun x m => ((h x m).map (f.map𝒪 x)).unit_spec) (units_injective X)⟩

@[simp] lemma fromUnits_hom (T : LogSch) (f : X ⟶ T.X) (h) : (T.fromUnits f h).hom = f := rfl

lemma fromUnits_ext {f g : units X ⟶ T} (h : f.hom = g.hom) : f = g :=
  Hom.ext_of_inj (units_injective X) h

section Divisorial

variable (X)

/-- The divisorial submonoid: germs invertible over a prescribed set. -/
def divisorialSub (U : Set X) (x : X) : Submonoid (X.Os x) where
  carrier := {a | ∃ s, X.RegAt x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (s y)}
  one_mem' := ⟨1, X.regAt_one x, rfl, Eventually.of_forall fun _ _ => isUnit_one⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl, es⟩ ⟨t, ht, rfl, et⟩
    refine ⟨s * t, hs.mul ht, rfl, ?_⟩
    filter_upwards [es, et] with _ h h' hy using (h hy).mul (h' hy)

lemma mem_divisorialSub (U : Set X) {x : X} {s : X.Raw} (hs : X.RegAt x s) :
    s x ∈ divisorialSub X U x ↔ ∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (s y) := by
  refine ⟨?_, fun h => ⟨s, hs, rfl, h⟩⟩
  rintro ⟨t, ht, e, h⟩
  filter_upwards [ht.eventuallyEq hs e, h] with y ey hy
  rwa [← ey]

lemma mem_divisorialSub_of_isUnit (U : Set X) {x : X} {a : X.Os x} (ha : IsUnit a) :
    a ∈ divisorialSub X U x := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact ⟨s, hs, rfl, (hs.eventually_isUnit ha).mono fun _ h _ => h⟩

lemma divisorialSub_open (U : Set X) :
    PrelogSh.IsOpenSub (A := X.𝒪) (divisorialSub X U) := by
  refine PrelogSh.isOpenSub_of_eventually fun x s hs h => ?_
  have hs' := X.regAt_𝒪.mp hs
  have hu := (mem_divisorialSub X U hs').mp h
  filter_upwards [hs'.eventually, hu.eventually_nhds] with y hy h
  exact ⟨s, hy, rfl, h⟩

/-- Log structure of functions invertible over `U`. -/
def divisorial (U : Set X) : LogSch where
  X := X
  log := .submonoid _ (divisorialSub_open X U)
  isLog := PrelogSh.submonoid_isLog _ _
    (fun _ u => mem_divisorialSub_of_isUnit X U u.isUnit)

lemma divisorial_injective (U : Set X) : (divisorial X U).log.Injective :=
  PrelogSh.submonoid_injective _ (divisorialSub_open X U)

lemma trivialAt_divisorial {U : Set X} {x : X} (hx : x ∈ U) :
    (divisorial X U).TrivialAt x := by
  rintro ⟨a, s, hs, rfl, h⟩
  exact h.self_of_nhds hx

variable {X} {U : Set X} {V : Set Y} {W : Set Z}

/-- A scheme map sending `U` into the trivial locus lifts (uniquely) to a
morphism from the divisorial log structure. -/
def fromDivisorial (T : LogSch) (f : X ⟶ T.X)
    (h : ∀ x ∈ U, T.TrivialAt (f x)) : divisorial X U ⟶ T where
  hom := f
  log := PrelogSh.Map.ofInj _ (fun x m => ⟨f.mapOs x (T.α (f x) m), by
      obtain ⟨s, hs, rfl⟩ := T.log.exists_regAt m
      refine ⟨f.rawMap (T.log.raw s),
        (T.X.regAt_𝒪.mp (PrelogSh.raw_regAt hs)).map f x, rfl, ?_⟩
      exact Eventually.of_forall fun y hy => (h y hy (s (f y))).map (f.mapOs y)⟩)
    (fun _ _ => rfl) (divisorial_injective X U)

@[simp] lemma fromDivisorial_hom (T : LogSch) (f : X ⟶ T.X) (h : ∀ x ∈ U, T.TrivialAt (f x)) :
    (T.fromDivisorial f h).hom = f := rfl

lemma fromDivisorial_ext {f g : divisorial X U ⟶ T} (h : f.hom = g.hom) : f = g :=
  Hom.ext_of_inj (divisorial_injective X U) h

def divisorialMap (f : X ⟶ Y) (h : Set.MapsTo f U V) :
    divisorial X U ⟶ divisorial Y V :=
  fromDivisorial _ f (fun _ hx => trivialAt_divisorial Y (h hx))

@[simp] lemma divisorialMap_hom (f : X ⟶ Y) (h : Set.MapsTo f U V) :
    (divisorialMap f h).hom = f := rfl

@[simp] lemma divisorialMap_id (h : Set.MapsTo (𝟙 X : X ⟶ X) U U) :
    divisorialMap _ h = 𝟙 _ :=
  fromDivisorial_ext rfl

lemma divisorialMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (h : Set.MapsTo f U V)
    (k : Set.MapsTo g V W) :
    divisorialMap (f ≫ g) (U := U) (V := W) (fun _ hx => k (h hx)) =
      divisorialMap f h ≫ divisorialMap g k :=
  fromDivisorial_ext rfl

end Divisorial

end LogSch

/-- A log scheme over a fixed log base.

Lightweight version of `Over`, with cross-base morphisms `Map` over
a specified base morphism. The actual Hom type is the special case
`Map ... (𝟙 _)`. -/
structure LogFam (S : LogSch) where
  total : LogSch
  π : total ⟶ S

namespace LogFam

variable {S T U : LogSch}

abbrev X (A : LogFam S) := A.total.X
abbrev log (A : LogFam S) := A.total.log
abbrev site (A : LogFam S) := A.total.site

structure Map (A : LogFam S) (B : LogFam T) (u : S ⟶ T) where
  hom : A.total ⟶ B.total
  w : hom ≫ B.π = A.π ≫ u

variable {A A' : LogFam S} {B B' : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}
lemma Map.ext {f g : A.Map B u} (e : f.hom = g.hom) : f = g := by
  cases f; cases g; congr
lemma Map.w_hom (f : A.Map B u) :
    f.hom.hom ≫ B.π.hom = A.π.hom ≫ u.hom :=
  congrArg LogSch.Hom.hom f.w

def Map.comp (g : B.Map C v) (f : A.Map B u) : A.Map C (u ≫ v) :=
  ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.w, ← Category.assoc, f.w, Category.assoc]⟩

@[simp] lemma Map.comp_hom (g : B.Map C v) (f : A.Map B u) :
    (g.comp f).hom = f.hom ≫ g.hom := rfl

def Map.castBase (f : A.Map B u) {u' : S ⟶ T} (e : u = u') : A.Map B u' :=
  ⟨f.hom, e ▸ f.w⟩

@[simp] lemma Map.castBase_hom (f : A.Map B u) {u' : S ⟶ T} (e : u = u') :
    (f.castBase e).hom = f.hom := rfl

instance : LargeCategory (LogFam S) where
  Hom A B := A.Map B (𝟙 _)
  id _ := ⟨𝟙 _, by simp⟩
  comp f g := (g.comp f).castBase (Category.id_comp _)
  id_comp _ := Map.ext (Category.id_comp _)
  comp_id _ := Map.ext (Category.comp_id _)
  assoc _ _ _ := Map.ext (Category.assoc ..)

lemma hom_ext {f g : A ⟶ A'} (e : f.hom = g.hom) : f = g := Map.ext e

@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = 𝟙 _ := rfl
@[simp] lemma comp_hom {A'' : LogFam S} (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

def homMk (f : A.total ⟶ A'.total) (h : f ≫ A'.π = A.π) : A ⟶ A' :=
  ⟨f, h.trans (Category.comp_id _).symm⟩

@[simp] lemma homMk_hom (f : A.total ⟶ A'.total) (h) :
    (homMk f h).hom = f := rfl

lemma Map.over (f : A ⟶ A') :
    f.hom ≫ A'.π = A.π := f.w.trans (Category.comp_id _)

def Map.pre (f : A.Map B u) (g : A' ⟶ A) : A'.Map B u :=
  (f.comp g).castBase (Category.id_comp _)

def Map.post (f : A.Map B u) (g : B ⟶ B') : A.Map B' u :=
  (Map.comp g f).castBase (Category.comp_id _)

@[simp] lemma Map.pre_hom (f : A.Map B u) (g : A' ⟶ A) :
    (f.pre g).hom = g.hom ≫ f.hom := rfl

@[simp] lemma Map.post_hom (f : A.Map B u) (g : B ⟶ B') :
    (f.post g).hom = f.hom ≫ g.hom := rfl

def forget (S : LogSch) : LogFam S ⥤ LogSch where
  obj := total
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget S).Faithful := ⟨fun e => hom_ext e⟩

def toOver (S : LogSch) : LogFam S ⥤ Over S where
  obj A := Over.mk A.π
  map f := Over.homMk f.hom f.over
  map_id _ := rfl
  map_comp _ _ := rfl

def fromOver (S : LogSch) : Over S ⥤ LogFam S where
  obj A := ⟨A.left, A.hom⟩
  map f := homMk f.left (Over.w f)
  map_id _ := rfl
  map_comp _ _ := rfl

def overEquiv (S : LogSch) : LogFam S ≌ Over S where
  functor := toOver S
  inverse := fromOver S
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp A := Category.id_comp (𝟙 ((toOver S).obj A))

def post (u : S ⟶ T) : LogFam S ⥤ LogFam T where
  obj A := ⟨A.total, A.π ≫ u⟩
  map f := homMk f.hom (by rw [← Category.assoc, Map.over])
  map_id _ := rfl
  map_comp _ _ := rfl

def postMap (A : LogFam S) (u : S ⟶ T) : A.Map ((post u).obj A) u :=
  ⟨𝟙 _, Category.id_comp _⟩

@[simp] lemma postMap_hom (A : LogFam S) (u : S ⟶ T) :
    (A.postMap u).hom = 𝟙 A.total := rfl

def self (S : LogSch) : LogFam S := ⟨S, 𝟙 S⟩

namespace Map

/-- Strict boundary-compatible base change. -/
structure IsBC (f : A.Map B u) : Prop where
  strict : f.hom.IsStrict
  base : u.IsStrict
  sq : IsPullback f.hom.hom A.π.hom B.π.hom u.hom

variable {f : A.Map B u}

lemma IsBC.isPullback (h : f.IsBC) :
    IsPullback f.hom A.π B.π u :=
  h.base.isPullback h.strict f.w h.sq

lemma IsBC.id (A : LogFam S) : IsBC (𝟙 A) :=
  ⟨LogSch.Hom.IsStrict.id _, .id _, IsPullback.of_id_fst⟩

lemma IsBC.comp {g : B.Map C v} (hg : g.IsBC) (hf : f.IsBC) : (g.comp f).IsBC :=
  ⟨hf.strict.comp hg.strict, hf.base.comp hg.base, hf.sq.paste_horiz hg.sq⟩

variable {t : U ⟶ T}

def IsBC.lift (h : f.IsBC) (g : C.Map B t) (w : U ⟶ S) (e : w ≫ u = t) : C.Map A w :=
  ⟨h.isPullback.lift g.hom (C.π ≫ w) (by rw [g.w, Category.assoc, e]),
    h.isPullback.lift_snd ..⟩

lemma IsBC.lift_hom (h : f.IsBC) (g : C.Map B t) (w : U ⟶ S) (e : w ≫ u = t) :
    (h.lift g w e).hom ≫ f.hom = g.hom :=
  h.isPullback.lift_fst ..

def IsBC.liftHom (h : f.IsBC) (g : A'.Map B u) : A' ⟶ A :=
  h.lift g (𝟙 S) (Category.id_comp _)

lemma IsBC.liftHom_hom (h : f.IsBC) (g : A'.Map B u) :
    (h.liftHom g).hom ≫ f.hom = g.hom :=
  h.lift_hom ..

lemma IsBC.ext (h : f.IsBC) {w : U ⟶ S} {i j : C.Map A w}
    (e : i.hom ≫ f.hom = j.hom ≫ f.hom) : i = j :=
  Map.ext (h.isPullback.hom_ext e (i.w.trans j.w.symm))

end Map

section Pull

variable (B : LogFam T) (hu : u.IsStrict) {Y : Scheme.{0}} (i : Y ⟶ B.X) (j : Y ⟶ S.X)
variable (w : i ≫ B.π.hom = j ≫ u.hom)

/-- Form the strict pullback family over a given scheme square. -/
def pull : LogFam S where
  total := B.total.pull i
  π := hu.lift (B.total.pullMap i ≫ B.π) j w.symm

@[simp] lemma pull_π_hom : (B.pull hu i j w).π.hom = j := rfl

def pullMap : (B.pull hu i j w).Map B u :=
  ⟨B.total.pullMap i, (hu.lift_comp (B.total.pullMap i ≫ B.π) j w.symm).symm⟩

@[simp] lemma pullMap_hom : (B.pullMap hu i j w).hom = B.total.pullMap i := rfl

lemma pullMap_isBC (sq : IsPullback i j B.π.hom u.hom) :
    (B.pullMap hu i j sq.w).IsBC :=
  ⟨B.total.pullMap_strict i, hu, sq⟩

end Pull

section BaseChange

-- Clients dependency pullbacks of schemes.
open Limits

variable [HasPullbacks Scheme.{0}]

/-- Base change along a strict morphism. -/
def baseChange (B : LogFam T) (hu : u.IsStrict) : LogFam S :=
  B.pull hu (pullback.fst _ _) (pullback.snd _ _) pullback.condition

def cart (B : LogFam T) (hu : u.IsStrict) : (B.baseChange hu).Map B u :=
  B.pullMap hu _ _ _

lemma cart_isBC (B : LogFam T) (hu : u.IsStrict) : (B.cart hu).IsBC :=
  B.pullMap_isBC hu _ _ (.of_hasPullback ..)

def Map.baseChange (f : B ⟶ B') (hu : u.IsStrict) :
    B.baseChange hu ⟶ B'.baseChange hu :=
  (B'.cart_isBC hu).liftHom ((B.cart hu).post f)

lemma Map.baseChange_cart (f : B ⟶ B') (hu : u.IsStrict) :
    (f.baseChange hu).hom ≫ (B'.cart hu).hom = (B.cart hu).hom ≫ f.hom :=
  (B'.cart_isBC hu).liftHom_hom _

def baseChangeFunctor (hu : u.IsStrict) : LogFam T ⥤ LogFam S where
  obj B := B.baseChange hu
  map f := f.baseChange hu
  map_id B := (B.cart_isBC hu).ext (by simp [Map.baseChange_cart])
  map_comp {B B' B''} f g := (B''.cart_isBC hu).ext (by simp [Map.baseChange_cart, ← Category.assoc]; rw [Category.assoc (Map.baseChange f hu).hom, Map.baseChange_cart, ← Category.assoc, Map.baseChange_cart])

end BaseChange

section Diagram

variable {J I : Type*} [Category* J] [Category* I]

/-- Natural family morphism over a map of bases. -/

structure DMap (F : J ⥤ LogFam S) (G : J ⥤ LogFam T) (u : S ⟶ T) where
  app (i : J) : (F.obj i).Map (G.obj i) u
  naturality {i j : J} (a : i ⟶ j) :
    (F.map a).hom ≫ (app j).hom = (app i).hom ≫ (G.map a).hom

namespace DMap

variable {F F' : J ⥤ LogFam S} {G : J ⥤ LogFam T} {H : J ⥤ LogFam U}

def total (f : DMap F G u) : F ⋙ forget S ⟶ G ⋙ forget T where
  app i := (f.app i).hom
  naturality _ _ a := f.naturality a

def ofHom (f : F ⟶ F') : DMap F F' (𝟙 S) where
  app := f.app
  naturality a := congrArg Map.hom (f.naturality a)

def toHom (f : DMap F F' (𝟙 S)) : F ⟶ F' where
  app := f.app
  naturality _ _ a := hom_ext (f.naturality a)

def comp (g : DMap G H v) (f : DMap F G u) : DMap F H (u ≫ v) where
  app i := (g.app i).comp (f.app i)
  naturality a := (f.total ≫ g.total).naturality a

def castBase (f : DMap F G u) {u' : S ⟶ T} (e : u = u') : DMap F G u' where
  app i := (f.app i).castBase e
  naturality a := f.naturality a

def whisker (f : DMap F G u) (K : I ⥤ J) : DMap (K ⋙ F) (K ⋙ G) u where
  app i := f.app (K.obj i)
  naturality a := f.naturality (K.map a)

/-- Cartesian, including the strict base even for empty diagrams. -/
structure IsBC (f : DMap F G u) : Prop where
  base : u.IsStrict
  app (i) : (f.app i).IsBC

variable {f : DMap F G u}

lemma IsBC.comp {g : DMap G H v} (k : g.IsBC) (h : f.IsBC) : (g.comp f).IsBC :=
  ⟨h.base.comp k.base, fun i => (k.app i).comp (h.app i)⟩

def IsBC.lift (h : f.IsBC) {t : U ⟶ T} (g : DMap H G t) (w : U ⟶ S)
    (e : w ≫ u = t) : DMap H F w where
  app i := (h.app i).lift (g.app i) w e
  naturality {i j} a := by
    let li := (h.app i).lift (g.app i) w e
    let lj := (h.app j).lift (g.app j) w e
    suffices lj.pre (H.map a) = li.post (F.map a) from congrArg Map.hom this
    apply (h.app j).ext
    simp only [Map.pre_hom, Map.post_hom, Category.assoc, li, lj, f.naturality,
      Map.IsBC.lift_hom, g.naturality]
    rw [← Category.assoc, Map.IsBC.lift_hom]

lemma IsBC.lift_hom (h : f.IsBC) {t : U ⟶ T}
    (g : DMap H G t) (w : U ⟶ S) (e : w ≫ u = t) (i : J) :
    ((h.lift g w e).app i).hom ≫ (f.app i).hom = (g.app i).hom :=
  (h.app i).lift_hom (g.app i) w e

end DMap

def dPost (F : J ⥤ LogFam S) (u : S ⟶ T) : DMap F (F ⋙ post u) u where
  app i := (F.obj i).postMap u
  naturality a := (Category.comp_id (F.map a).hom).trans (Category.id_comp _).symm

variable [Limits.HasPullbacks Scheme.{0}]

def dCart (G : J ⥤ LogFam T) (hu : u.IsStrict) :
    DMap (G ⋙ baseChangeFunctor hu) G u where
  app i := (G.obj i).cart hu
  naturality a := (G.map a).baseChange_cart hu

lemma dCart_isBC (G : J ⥤ LogFam T) (hu : u.IsStrict) : (dCart G hu).IsBC :=
  ⟨hu, fun _ => cart_isBC ..⟩

end Diagram

end LogFam

end OAI.NumberTheory.Transcendence

end
end
end
