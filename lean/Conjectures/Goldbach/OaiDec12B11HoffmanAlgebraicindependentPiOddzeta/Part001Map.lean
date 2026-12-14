import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.Defs
section

/-!
# Sites presented by points; concrete model of sheaves

For Godement cohomology and its applications throughout OAI.NumberTheory.Transcendence, we use
sites with a specified jointly conservative family of points. The coverage then
needs no separate field: an object is covered iff all its point fibers are.

A sheaf is represented by sets at those points, with a notion of which families
on site objects (charts) are sections. Besides being quite convenient for
manual proofs about stalks, this model lets us make inverse images, maps of
sites over points, Godement resolutions, etc. **strictly** functorial. This
is useful for computing cohomology on diagrams with minimal casting.

This file gives baseline data structures. Interop with standard mathlib site
notions is provided separately.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v

/-- A category (charts) with a collection of flat functors to sets (points).
We'll give it the topology of covers detected by the points. -/
structure Site where
  Obj : Type u
  [cat : Category.{0} Obj]
  pt : Type u
  ptOver : Obj → pt → Type
  map {U V : Obj} (f : U ⟶ V) (p : pt) : ptOver U p → ptOver V p
  map_id {U : Obj} (p : pt) (x : ptOver U p) : map (𝟙 U) p x = x
  map_comp {U V W : Obj} (f : U ⟶ V) (g : V ⟶ W) (p : pt) (x : ptOver U p) :
    map (f ≫ g) p x = map g p (map f p x)
  inhabited (p : pt) : ∃ U, Nonempty (ptOver U p)
  refine_pair {p : pt} {U V : Obj} (x : ptOver U p) (y : ptOver V p) :
    ∃ (W : Obj) (z : ptOver W p) (f : W ⟶ U) (g : W ⟶ V),
      map f p z = x ∧ map g p z = y
  refine_eq {U V : Obj} (f g : U ⟶ V) {p : pt} (x : ptOver U p) :
    map f p x = map g p x →
    ∃ (W : Obj) (z : ptOver W p) (i : W ⟶ U), map i p z = x ∧ i ≫ f = i ≫ g

instance fieldb117p0 : OAI.projectionType (@Site.cat) := @Site.cat
@[simp] alias projb117p1 := Site.map_id
@[simp] alias projb117p2 := Site.map_comp

/-- Type of (possibly discontinuous) sections of `A` over `U`. -/
abbrev Site.Fam (S : Site) (A : S.pt → Type*) (U : S.Obj) :=
  ∀ p, S.ptOver U p → A p

/-- The structure of a sheaf with given stalks. -/
structure Sheets {S : Site.{u}} (A : S.pt → Type v) where
  Good {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Good s) :
    Good (fun p y => s p (S.map f p y))
  locality {U : S.Obj} {s : S.Fam A U} (h : ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      Good (fun q z => s q (S.map f q z))) : Good s
  exists_good {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Good s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Good s) (ht : Good t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)

namespace Sheets

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}

/-- Global section predicate. -/
def Global (a : Sheets A) (s : ∀ p, A p) : Prop :=
  ∀ U, a.Good (U := U) (fun p _ => s p)

def Map (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, a.Good s → b.Good (fun p x => f p (s p x))

def Map₂ (a : Sheets A) (b : Sheets B) (c : Sheets C) (f : ∀ p, A p → B p → C p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄,
    a.Good s → b.Good t → c.Good (fun p x => f p (s p x) (t p x))

structure Hom (a : Sheets A) (b : Sheets B) where
  app : ∀ p, A p → B p
  map : a.Map b app

lemma Hom.ext {a : Sheets A} {b : Sheets B} {u v : Hom a b} (h0 : @u.app = @v.app) : u = v := by
  cases u; cases v; cases h0; rfl

instance {a : Sheets A} {b : Sheets B} :
    CoeFun (a.Hom b) (fun _ => ∀ p, A p → B p) :=
  ⟨Hom.app⟩

end Sheets

structure Sh (S : Site.{u}) where
  carrier : S.pt → Type v
  sheets : Sheets carrier

variable {S : Site}

instance {S : Site.{u}} : CoeFun (Sh.{u,v} S) (fun _ => S.pt → Type v) :=
  ⟨Sh.carrier⟩

abbrev Sh.Hom (A : Sh S) (B : Sh S) := A.sheets.Hom B.sheets

/-- A geometric map of pointed sites. The `over` data specify the inverse
images of representables, on-the-nose on the stalks. -/
structure Geom (S : Site) (T : Site) where
  pt : S.pt → T.pt
  over (U : T.Obj) : Sheets (S := S) (fun p => T.ptOver U (pt p))
  map {U V : T.Obj} (f : U ⟶ V) :
    (over U).Map (over V) (fun p => T.map f (pt p))

class Sheets.Additive {A : S.pt → Type*} [∀ p, AddCommGroup (A p)] (a : Sheets A) : Prop where
  zero : a.Global (fun _ => 0)
  add : a.Map₂ a a (fun _ => (· + ·))
  neg : a.Map a (fun _ => (- ·))

instance {T : Site} : CoeFun (Geom S T) (fun _ => S.pt → T.pt) :=
  ⟨Geom.pt⟩

structure AbSh (S : Site.{u}) where
  stalk : S.pt → AddCommGrpCat.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive

instance fieldb117p4 : OAI.projectionType (@AbSh.additive) := @AbSh.additive

abbrev AbSh.toSh (A : AbSh S) : Sh S := ⟨_, A.sheets⟩

structure AbSh.Hom (A : AbSh S) (B : AbSh S) where
  app : ∀ p, A.stalk p →+ B.stalk p
  map : A.sheets.Map B.sheets (fun p => app p)

lemma AbSh.Hom.ext {A : AbSh S} {B : AbSh S} {u v : AbSh.Hom A B} (h0 : @u.app = @v.app) : u = v := by
  cases u; cases v; cases h0; rfl

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.Basic
section

/-! Core API. Generation from a basis; chart and constant sheaves;
sections are maps from chart sheaves; abelian group structure. -/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Site

theorem refine_square (S : Site) {U V W : S.Obj} (f : V ⟶ U) (g : W ⟶ U)
    {p : S.pt} (x : S.ptOver V p) (y : S.ptOver W p) (h : S.map f p x = S.map g p y) :
    ∃ (Z : S.Obj) (z : S.ptOver Z p) (i : Z ⟶ V) (j : Z ⟶ W),
      S.map i p z = x ∧ S.map j p z = y ∧ i ≫ f = j ≫ g := by
  obtain ⟨Z, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  obtain ⟨Z', z', k, rfl, e⟩ := S.refine_eq (i ≫ f) (j ≫ g) z (by simpa using h)
  exact ⟨Z', z', k ≫ i, k ≫ j, S.map_comp .., S.map_comp .., by simpa using e⟩

end Site

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : S.Obj}

namespace Sheets

lemma Good.congr {s t : S.Fam A U} (hs : a.Good s)
    (h : ∀ p x, s p x = t p x) : a.Good t :=
  (show s = t from funext fun p => funext (h p)) ▸ hs

lemma Good.res {s : S.Fam A U} (hs : a.Good s) (f : V ⟶ U) :
    a.Good (fun p y => s p (S.map f p y)) :=
  a.res f hs

lemma exists_good_over (a : Sheets A) {p : S.pt} (x : S.ptOver U p) (v : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : S.Fam A V, a.Good s ∧ s p y = v := by
  obtain ⟨W, z, t, ht, rfl⟩ := a.exists_good v
  obtain ⟨V, y, i, j, rfl, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, i, rfl, _, ht.res j, rfl⟩

lemma Map.id (a : Sheets A) : a.Map a (fun _ x => x) :=
  fun _ _ h => h

lemma Map.comp {f : ∀ p, A p → B p} {g : ∀ p, B p → C p}
    (hg : b.Map c g) (hf : a.Map b f) : a.Map c (fun p x => g p (f p x)) :=
  fun _ _ h => hg (hf h)

lemma Map.global {f : ∀ p, A p → B p} (hf : a.Map b f) {s : ∀ p, A p} (hs : a.Global s) :
    b.Global (fun p => f p (s p)) :=
  fun U => hf (hs U)

/-- Maps injective on stalks reflect goodness. -/
lemma Map.reflect {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hinj : ∀ p, Function.Injective (f p)) {s : S.Fam A U}
    (h : b.Good (fun p x => f p (s p x))) : a.Good s := by
  apply a.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := a.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, e'⟩ := b.local_eq (hf ht) (h.res i) y (congrArg (f p) e)
  refine ⟨W, z, j ≫ i, S.map_comp .., (ht.res j).congr fun q z' => hinj q ?_⟩
  simpa using e' q z'

lemma ext {a a' : Sheets A} (h : ∀ U (s : S.Fam A U), a.Good s ↔ a'.Good s) :
    a = a' := by
  have e : @a.Good = @a'.Good := funext fun U => funext fun s => propext (h U s)
  cases a
  cases a'
  cases e
  rfl

lemma eq_of_le {a a' : Sheets A} (h : a.Map a' (fun _ x => x)) : a = a' :=
  ext fun _ _ => ⟨fun hs => h hs, fun hs => h.reflect (fun _ => Function.injective_id) hs⟩

def id (a : Sheets A) : a.Hom a := ⟨_, Map.id _⟩

def Hom.comp (g : b.Hom c) (f : a.Hom b) : a.Hom c :=
  ⟨_, g.map.comp f.map⟩

@[simp] lemma id_app (a : Sheets A) (p : S.pt) (x : A p) : a.id p x = x := rfl
@[simp] lemma Hom.comp_app (g : b.Hom c) (f : a.Hom b) (p : S.pt) (x : A p) :
    g.comp f p x = g p (f p x) := rfl

/-- A basis of sections, not required to be local. -/
structure Basis (A : S.pt → Type*) where
  Basic {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Basic s) :
    Basic (fun p y => s p (S.map f p y))
  exists_basic {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Basic s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Basic s) (ht : Basic t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)

namespace Basis

variable (e : Basis A)

def Local (s : S.Fam A U) : Prop :=
  ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      e.Basic (fun q z => s q (S.map f q z))

lemma local_of_basic {s : S.Fam A U} (h : e.Basic s) : e.Local s :=
  fun p x => ⟨U, x, 𝟙 U, S.map_id p x, e.res _ h⟩

lemma local_res {s : S.Fam A U} (h : e.Local s) (f : V ⟶ U) :
    e.Local (fun p y => s p (S.map f p y)) := by
  intro p x
  obtain ⟨W, y, g, he, hb⟩ := h p (S.map f p x)
  obtain ⟨Z, z, i, j, hx, _, sq⟩ := S.refine_square f g x y he.symm
  refine ⟨Z, z, i, hx, ?_⟩
  simpa only [← S.map_comp, sq] using e.res j hb

def generate : Sheets A where
  Good := e.Local
  res f _ h := e.local_res h f
  locality h p x := by
    obtain ⟨V, y, i, rfl, h'⟩ := h p x
    obtain ⟨W, z, j, rfl, hb⟩ := h' p y
    exact ⟨W, z, j ≫ i, S.map_comp .., by simpa using hb⟩
  exists_good v := by
    obtain ⟨U, x, s, hs, h⟩ := e.exists_basic v
    exact ⟨U, x, s, e.local_of_basic hs, h⟩
  local_eq hs ht _ x h := by
    obtain ⟨V, y, i, rfl, hsb⟩ := hs _ x
    obtain ⟨W, z, j, rfl, htb⟩ := e.local_res ht i _ y
    obtain ⟨Z, z', k, rfl, he⟩ := e.local_eq (e.res j hsb) htb z h
    exact ⟨Z, z', k ≫ j ≫ i, by simp, by simpa using he⟩

lemma good {s : S.Fam A U} (h : e.Basic s) : e.generate.Good s :=
  e.local_of_basic h

lemma map {f : ∀ p, A p → B p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, e.Basic s → b.Good (fun p x => f p (s p x))) :
    e.generate.Map b f := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, i, h', hb⟩ := hs p x
  exact ⟨V, y, i, h', h hb⟩

lemma map₂ (e' : Basis B) {f : ∀ p, A p → B p → C p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄, e.Basic s → e'.Basic t →
      c.Good (fun p x => f p (s p x) (t p x))) :
    e.generate.Map₂ e'.generate c f := by
  intro U s t hs ht
  apply c.locality
  intro p x
  obtain ⟨V, y, i, rfl, hs'⟩ := hs p x
  obtain ⟨W, z, j, rfl, ht'⟩ := (ht.res i) p y
  exact ⟨W, z, j ≫ i, S.map_comp .., by simpa using h (e.res j hs') ht'⟩

end Basis

end Sheets

namespace Site

def chartBasis (S : Site) (U : S.Obj) : Sheets.Basis (S.ptOver U) where
  Basic {V} s := ∃ f : V ⟶ U, S.map f = s
  res g _ hs := by
    obtain ⟨f, rfl⟩ := hs
    exact ⟨g ≫ f, funext fun _ => funext fun _ => S.map_comp ..⟩
  exists_basic x := ⟨U, x, S.map (𝟙 U), ⟨𝟙 U, rfl⟩, S.map_id ..⟩
  local_eq hs ht _ x h := by
    obtain ⟨f, rfl⟩ := hs
    obtain ⟨g, rfl⟩ := ht
    obtain ⟨W, y, i, e, hi⟩ := S.refine_eq f g x h
    exact ⟨W, y, i, e, fun q z => by rw [← S.map_comp, ← S.map_comp, hi]⟩

def chart (S : Site) (U : S.Obj) : Sheets (S.ptOver U) :=
  (S.chartBasis U).generate

lemma chart_good (S : Site) {U V : S.Obj} (f : V ⟶ U) : (S.chart U).Good (S.map f) :=
  (S.chartBasis U).good ⟨f, rfl⟩

lemma chart_good_id (S : Site) (U : S.Obj) :
    (S.chart U).Good (U := U) (fun _ x => x) :=
  (S.chart_good (𝟙 U)).congr fun _ _ => S.map_id ..

end Site

namespace Sheets

lemma Good.map {s : S.Fam A U} (hs : a.Good s) : (S.chart U).Map a s :=
  (S.chartBasis U).map (by rintro V _ ⟨f, rfl⟩; exact hs.res f)

lemma Map.good {s : S.Fam A U} (hs : (S.chart U).Map a s) : a.Good s :=
  hs (S.chart_good_id U)

abbrev Sec (a : Sheets A) (U : S.Obj) := (S.chart U).Hom a

def mkSec (a : Sheets A) (s : S.Fam A U) (hs : a.Good s) : a.Sec U :=
  ⟨s, hs.map⟩

@[simp] lemma mkSec_app (s : S.Fam A U) (hs : a.Good s) :
    (a.mkSec s hs).app = s := rfl

lemma Hom.good (s : a.Sec U) : a.Good s :=
  s.map.good

def Hom.res (s : a.Sec U) (i : V ⟶ U) : a.Sec V :=
  a.mkSec _ (s.good.res i)

@[simp] lemma Hom.res_app (s : a.Sec U) (i : V ⟶ U) (p : S.pt) (x : S.ptOver V p) :
    s.res i p x = s p (S.map i p x) := rfl

def constBasis (S : Site) (X : Type*) : Basis (fun _ : S.pt => X) where
  Basic s := ∃ x : X, s = fun _ _ => x
  res _ _ hs := by obtain ⟨x, rfl⟩ := hs; exact ⟨x, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨U, y.some, fun _ _ => x, ⟨x, rfl⟩, rfl⟩
  local_eq hs ht _ x h := by
    obtain ⟨_, rfl⟩ := hs
    obtain ⟨_, rfl⟩ := ht
    exact ⟨_, x, 𝟙 _, S.map_id .., fun _ _ => h⟩

def const (S : Site) (X : Type*) : Sheets (fun _ : S.pt => X) :=
  (constBasis S X).generate

lemma global_const {X : Type*} (S : Site) (x : X) :
    (const S X).Global (fun _ => x) :=
  fun _ => (constBasis S X).good ⟨x, rfl⟩

lemma map_from_const {X : Type*} {f : ∀ p, X → A p}
    (h : ∀ x, a.Global (fun p => f p x)) : (const S X).Map a f :=
  (constBasis S X).map (by rintro U _ ⟨x, rfl⟩; exact h x U)

lemma map_const (S : Site) {X Y : Type*} (f : X → Y) :
    (const S X).Map (const S Y) (fun _ => f) :=
  map_from_const fun _ => global_const S _

lemma map₂_const (S : Site) {X Y Z : Type*} (f : X → Y → Z) :
    (const S X).Map₂ (const S Y) (const S Z) (fun _ => f) :=
  (constBasis S X).map₂ (constBasis S Y) (by
    rintro U _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact global_const S _ U)

abbrev Sections (a : Sheets A) := (const S Unit).Hom a

def mkGlobal (a : Sheets A) (s : ∀ p, A p) (hs : a.Global s) : a.Sections :=
  ⟨fun p _ => s p, map_from_const fun _ => hs⟩

@[simp] lemma mkGlobal_app (s : ∀ p, A p) (hs : a.Global s) (p : S.pt) :
    a.mkGlobal s hs p () = s p := rfl

lemma Hom.isGlobal (s : a.Sections) : a.Global (fun p => s p ()) :=
  s.map.global (global_const S ())

end Sheets

def Sh.const (S : Site) (X : Type*) : Sh S := ⟨_, Sheets.const S X⟩

def Site.yon (S : Site) (U : S.Obj) : Sh S := ⟨_, S.chart U⟩

def Site.yonMap (S : Site) {U V : S.Obj} (i : U ⟶ V) : (S.yon U).Hom (S.yon V) :=
  ⟨_, (S.chart_good i).map⟩

namespace Sheets

instance const_additive (S : Site) (X : Type*) [AddCommGroup X] :
    (const S X).Additive where
  zero := global_const S 0
  add := map₂_const S _
  neg := map_const S _

section

variable [∀ p, AddCommGroup (A p)]

lemma global_zero (a : Sheets A) [ha : a.Additive] : a.Global 0 := ha.zero
lemma good_zero (a : Sheets A) [a.Additive] (U : S.Obj) : a.Good (U := U) 0 :=
  a.global_zero U

variable [ha : a.Additive] {s t : S.Fam A U}

lemma Good.add (hs : a.Good s) (ht : a.Good t) : a.Good (s + t) := ha.add hs ht

lemma Good.neg (hs : a.Good s) : a.Good (-s) := ha.neg hs

lemma Good.sub (hs : a.Good s) (ht : a.Good t) : a.Good (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

lemma Good.nsmul (hs : a.Good s) (n : ℕ) : a.Good (n • s) := by
  induction n with
  | zero => rw [zero_nsmul]; exact a.good_zero U
  | succ n ih => rw [succ_nsmul]; exact ih.add hs

lemma Good.zsmul (hs : a.Good s) (z : ℤ) : a.Good (z • s) := by
  cases z with
  | ofNat n => simpa using hs.nsmul n
  | negSucc n => simpa using (hs.nsmul (n+1)).neg

end

namespace Hom

lemma app_injective : Function.Injective (fun f : a.Hom b => f.app) := by
  intro f g h
  exact Hom.ext h

variable [∀ p, AddCommGroup (B p)] [b.Additive]

instance : Zero (a.Hom b) :=
  ⟨⟨0, fun _ _ _ => b.good_zero _⟩⟩
instance : Add (a.Hom b) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩
instance : Neg (a.Hom b) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩
instance : Sub (a.Hom b) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩
instance : SMul ℕ (a.Hom b) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩
instance : SMul ℤ (a.Hom b) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩

instance : AddCommGroup (a.Hom b) :=
  Function.Injective.addCommGroup app app_injective rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : a.Hom b).app = 0 := rfl
@[simp] lemma add_app (f g : a.Hom b) : (f + g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : a.Hom b) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : a.Hom b) : (f - g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : a.Hom b) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : a.Hom b) : (z • f).app = z • f.app := rfl

end Hom

def evalAdd (a : Sheets A) [∀ p, AddCommGroup (B p)] (b : Sheets B) [b.Additive]
    (p : S.pt) (x : A p) : a.Hom b →+ B p where
  toFun f := f p x
  map_zero' := rfl
  map_add' _ _ := rfl

end Sheets

namespace AbSh

abbrev Sec (A : AbSh S) (U : S.Obj) := A.sheets.Sec U
abbrev Sections (A : AbSh S) := A.sheets.Sections

abbrev const (S : Site) (X : Type*) [AddCommGroup X] : AbSh S where
  stalk _ := AddCommGrpCat.of X
  sheets := Sheets.const S X
  additive := Sheets.const_additive S X

end AbSh

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.Geom
section

/-!
# Inverse image along a geometric map

A map is specified by points-to-points and by the inverse image on charts
(over those points). To pull a sheaf back, compose on stalks; as generators,
use all composites with sections of the inverse images of charts.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}

/-- Lift two plots simultaneously along chart maps near matching elements. -/
lemma lift_pair {W : T.Obj}
    (u : (f.over U).Sec D) (v : (f.over V).Sec D)
    {p : S.pt} (x : S.ptOver D p)
    (i : W ⟶ U) (j : W ⟶ V) (z : T.ptOver W (f p))
    (hu : u p x = T.map i _ z)
    (hv : v p x = T.map j _ z) :
    ∃ (E : S.Obj) (y : S.ptOver E p) (k : E ⟶ D) (w : (f.over W).Sec E),
      S.map k p y = x ∧ w p y = z ∧
      (∀ q t, u q (S.map k q t) = T.map i _ (w q t)) ∧
      (∀ q t, v q (S.map k q t) = T.map j _ (w q t)) := by
  obtain ⟨D', x', k, rfl, w, hw, rfl⟩ := (f.over W).exists_good_over x z
  obtain ⟨E, y, l, rfl, hu'⟩ := (f.over U).local_eq (u.good.res k) (f.map i hw) x' hu
  obtain ⟨E', y', m, rfl, hv'⟩ := (f.over V).local_eq ((v.good.res k).res l)
    ((f.map j hw).res l) y hv
  refine ⟨E', y', m ≫ l ≫ k, (f.over W).mkSec _ ((hw.res l).res m), by simp, rfl, ?_, ?_⟩
  · intro q t
    simpa using hu' q (S.map m q t)
  · simpa using hv'

def pullBasis (a : Sheets A) : Sheets.Basis (fun p => A (f p)) where
  Basic {D} s :=
    ∃ (U : T.Obj) (u : (f.over U).Sec D) (t : a.Sec U),
      (fun p x => t (f p) (u p x)) = s
  res i _ hs := by
    obtain ⟨U, u, t, rfl⟩ := hs
    exact ⟨U, u.res i, t, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y, t, ht, rfl⟩ := a.exists_good x
    obtain ⟨D, d, u, hu, rfl⟩ := (f.over U).exists_good y
    exact ⟨D, d, _, ⟨U, Sheets.mkSec _ u hu, Sheets.mkSec _ t ht, rfl⟩, rfl⟩
  local_eq h₁ h₂ p x h := by
    obtain ⟨U, u, s, rfl⟩ := h₁
    obtain ⟨V, v, t, rfl⟩ := h₂
    obtain ⟨W, z, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
    obtain ⟨Z, z', k, rfl, he⟩ := a.local_eq (s.good.res i) (t.good.res j) z (by
      rw [hu, hv]; exact h)
    obtain ⟨E, y, l, w, hy, _, hu', hv'⟩ := f.lift_pair u v x (k ≫ i) (k ≫ j) z'
      (by simpa using hu.symm) (by simpa using hv.symm)
    refine ⟨E, y, l, hy, fun q t' => ?_⟩
    dsimp only
    rw [hu', hv']
    simpa using he _ (w q t')

def pullSheets (a : Sheets A) : Sheets (fun p => A (f p)) :=
  (f.pullBasis a).generate

lemma pull_good {u : S.Fam (fun p => T.ptOver U (f p)) D} (hu : (f.over U).Good u)
    {s : T.Fam A U} (hs : a.Good s) : (f.pullSheets a).Good (fun p x => s (f p) (u p x)) :=
  (f.pullBasis a).good ⟨U, Sheets.mkSec _ _ hu, a.mkSec _ hs, rfl⟩

/-- Pullback generated by the sections over charts. -/
lemma from_pull {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U), (f.over U).Map z (fun p x => m p (s (f p) x))) :
    (f.pullSheets a).Map z m :=
  (f.pullBasis a).map (by rintro D s ⟨U, u, t, rfl⟩; exact h t u.good)

lemma pull_map {m : ∀ q, A q → B q} (h : a.Map b m) :
    (f.pullSheets a).Map (f.pullSheets b) (fun p => m (f p)) :=
  f.from_pull fun _ s _ _ hu => f.pull_good hu (h s.good)

lemma pull_global {s : ∀ q, A q} (h : a.Global s) :
    (f.pullSheets a).Global (fun p => s (f p)) := by
  intro D
  apply Sheets.locality
  intro p x
  obtain ⟨U, y⟩ := T.inhabited (f p)
  obtain ⟨E, y, i, hi, u, hu, _⟩ := (f.over U).exists_good_over x y.some
  exact ⟨E, y, i, hi, f.pull_good hu (h U)⟩

lemma from_pull₂ {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → B (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U) (t : b.Sec U),
      (f.over U).Map z (fun p x => m p (s (f p) x) (t (f p) x))) :
    (f.pullSheets a).Map₂ (f.pullSheets b) z m := by
  apply (f.pullBasis a).map₂ (f.pullBasis b)
  rintro D _ _ ⟨U, u, s, rfl⟩ ⟨V, v, t, rfl⟩
  apply Sheets.locality
  intro p x
  obtain ⟨W, y, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
  obtain ⟨E, y', k, w, e, _, hu', hv'⟩ := f.lift_pair u v x i j y hu.symm hv.symm
  refine ⟨E, y', k, e, (h (s.res i) (t.res j) w.good).congr fun q y => ?_⟩
  simp [hu', hv']

lemma pull_map₂ {m : ∀ q, A q → B q → C q} (h : a.Map₂ b c m) :
    (f.pullSheets a).Map₂ (f.pullSheets b) (f.pullSheets c) (fun p => m (f p)) :=
  f.from_pull₂ fun _ s t _ _ hu => f.pull_good hu (h s.good t.good)

lemma pull_chart (U : T.Obj) : f.pullSheets (T.chart U) = f.over U :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hu => f.pull_good hu (T.chart_good_id U)

lemma pull_const (X : Type*) : f.pullSheets (Sheets.const T X) = Sheets.const S X :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const fun x => f.pull_global (Sheets.global_const T x)

instance pull_additive [∀ p, AddCommGroup (A p)] (a : Sheets A) [ha : a.Additive] :
    (f.pullSheets a).Additive where
  zero := f.pull_global ha.zero
  add := f.pull_map₂ ha.add
  neg := f.pull_map ha.neg

def pullHom (s : a.Hom b) : (f.pullSheets a).Hom (f.pullSheets b) :=
  ⟨_, f.pull_map s.map⟩

def pullSec (s : a.Sec U) : (f.over U).Hom (f.pullSheets a) :=
  ⟨fun p => s (f p), fun _ _ hu => f.pull_good hu s.good⟩

def pullSections (s : a.Sections) : (f.pullSheets a).Sections :=
  Sheets.mkGlobal _ _ (f.pull_global s.isGlobal)

@[simp] lemma pullHom_app (s : a.Hom b) (p : S.pt) : f.pullHom s p = s (f p) := rfl
@[simp] lemma pullSec_app (s : a.Sec U) (p : S.pt) : f.pullSec s p = s (f p) := rfl
@[simp] lemma pullSections_app (s : a.Sections) (p : S.pt) :
    f.pullSections s p () = s (f p) () := rfl

def pullSh (F : Sh T) : Sh S := ⟨_, f.pullSheets F.sheets⟩

def pullAb (F : AbSh T) : AbSh S where
  stalk p := F.stalk (f p)
  sheets := f.pullSheets F.sheets
  additive := f.pull_additive F.sheets

def comp (g : Geom R S) : Geom R T where
  pt p := f (g p)
  over U := g.pullSheets (f.over U)
  map i := g.pull_map (f.map i)

def id (S : Site) : Geom S S where
  pt p := p
  over := S.chart
  map i := (S.chart_good i).map

/-- Extensionality. Step 1: point maps. Step 2: on charts the canonical comparison
is a map of sheaves (it is enough to check one direction). -/
theorem ext {f g : Geom S T} (h : ∀ p, f p = g p)
    (h' : ∀ U, (f.over U).Map (g.over U) (fun p x => h p ▸ x)) :
    f = g := by
  rcases f with ⟨pf, of_, mf⟩
  rcases g with ⟨pg, og, mg⟩
  obtain rfl : pf = pg := funext h
  obtain rfl : of_ = og := funext fun U => Sheets.eq_of_le (h' U)
  rfl

lemma pull_comp (g : Geom R S) (a : Sheets A) :
    (f.comp g).pullSheets a = g.pullSheets (f.pullSheets a) :=
  Sheets.eq_of_le <| (f.comp g).from_pull fun _ s => g.pull_map (f.pullSec s).map

lemma pull_id (a : Sheets A) : (id T).pullSheets a = a :=
  Sheets.eq_of_le <| (id T).from_pull fun _ s => s.map

lemma comp_assoc {Q : Site} (g : Geom R S) (h : Geom Q R) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (fun _ => rfl) fun U => ?_
  change (h.pullSheets (g.pullSheets _)).Map ((g.comp h).pullSheets _) (fun _ x => x)
  rw [pull_comp]
  exact Sheets.Map.id _

@[simp] lemma comp_id : f.comp (id S) = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change ((id S).pullSheets _).Map _ (fun _ x => x)
  rw [pull_id]
  exact Sheets.Map.id _

@[simp] lemma id_comp : (id T).comp f = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change (f.pullSheets (T.chart U)).Map _ (fun _ x => x)
  rw [pull_chart]
  exact Sheets.Map.id _

lemma comp_pt (g : Geom R S) (p : R.pt) : (f.comp g) p = f (g p) := rfl
lemma id_pt (p : T.pt) : id T p = p := rfl

end Geom

lemma Sheets.Map.pull_trans
    {R : Site} {S : Site} {T : Site}
    {g : Geom S T} {f : Geom R S}
    {A : T.pt → Type*} {a : Sheets A} {B : S.pt → Type*} {b : Sheets B}
    {C : R.pt → Type*} {c : Sheets C}
    {u : ∀ p, A (g p) → B p} {v : ∀ p, B (f p) → C p}
    (hu : (g.pullSheets a).Map b u) (hv : (f.pullSheets b).Map c v) :
    ((g.comp f).pullSheets a).Map c (fun p x => v p (u _ x)) := by
  rw [Geom.pull_comp]
  exact hv.comp (f.pull_map hu)

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.Quotient
section

/-!
# Quotient sheaves

Descent of morphisms/operations along surjections. Construction of a quotient
sheaf, given stalkwise quotient maps whose kernel pairs are open.
-/

section

namespace OAI.NumberTheory.Transcendence.Sheets

open CategoryTheory

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {A' : S.pt → Type*} {B' : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {a' : Sheets A'} {b' : Sheets B'}
variable {f : ∀ p, A p → B p}

/-- Stalkwise surjective morphisms are locally surjective.
Here we need just a preimage of the given value. -/
theorem Map.local_lift (hf : a.Map b f)
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s)
    {p : S.pt} {x : S.ptOver U p} {v : A p} (h : f p v = s p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧ t p y = v ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨V, y, i, rfl, t, ht, rfl⟩ := a.exists_good_over x v
  obtain ⟨W, z, j, rfl, e⟩ := b.local_eq (hf ht) (hs.res i) y h
  exact ⟨W, z, j ≫ i, S.map_comp .., _, ht.res j, rfl, by simpa using e⟩

theorem Map.local_surj (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨v, hv⟩ := hsurj p (s p x)
  obtain ⟨V, y, i, rfl, t, ht, -, e⟩ := hf.local_lift hs hv
  exact ⟨V, y, i, rfl, t, ht, e⟩

/-- A function on the stalks of `b` is a morphism if its composite with a surjection is. -/
theorem Map.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {g : ∀ p, B p → C p} (h : a.Map c (fun p x => g p (f p x))) :
    b.Map c g := by
  intro U s hs
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  exact ⟨V, y, i, rfl, (h ht).congr (fun q z => congrArg (g q) (e q z))⟩

theorem Map₂.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {f' : ∀ p, A' p → B' p} (hf' : a'.Map b' f') (hsurj' : ∀ p, Function.Surjective (f' p))
    {g : ∀ p, B p → B' p → C p}
    (h : a.Map₂ a' c (fun p x y => g p (f p x) (f' p y))) :
    b.Map₂ b' c g := by
  intro U s s' hs hs'
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  obtain ⟨W, z, j, rfl, t', ht', e'⟩ := hf'.local_surj hsurj' (hs'.res i) y
  exact ⟨W, z, j ≫ i, S.map_comp .., (h (ht.res j) ht').congr (fun q z => by
    simp only [e, e', S.map_comp])⟩

/-- Operations descend along a quotient on which they're well-defined. -/
theorem Map.additive_of_surjective [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    [ha : a.Additive] (f : ∀ p, A p →+ B p) (hf : a.Map b (fun p => f p))
    (hsurj : ∀ p, Function.Surjective (f p)) : b.Additive where
  zero U := (hf (ha.zero U)).congr fun _ _ => map_zero _
  add := Map₂.of_surjective hf hsurj hf hsurj
    (fun _ _ _ hs ht => (hf (ha.add hs ht)).congr fun _ _ => map_add _ _ _)
  neg := Map.of_surjective hf hsurj
    (fun _ _ hs => (hf (ha.neg hs)).congr fun _ _ => map_neg _ _)

/-- Kernel pair open: sections agreeing at one point under `f` agree locally under `f`. -/
def KernelPairOpen (a : Sheets A) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s t : S.Fam A U⦄, a.Good s → a.Good t →
    ∀ ⦃p : S.pt⦄ (x : S.ptOver U p), f p (s p x) = f p (t p x) →
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        ∀ q z, f q (s q (S.map i q z)) = f q (t q (S.map i q z))

theorem Map.kernelPairOpen (hf : a.Map b f) : a.KernelPairOpen f :=
  fun _ _ _ hs ht _ x h => b.local_eq (hf hs) (hf ht) x h

def quotientBasis (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    Basis B where
  Basic {U} s := ∃ t : S.Fam A U, a.Good t ∧ s = fun p x => f p (t p x)
  res := by
    rintro _ _ i _ ⟨_, ht, rfl⟩
    exact ⟨_, ht.res i, rfl⟩
  exists_basic {p} v := by
    obtain ⟨w, rfl⟩ := hsurj p v
    obtain ⟨U, x, t, ht, rfl⟩ := a.exists_good w
    exact ⟨U, x, _, ⟨_, ht, rfl⟩, rfl⟩
  local_eq := by rintro _ _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩; exact fun x => hf hs ht x

/-- Give a stalkwise quotient its sheaf structure. -/
def quotient (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) : Sheets B :=
  (a.quotientBasis f hf hsurj).generate

theorem map_quotient (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    a.Map (a.quotient f hf hsurj) f :=
  fun _ _ hs => (a.quotientBasis f hf hsurj).good ⟨_, hs, rfl⟩

theorem quotient_eq_of_map (hf : a.KernelPairOpen f)
    (hsurj : ∀ p, Function.Surjective (f p)) (h : a.Map b f) :
    a.quotient f hf hsurj = b :=
  eq_of_le (Map.of_surjective (map_quotient hf hsurj) hsurj h)

end OAI.NumberTheory.Transcendence.Sheets

end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.OverSite
section

/-!
# The point-tested site of a class of arrows

This is a common infrastructure for the étale site and the valuation-pair
site used in primitive comparison. The input is a category with pullbacks, a
class of arrows and a family of points represented by test objects. Each
object then supports a site whose charts are the specified arrows into that
object and whose points are maps from test objects. We describe the site
and the geometric maps induced by morphisms.

This file defines the sites and points. Subsequent files develop their API.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [Category.{0} C]

variable {ι : Type u} {Z : ι → C} {X : C} {P : MorphismProperty C}

/-- A point in `X` sampled by a test object. -/
structure OverPoint (Z : ι → C) (X : C) where
  idx : ι
  hom : Z idx ⟶ X

/-- Lightweight equivalent of `P.Over ⊤ X`, avoiding semireducible type
equalities. -/
structure OverChart (P : MorphismProperty C) (X : C) where
  left : C
  hom : left ⟶ X
  prop : P hom

namespace OverChart

/-- Arrows in `OverChart`. -/
structure Hom (U V : OverChart P X) where
  left : U.left ⟶ V.left
  w : left ≫ V.hom = U.hom

lemma Hom.ext {U V : OverChart P X} {u v : Hom U V} (h0 : @u.left = @v.left) : u = v := by
  cases u; cases v; cases h0; rfl

instance : Category (OverChart P X) where
  Hom := Hom
  id U := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.left ≫ g.left, by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

@[simp] theorem id_left (U : OverChart P X) : Hom.left (𝟙 U) = 𝟙 _ := rfl

@[simp] theorem comp_left {U V W : OverChart P X} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).left = f.left ≫ g.left := rfl

theorem ext {U V : OverChart P X} (f g : U ⟶ V) (h : f.left = g.left) : f = g :=
  Hom.ext h

@[simp] alias simp_w := Hom.w

@[simp] lemma Hom.w_assoc {U V : OverChart P X} (i : Hom U V) {Y : C} (g : X ⟶ Y) :
    i.left ≫ V.hom ≫ g = U.hom ≫ g := by rw [← Category.assoc, i.w]

end OverChart

namespace OverPoint

/-- Apply a morphism. -/

abbrev push {Y : C} (p : OverPoint Z X) (f : X ⟶ Y) : OverPoint Z Y :=
  ⟨p.idx, p.hom ≫ f⟩

@[simp] theorem push_hom {Y : C} (p : OverPoint Z X) (f : X ⟶ Y) :
    (p.push f).hom = p.hom ≫ f := rfl

@[simp] theorem push_id (p : OverPoint Z X) : p.push (𝟙 _) = p := by
  simp [push]

@[simp] theorem push_comp (p : OverPoint Z X) {Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    p.push (f ≫ g) = (p.push f).push g := by
  simp [push]

/-- Lifts to another object. -/
structure Lift {Y : C} (p : OverPoint Z X) (f : Y ⟶ X) where
  hom : Z p.idx ⟶ Y
  fac : hom ≫ f = p.hom

lemma Lift.ext {Y : C} {p : OverPoint Z X} {f : Y ⟶ X} {u v : Lift p f} (h0 : @u.hom = @v.hom) : u = v := by
  cases u; cases v; cases h0; rfl

@[simp] alias simp_fac := Lift.fac

@[simp] lemma Lift.fac_assoc {Y : C} {p : OverPoint Z X} {f : Y ⟶ X} (t : Lift p f) {W : C} (g : X ⟶ W) :
    t.hom ≫ f ≫ g = p.hom ≫ g := by rw [← Category.assoc, t.fac]

/-- Comparison along a map of charts. -/
def Lift.res {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom) (f : U ⟶ V) :
    p.Lift V.hom :=
  ⟨x.hom ≫ f.left, by simp⟩

end OverPoint

variable [HasPullbacks C] [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P]

/-- Equalizing an arrow pair on a pointed chart. -/
theorem OverPoint.refineEqual {U V : OverChart P X} (f g : U ⟶ V) {p : OverPoint Z X}
    (x : p.Lift U.hom) (h : x.res f = x.res g) :
    ∃ (W : OverChart P X) (z : p.Lift W.hom) (i : W ⟶ U),
      z.res i = x ∧ i ≫ f = i ≫ g := by
  let d : _ ⟶ pullback V.hom V.hom := pullback.lift (𝟙 _) (𝟙 _) rfl
  have hd : P d := by
    apply P.of_postcomp (W' := P) d (pullback.fst _ _)
      (MorphismProperty.pullback_fst _ _ V.prop)
    simpa [d, pullback.lift_fst] using P.id_mem V.left
  let a := pullback.lift f.left g.left (f.w.trans g.w.symm)
  let W : OverChart P X :=
    ⟨_, pullback.fst a d ≫ U.hom,
      P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ hd) U.prop⟩
  let i : W ⟶ U := ⟨pullback.fst a d, rfl⟩
  have hx : x.hom ≫ a = (x.hom ≫ f.left) ≫ d := by
    apply pullback.hom_ext
    · simp [a,d, pullback.lift_fst]
    · simp [a,d, pullback.lift_snd]
      exact congrArg OverPoint.Lift.hom h.symm
  refine ⟨W, ⟨pullback.lift _ _ hx,
    by simp [W, pullback.lift_fst_assoc]⟩, i, OverPoint.Lift.ext (pullback.lift_fst ..), OverChart.ext _ _ ?_⟩
  change pullback.fst a d ≫ f.left = _ ≫ g.left
  trans pullback.snd a d
  · simpa [a,d,pullback.lift_fst] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.fst _ _))
  · symm
    simpa [a,d,pullback.lift_snd] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.snd _ _))

/-- The site of `P`-objects over `X`, tested on points `Z`.

Chart data are `U.left`, `U.hom`, `U.prop`. Chart morphisms have fields `left`,
`w`. Points are a pair `⟨idx,hom⟩`, i.e. a map from one of the test objects.
Point fibers are structures of lift maps.
-/
abbrev OverSite (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P] (Z : ι → C) (X : C) : Site where
  Obj := OverChart P X
  pt := OverPoint Z X
  ptOver U p := p.Lift U.hom
  map f _ x := x.res f
  map_id _ _ := OverPoint.Lift.ext (Category.comp_id _)
  map_comp f g _ _ := OverPoint.Lift.ext (Category.assoc _ f.left g.left).symm
  inhabited p := ⟨⟨X, 𝟙 _, P.id_mem _⟩, ⟨⟨p.hom, Category.comp_id _⟩⟩⟩
  refine_pair {p U V} x y := by
    let W : OverChart P X :=
      ⟨_, pullback.fst U.hom V.hom ≫ U.hom,
        P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ V.prop) U.prop⟩
    exact ⟨W, ⟨pullback.lift x.hom y.hom (x.fac.trans y.fac.symm), by simp [W, pullback.lift_fst_assoc]⟩,
      ⟨pullback.fst .., rfl⟩, ⟨pullback.snd .., pullback.condition.symm⟩,
      OverPoint.Lift.ext (pullback.lift_fst ..), OverPoint.Lift.ext (pullback.lift_snd ..)⟩
  refine_eq f g _ x h := OverPoint.refineEqual f g x h

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.OverPoint
section

/-!
# Points represented by maps from a family of objects

We collect some API for `OverPoint` and lifts along a morphism.
In particular induction on a point together with a lift.
-/

section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.OverPoint

universe u

variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {A : ι → C} {X Y Z : C}

variable (x : OverPoint A X)

theorem push_eq_iff (f g : X ⟶ Y) :
    x.push f = x.push g ↔ x.hom ≫ f = x.hom ≫ g := by
  simp [push]

/-- Canonical lift of an image. Use `induction x, t using Lift.induction`
to reduce a general lift to this form. -/
abbrev taut (f : X ⟶ Y) : (x.push f).Lift f := ⟨x.hom, rfl⟩

namespace Lift

variable {x} {f : Y ⟶ X} (t : x.Lift f)

abbrev up : OverPoint A Y := ⟨x.idx, t.hom⟩

@[simp] lemma push_up : t.up.push f = x := congrArg (OverPoint.mk x.idx) t.fac

@[simp] lemma hom_taut (y : OverPoint A Y) : (y.taut f).hom = y.hom := rfl

@[simp] lemma up_taut (y : OverPoint A Y) : (y.taut f).up = y := rfl

def induction {motive : (x : OverPoint A X) → (t : x.Lift f) → Sort*}
    (taut : ∀ y : OverPoint A Y, motive _ (y.taut f))
    (x : OverPoint A X) (t : x.Lift f) : motive x t := by
  cases x with | mk Ω hom =>
  cases t with | mk g fac =>
  change A Ω ⟶ Y at g
  change g ≫ f = hom at fac
  subst hom
  exact taut ⟨Ω, g⟩

def sigmaEquiv (f : Y ⟶ X) : (Σ x : OverPoint A X, Lift x f) ≃ OverPoint A Y where
  toFun p := p.2.up
  invFun y := ⟨_, y.taut f⟩
  left_inv := by
    rintro ⟨x, t⟩
    induction x, t using Lift.induction with | taut y => rfl
  right_inv _ := rfl

lemma up_injective : Function.Injective (up (x := x) (f := f)) := by
  intro t s h
  exact Sigma.mk.inj_iff.mp ((sigmaEquiv f).injective (a₁ := ⟨_, t⟩) (a₂ := ⟨_, s⟩) h)
    |>.2 |> eq_of_heq

instance [Mono f] : Subsingleton (x.Lift f) :=
  ⟨fun t s => Lift.ext ((cancel_mono f).mp (t.fac.trans s.fac.symm))⟩

/-- Map a lift through a triangle. -/
def post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) : x.Lift i where
  hom := t.hom ≫ g
  fac := by rw [Category.assoc, w, t.fac]

@[simp] lemma hom_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) :
    (t.post g w).hom = t.hom ≫ g := rfl

@[simp] lemma up_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) :
    (t.post g w).up = t.up.push g := rfl

variable {W : C} {i : Y ⟶ Z} {g : X ⟶ W} {p : Z ⟶ W}

/-- Map a lift through a square. -/
def map (w : CommSq i f p g) : (x.push g).Lift p where
  hom := t.hom ≫ i
  fac := by rw [Category.assoc, w.w, t.fac_assoc, push_hom]

@[simp] lemma hom_map (w : CommSq i f p g) : (t.map w).hom = t.hom ≫ i := rfl

@[simp] lemma up_map (w : CommSq i f p g) : (t.map w).up = t.up.push i := rfl

lemma map_bijective (h : IsPullback i f p g) :
    Function.Bijective (fun t : x.Lift f => t.map h.toCommSq) := by
  constructor
  · intro t s e
    exact Lift.ext (h.hom_ext (congrArg Lift.hom e) (by simp))
  · intro s
    obtain ⟨l, h₁, h₂⟩ := h.exists_lift s.hom x.hom s.fac
    exact ⟨⟨l, h₂⟩, Lift.ext h₁⟩

def equiv (x : OverPoint A X) (h : IsPullback i f p g) : x.Lift f ≃ (x.push g).Lift p :=
  Equiv.ofBijective _ (map_bijective h)

@[simp] lemma equiv_apply (h : IsPullback i f p g) :
    equiv _ h t = t.map h.toCommSq := rfl

end Lift

end OAI.NumberTheory.Transcendence.OverPoint

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.OverMap
section

/-!
# Morphisms and charts of a point-tested site

Unit, composition and pullback of charts. Identification with
`MorphismProperty.Over`. Geometric morphisms induced by maps of base objects.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [Category.{0} C]
variable {P : MorphismProperty C}
variable {ι : Type u} {Z : ι → C} {X Y : C}

namespace OverChart

section

variable (P X)

/-- A chart is an object over `X` whose projection has property `P`. -/
abbrev toOver : OverChart P X ⥤ P.Over ⊤ X where
  obj U := MorphismProperty.Over.mk _ U.hom U.prop
  map f := MorphismProperty.Over.homMk f.left f.w
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev ofOver : P.Over ⊤ X ⥤ OverChart P X where
  obj U := ⟨U.left, U.hom, U.prop⟩
  map f := ⟨f.left, MorphismProperty.Over.w f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem to_of : toOver P X ⋙ ofOver P X = 𝟭 _ := rfl

theorem of_to : ofOver P X ⋙ toOver P X = 𝟭 _ := rfl

def equivalence : OverChart P X ≌ P.Over ⊤ X where
  functor := toOver P X
  inverse := ofOver P X
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp U := Category.comp_id (𝟙 ((toOver P X).obj U))

end

/-- Unit chart. -/
abbrev unit (P : MorphismProperty C) [P.ContainsIdentities] (X : C) : OverChart P X :=
  ⟨X, 𝟙 X, P.id_mem _⟩

abbrev toUnit [P.ContainsIdentities] (U : OverChart P X) : U ⟶ unit P X :=
  ⟨U.hom, Category.comp_id _⟩

/-- Composition of charts. -/
abbrev join [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    OverChart P X :=
  ⟨V.left, V.hom ≫ U.hom, P.comp_mem _ _ V.prop U.prop⟩

abbrev joinHom [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    U.join V ⟶ U :=
  ⟨V.hom, rfl⟩

theorem Hom.prop [P.HasOfPostcompProperty P] {U V : OverChart P X} (f : U ⟶ V) :
    P f.left :=
  P.of_postcomp f.left V.hom V.prop (f.w.symm ▸ U.prop)

section

variable [HasPullbacks C] [P.IsStableUnderBaseChange]

/-- Pullback of a chart. Orientation: `IsPullback` with projection onto the
old chart on top. -/
abbrev pull (U : OverChart P Y) (f : X ⟶ Y) : OverChart P X :=
  ⟨_, pullback.snd U.hom f, MorphismProperty.pullback_snd _ _ U.prop⟩

abbrev fst (U : OverChart P Y) (f : X ⟶ Y) : (U.pull f).left ⟶ U.left :=
  pullback.fst _ _

theorem isPullback (U : OverChart P Y) (f : X ⟶ Y) :
    IsPullback (U.fst f) (U.pull f).hom U.hom f :=
  IsPullback.of_hasPullback _ _

end

/-- Factor a square through a pullback chart. -/
theorem factor {U U' : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g : U.left ⟶ V.left} {g' : U'.left ⟶ V.left}
    (h : IsPullback g U.hom V.hom f) (h' : CommSq g' U'.hom V.hom f) :
    ∃ i : U' ⟶ U, i.left ≫ g = g' :=
  ⟨⟨h.lift _ _ h'.w, h.lift_snd ..⟩, h.lift_fst ..⟩

variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]

theorem refine_square_equal {U : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g g' : U.left ⟶ V.left} (h : CommSq g U.hom V.hom f) (h' : CommSq g' U.hom V.hom f)
    {p : OverPoint Z X} (x : p.Lift U.hom) (he : x.hom ≫ g = x.hom ≫ g') :
    ∃ (W : OverChart P X) (y : p.Lift W.hom) (i : W ⟶ U),
      y.res i = x ∧ i.left ≫ g = i.left ≫ g' := by
  obtain ⟨j, rfl⟩ := factor (V.isPullback f) h
  obtain ⟨j', rfl⟩ := factor (V.isPullback f) h'
  obtain ⟨W, y, i, hy, hi⟩ := OverPoint.refineEqual j j' x <| by
    refine OverPoint.Lift.ext <| (V.isPullback f).hom_ext ?_ (by simp)
    simpa [OverPoint.Lift.res] using he
  exact ⟨W, y, i, hy, by simp [← Category.assoc, ← comp_left, hi]⟩

end OverChart

namespace OverPoint.Lift

theorem cast_up {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} (x : p.Lift f) :
    (h ▸ x : q.Lift f).up = x.up := by
  cases h; rfl

@[simp] theorem res_up {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom)
    (i : U ⟶ V) : (x.res i).up = x.up.push i.left := rfl

theorem eq_cast {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} {x : p.Lift f} {y : q.Lift f}
    (hu : y.up = x.up) :
    y = h ▸ x := by
  cases h; exact up_injective hu

end OverPoint.Lift

namespace OverSite

open OverPoint

variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]

theorem site_map {U V : OverChart P X} (i : U ⟶ V) (p : OverPoint Z X) :
    (OverSite P Z X).map i p = fun x => x.res i := rfl

/-- Basis of sections for the pullback of a chart: represented by squares. -/
def squareBasis (Z : ι → C) (f : X ⟶ Y) (V : OverChart P Y) :
    Sheets.Basis (S := OverSite P Z X) (fun p => (p.push f).Lift V.hom) where
  Basic {U} s := ∃ (g : U.left ⟶ V.left) (w : CommSq g U.hom V.hom f),
    s = fun _ x => x.map w
  res i _ hs := by
    obtain ⟨g, w, rfl⟩ := hs
    exact ⟨i.left ≫ g, ⟨by rw [Category.assoc, w.w, i.w_assoc]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
  exists_basic y := by
    let h := V.isPullback f
    obtain ⟨x, hx⟩ := (Lift.map_bijective h).surjective y
    exact ⟨V.pull f, x, _, ⟨_, h.toCommSq, rfl⟩, hx⟩
  local_eq hs ht _ x he := by
    obtain ⟨g, w, rfl⟩ := hs
    obtain ⟨g', w', rfl⟩ := ht
    obtain ⟨W, y, i, hy, hi⟩ := OverChart.refine_square_equal w w' x (congrArg Lift.hom he)
    exact ⟨W, y, i, hy, fun q z => Lift.ext <| show (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _ by
      rw [Category.assoc, Category.assoc, hi]⟩

variable (P Z) in
/-- Geometric map induced by an arrow. -/
abbrev map (f : X ⟶ Y) :
    Geom (OverSite P Z X) (OverSite P Z Y) where
  pt p := p.push f
  over V := (squareBasis Z f V).generate
  map {V W} i := by
    apply (squareBasis Z f V).map
    rintro U s ⟨g, w, rfl⟩
    apply (squareBasis Z f W).good
    exact ⟨g ≫ i.left, ⟨by rw [Category.assoc, i.w, w.w]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩

@[simp] theorem map_pt (f : X ⟶ Y) (p : OverPoint Z X) :
    map P Z f p = p.push f := rfl

variable {f : X ⟶ Y} {U : OverChart P X} {V : OverChart P Y} {g : U.left ⟶ V.left}

theorem square_good (w : CommSq g U.hom V.hom f) :
    ((map P Z f).over V).Good (U := U) (fun _ x => x.map w) :=
  (squareBasis ..).good ⟨_, w, rfl⟩

def square (Z : ι → C) (w : CommSq g U.hom V.hom f) :
    ((map P Z f).over V).Sec U :=
  Sheets.mkSec _ _ (square_good w)

@[simp] theorem square_app (w : CommSq g U.hom V.hom f) (p : OverPoint Z X)
    (x : p.Lift U.hom) :
    square Z w p x = x.map w := rfl

/-- A lift of `f` to `V.left` induces a section of the inverse image chart. -/
theorem triangle_global (g : X ⟶ V.left) (w : g ≫ V.hom = f) :
    ((map P Z f).over V).Global (fun p => ⟨p.hom ≫ g, by simp [w]⟩) := by
  intro U
  have w' : CommSq (U.hom ≫ g) U.hom V.hom f := ⟨by rw [Category.assoc, w]⟩
  exact (square_good w').congr fun p x => Lift.ext (x.fac_assoc _)

/-- Tautological section `p.taut`. -/
theorem taut_global (V : OverChart P Y) :
    ((map P Z V.hom).over V).Global (fun p => p.taut V.hom) :=
  fun U => (triangle_global _ (Category.id_comp V.hom) U).congr fun _ _ =>
    Lift.ext (Category.comp_id _)

def taut (Z : ι → C) (V : OverChart P Y) :
    ((map P Z V.hom).over V).Sections :=
  Sheets.mkGlobal _ _ (taut_global V)

theorem from_over {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃g : U.left ⟶ V.left⦄ (w : CommSq g U.hom V.hom f),
      a.Good (U := U) (fun p x => m p (x.map w))) :
    ((map P Z f).over V).Map a m :=
  (squareBasis ..).map (by rintro _ _ ⟨_, w, rfl⟩; exact h w)

theorem from_pull {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {B : OverPoint Z Y → Type*} {b : Sheets (S := OverSite P Z Y) B}
    {m : ∀ p : OverPoint Z X, B (p.push f) → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃V : OverChart P Y⦄ ⦃g : U.left ⟶ V.left⦄
      (w : CommSq g U.hom V.hom f) (s : b.Sec V),
      a.Good (U := U) (fun p x => m p (s (p.push f) (x.map w)))) :
    ((map P Z f).pullSheets b).Map a m :=
  (map P Z f).from_pull fun _ s => from_over fun _ _ w => h w s

variable (P Z)

@[simp] theorem map_id :
    map P Z (𝟙 X) = Geom.id (OverSite P Z X) := by
  symm
  refine Geom.ext (fun p => (p.push_id).symm) fun U => Sheets.Good.map ?_
  have w : CommSq (𝟙 _) U.hom U.hom (𝟙 _) := ⟨by simp⟩
  exact (square_good w).congr fun p x => Lift.eq_cast _ <| by
    exact (Lift.up_map ..).trans (push_id _)

theorem map_comp {T : C} (f : X ⟶ Y) (g : Y ⟶ T) :
    map P Z (f ≫ g) = (map P Z g).comp (map P Z f) := by
  refine Geom.ext (fun p => p.push_comp f g) fun V => from_over ?_
  intro U h w
  let pb := V.isPullback g
  obtain ⟨k, rfl, hk⟩ := pb.exists_lift h (U.hom ≫ f) (by rw [w.w, Category.assoc])
  exact ((map P Z f).pull_good (square_good ⟨hk⟩) (square_good pb.toCommSq)).congr
    fun p x => Lift.eq_cast _ <| by
      rw [Lift.up_map, Lift.up_map, Lift.up_map, push_comp]

variable {P Z}

/-- Test on a single pullback square. (More explicitly, `square` for this
square is a map of sheaves bijective on stalks by `Lift.map_bijective`.) -/
theorem from_over_pullback {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : IsPullback g U.hom V.hom f)
    (hm : a.Good (U := U) (fun p x => m p (x.map h.toCommSq))) :
    ((map P Z f).over V).Map a m := by
  apply from_over
  intro U' g' w
  obtain ⟨i, rfl⟩ := OverChart.factor h w
  exact (hm.res i).congr fun p x => congrArg (m p) (Lift.ext (Category.assoc ..))

end OverSite

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.Defs
section

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

structure RingSh (S : Site.{u}) where
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)

instance fieldb148p0 : OAI.projectionType (@RingSh.instCommRing) := @RingSh.instCommRing

instance {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩

structure ModSh {S : Site.{u}} (R : RingSh.{u,v} S) where
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)

instance fieldb148p1 : OAI.projectionType (@ModSh.instAddCommGroup) := @ModSh.instAddCommGroup
instance fieldb148p2 : OAI.projectionType (@ModSh.instModule) := @ModSh.instModule

instance {S : Site.{u}} {R : RingSh.{u,v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩

namespace RingSh

variable (R : RingSh S)

abbrev Fam := S.Fam R
abbrev Raw := ∀ p, R p
abbrev Good {U : S.Obj} := R.sheets.Good (U := U)

instance : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg

/-- The regular module over a sheaf of rings. -/
abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul

end RingSh

variable {R : RingSh S}

namespace ModSh

variable (M : ModSh R)

abbrev Fam := S.Fam M
abbrev Raw := ∀ p, M p
abbrev Good {U : S.Obj} := M.sheets.Good (U := U)

instance : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg

abbrev toAbSh : AbSh S where
  stalk p := AddCommGrpCat.of (M p)
  sheets := M.sheets
  additive := by infer_instance

abbrev toSh : Sh S := ⟨_, M.sheets⟩

end ModSh

abbrev RingSh.toAbSh (R : RingSh S) := R.self.toAbSh
abbrev RingSh.toSh (R : RingSh S) := R.self.toSh

/-- Morphism of sheaves of rings on the same site. -/
structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

lemma RingSh.Hom.ext {R : RingSh S} {T : RingSh S} {u v : RingSh.Hom R T} (h0 : @u.stalk = @v.stalk) : u = v := by
  cases u; cases v; cases h0; rfl

/-- Morphism of modules over the same sheaf of rings. -/
structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

lemma ModSh.Hom.ext {M : ModSh R} {N : ModSh R} {u v : ModSh.Hom M N} (h0 : @u.stalk = @v.stalk) : u = v := by
  cases u; cases v; cases h0; rfl

namespace RingSh.Hom

variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}

instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩

def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by rfl

theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by rfl

abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end RingSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}

instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩

def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by rfl

theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by rfl

abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end ModSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R}

def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) := {
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  , add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h) }

instance : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩

instance : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩

instance : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩

instance : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩

instance : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩

instance : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩

instance : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun _ _ ↦ Hom.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl

def stalkAddHom (p : S.pt) : M.Hom N →+ (M p →ₗ[R p] N p) where
  toFun f := f p
  map_zero' := rfl
  map_add' _ _ := rfl

end ModSh.Hom

structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

lemma RingSh.Equiv.ext {R : RingSh S} {T : RingSh S} {u v : RingSh.Equiv R T} (h0 : @u.stalk = @v.stalk) : u = v := by
  cases u; cases v; cases h0; rfl

structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

lemma ModSh.Equiv.ext {M : ModSh R} {N : ModSh R} {u v : ModSh.Equiv M N} (h0 : @u.stalk = @v.stalk) : u = v := by
  cases u; cases v; cases h0; rfl

structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)

lemma ModSh.Pairing.ext {M : ModSh R} {N : ModSh R} {P : ModSh R} {u v : ModSh.Pairing M N P} (h0 : @u.stalk = @v.stalk) : u = v := by
  cases u; cases v; cases h0; rfl

instance {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩

instance {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩

instance {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.Sections
section

/-!
# Rings and modules of sections

`A.Sec U` denotes sections over a chart, `A.Sections` global sections,
`A.Over a` sections over an arbitrary sheaf of sets (= spread).
Sections can be evaluated like a function: `s p x`, where `x` is the lift of
the point `p`; for global sections use `s p ()`.

Implementation note: define bundled sheaves with `def` (preferably
`tag [implicit_reducible]`), not `abbrev` which could break typeclass synthesis
for e.g. `A.sheets.Additive`. This applies also to `AbSh`.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

variable {D : S.pt → Type*} {d : Sheets D}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}

class HasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) : Prop where
  one : a.Global 1
  mul : a.Map₂ a a (fun _ ↦ (· * ·))

class HasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B) : Prop where
  smul : a.Map₂ b b (fun _ ↦ (· • ·))

instance [∀ p, MulOneClass (A p)] {a : Sheets A} [h : a.HasMul] : a.HasSMul a :=
  ⟨h.mul⟩

variable {a : Sheets A} {b : Sheets B} {U : S.Obj}

section

variable [∀ p, SMul (A p) (B p)] [hs : a.HasSMul b]

lemma Good.smul {s : S.Fam A U} {t : S.Fam B U}
    (h : a.Good s) (h' : b.Good t) : b.Good (s • t) :=
  hs.smul h h'

lemma Global.smul {s : ∀ p, A p} {t : ∀ p, B p}
    (h : a.Global s) (h' : b.Global t) : b.Global (s • t) :=
  fun V ↦ hs.smul (h V) (h' V)

instance : SMul (d.Hom a) (d.Hom b) :=
  ⟨fun f g ↦ ⟨f.app • g.app, fun _ _ h ↦ hs.smul (f.map h) (g.map h)⟩⟩

@[simp] lemma Hom.smul_app (f : d.Hom a) (g : d.Hom b) :
    (f • g).app = f.app • g.app := rfl

end

section

variable [∀ p, One (A p)] [∀ p, Mul (A p)]

lemma global_one (a : Sheets A) [hm : a.HasMul] : a.Global 1 := hm.one

lemma good_one (a : Sheets A) [a.HasMul] (U : S.Obj) : a.Good (U := U) 1 :=
  a.global_one U

variable [hm : a.HasMul]

lemma Good.mul {s t : S.Fam A U} (h : a.Good s) (h' : a.Good t) : a.Good (s * t) :=
  hm.mul h h'

lemma Global.mul {s t} (h : a.Global s) (h' : a.Global t) : a.Global (s * t) :=
  fun V ↦ hm.mul (h V) (h' V)

instance : One (d.Hom a) := ⟨⟨1, fun _ _ _ ↦ a.good_one _⟩⟩

instance : Mul (d.Hom a) :=
  ⟨fun f g ↦ ⟨f.app * g.app, fun _ _ h ↦ (f.map h).mul (g.map h)⟩⟩

@[simp] lemma Hom.one_app : (1 : d.Hom a).app = 1 := rfl

@[simp] lemma Hom.mul_app (f g : d.Hom a) : (f * g).app = f.app * g.app := rfl

end

section

variable [∀ p, CommRing (A p)]

lemma Good.pow [a.HasMul] {s : S.Fam A U} (h : a.Good s) (n : ℕ) : a.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact a.good_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

instance [a.HasMul] : Pow (d.Hom a) ℕ :=
  ⟨fun f n ↦ ⟨f.app ^ n, fun _ _ h ↦ (f.map h).pow n⟩⟩

lemma good_natCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℕ) :
    a.Good (U := U) n := by
  simpa only [nsmul_eq_mul, mul_one] using (a.good_one U).nsmul n

lemma good_intCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℤ) :
    a.Good (U := U) n := by
  simpa only [zsmul_eq_mul, mul_one] using (a.good_one U).zsmul n

@[simp] lemma Hom.pow_app [a.HasMul] (f : d.Hom a) (n : ℕ) : (f^n).app = f.app ^ n := rfl

variable [a.Additive] [a.HasMul]

instance : NatCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_natCast _ n⟩⟩
instance : IntCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_intCast _ n⟩⟩

instance : CommRing (d.Hom a) := by
  apply Function.Injective.commRing Hom.app Hom.app_injective <;> intros <;> rfl

@[simp] lemma Hom.natCast_app (n : ℕ) : (n : d.Hom a).app = n := rfl
@[simp] lemma Hom.intCast_app (n : ℤ) : (n : d.Hom a).app = n := rfl

variable [∀ p, AddCommGroup (B p)] [∀ p, Module (A p) (B p)] [b.Additive] [a.HasSMul b]

instance : Module (d.Hom a) (d.Hom b) := {
  one_smul f := Hom.ext (one_smul (∀ p, D p → A p) f.app)
  mul_smul f g h := Hom.ext (mul_smul f.app g.app h.app)
  smul_zero f := Hom.ext (smul_zero f.app)
  smul_add f g h := Hom.ext (smul_add f.app g.app h.app)
  , add_smul f g h := Hom.ext (add_smul f.app g.app h.app)
  zero_smul f := Hom.ext (zero_smul (∀ p, D p → A p) f.app) }

end

end Sheets

variable {R : RingSh S}

instance (R : RingSh S) : R.sheets.HasMul where
  one _ := R.good_one
  mul _ _ _ := R.good_mul

instance (M : ModSh R) : R.sheets.HasSMul M.sheets where
  smul _ _ _ := M.good_smul

abbrev RingSh.Over (R : RingSh S) (d : Sheets D) := d.Hom R.sheets
abbrev RingSh.Sec (R : RingSh S) := R.sheets.Sec
abbrev RingSh.Sections (R : RingSh S) := R.sheets.Sections

abbrev ModSh.Over (M : ModSh R) (d : Sheets D) := d.Hom M.sheets
abbrev ModSh.Sec (M : ModSh R) := M.sheets.Sec
abbrev ModSh.Sections (M : ModSh R) := M.sheets.Sections

variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory

namespace RingSh

variable (R)

/-- Evaluation of sections. -/
def eval (d : Sheets D) (p : S.pt) (x : D p) : R.Over d →+* R p where
  toFun s := s p x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation on a chart. -/
abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) : R.Sec U →+* R p :=
  R.eval _ p x

/-- Precomposition of sections. -/
def pre (f : e.Hom d) : R.Over d →+* R.Over e where
  toFun s := s.comp f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def res (i : V ⟶ U) : R.Sec U →+* R.Sec V :=
  R.pre (S.yonMap i)

variable {R} {T : RingSh S}

def Hom.over (f : R.Hom T) (d : Sheets D) : R.Over d →+* T.Over d where
  toFun s := f.toSheets.comp s
  map_one' := by apply Sheets.Hom.ext; funext p v; exact map_one (f _)
  map_zero' := by apply Sheets.Hom.ext; funext p v; exact map_zero (f _)
  map_add' _ _ := by apply Sheets.Hom.ext; funext p v; exact map_add (f _) _ _
  map_mul' _ _ := by apply Sheets.Hom.ext; funext p v; exact map_mul (f _) _ _

def Hom.sec (f : R.Hom T) (U : S.Obj) : R.Sec U →+* T.Sec U := f.over _

def Hom.sections (f : R.Hom T) : R.Sections →+* T.Sections := f.over _

end RingSh

namespace ModSh

variable (M : ModSh R)

def eval (d : Sheets D) (p : S.pt) (x : D p) :
    M.Over d →ₛₗ[R.eval d p x] M p where
  toFun s := s p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) :
    M.Sec U →ₛₗ[R.germ U p x] M p :=
  M.eval _ p x

def pre (f : e.Hom d) : M.Over d →ₛₗ[R.pre f] M.Over e where
  toFun s := s.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def res (i : V ⟶ U) : M.Sec U →ₛₗ[R.res i] M.Sec V :=
  M.pre (S.yonMap i)

variable {M} {N : ModSh R}

def Hom.over (f : M.Hom N) (d : Sheets D) : M.Over d →ₗ[R.Over d] N.Over d where
  toFun s := f.toSheets.comp s
  map_add' _ _ := by apply Sheets.Hom.ext; funext p v; exact map_add (f _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext p v; exact map_smul (f _) _ _

def Hom.sec (f : M.Hom N) (U : S.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U :=
  f.over _

def Hom.sections (f : M.Hom N) : M.Sections →ₗ[R.Sections] N.Sections :=
  f.over _

end ModSh

namespace RingSh
variable (M : RingSh S)

@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl

lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl

@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl

@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl

variable {M} {N : RingSh S}

@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl

@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl

end RingSh

namespace ModSh
variable (M : ModSh R)

@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl

lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl

@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl

@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl

variable {M} {N : ModSh R}

@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl

@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl

end ModSh

instance (S : Site) (K : Type*) [CommRing K] : (Sheets.const S K).HasMul where
  one := Sheets.global_const S 1
  mul := Sheets.map₂_const S _

instance (S : Site) (K : Type*) (L : Type*) [SMul K L] :
    (Sheets.const S K).HasSMul (Sheets.const S L) where
  smul := Sheets.map₂_const S _

/-- Constant sheaf of rings. -/
abbrev RingSh.const (S : Site) (K : Type*) [CommRing K] : RingSh S where
  stalk _ := K
  sheets := Sheets.const S K
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := Sheets.good_one _ _
  good_mul := Sheets.Good.mul

abbrev ModSh.const (S : Site) (K : Type*) [CommRing K]
    (L : Type*) [AddCommGroup L] [Module K L] :
    ModSh (RingSh.const S K) where
  stalk _ := L
  instModule _ := ‹Module K L›
  sheets := Sheets.const S L
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h h' ↦ Sheets.map₂_const S (fun (x : K) (y : L) ↦ x • y) h h'

namespace RingSh.Equiv

variable {M : RingSh S} {N : RingSh S} {P : RingSh S}

def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toRingHom
  good := f.good

@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toRingHom := rfl

def refl (M : RingSh S) : M.Equiv M where
  stalk _ := RingEquiv.refl _
  good _ _ h := h

@[simp] lemma refl_stalk (p : S.pt) : refl M p = RingEquiv.refl _ := rfl

def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)

@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl

def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)

@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl

@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl

noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := RingEquiv.ofBijective (f p) (h p)
  good := f.good

def over (f : M.Equiv N) (d : Sheets D) : M.Over d ≃+* N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)

abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃+* N.Sec U :=
  f.over _

@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl

end RingSh.Equiv

namespace ModSh.Equiv

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toLinearMap
  good := f.good

@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toLinearMap := rfl

def refl (M : ModSh R) : M.Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good _ _ h := h

@[simp] lemma refl_stalk (p : S.pt) : refl M p = LinearEquiv.refl _ _ := rfl

def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)

@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl

def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)

@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl

@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl

noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := LinearEquiv.ofBijective (f p) (h p)
  good := f.good

def over (f : M.Equiv N) (d : Sheets D) : M.Over d ≃ₗ[R.Over d] N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)

abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃ₗ[R.Sec U] N.Sec U :=
  f.over _

@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl

end ModSh.Equiv

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.Map
section

/-!
# Maps of modules over ringed sites

We consider maps of modules not just on the same ringed site, but relative to
an arbitrary geometric map and compatible ring map (`RingSh.Map`). Equivalently
they are maps from the pullback module. Many arguments with pullback modules are
simpler using relative maps plus the stalkwise base change predicate
(`ModSh.Map.IsBC`, in a subsequent file).

Under composition, raw maps `M.Raw → N.Raw` simply compose. This makes it
easy to relate different composites with propositionally equal base maps,
or work with prescribed base maps with the help of `ModSh.Map.compAs`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {Z : Site}

namespace Geom

variable (f : Geom X Y) {A : Y.pt → Type*} {B : Y.pt → Type*}

theorem pull_hasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) [ha : a.HasMul] :
    (f.pullSheets a).HasMul where
  one := f.pull_global ha.one
  mul := f.pull_map₂ ha.mul

theorem pull_hasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B)
    [h : a.HasSMul b] :
    (f.pullSheets a).HasSMul (f.pullSheets b) where
  smul := f.pull_map₂ h.smul

/-- Inverse image as a sheaf of rings. -/
abbrev pullRing (R : RingSh Y) : RingSh X where
  stalk p := R (f p)
  sheets := f.pullSheets R.sheets
  good_zero := f.pull_global R.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive R.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive R.sheets).neg h
  good_one := f.pull_global R.sheets.global_one _
  good_mul := fun h h' ↦ (f.pull_hasMul R.sheets).mul h h'

/-- Inverse image as a sheaf of modules. -/
abbrev pullMod {R : RingSh Y} (M : ModSh R) : ModSh (f.pullRing R) where
  stalk p := M (f p)
  instModule p := M.instModule (f p)
  sheets := f.pullSheets M.sheets
  good_zero := f.pull_global M.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive M.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive M.sheets).neg h
  good_smul := fun h h' ↦ (f.pull_hasSMul R.sheets M.sheets).smul h h'

end Geom

variable {f : Geom X Y} {g : Geom Y Z}

/-- Ring map relative to a geometric map. -/

structure RingSh.Map (f : Geom X Y) (S : RingSh Y) (R : RingSh X) where
  stalk (p : X.pt) : S (f p) →+* R p
  good : (f.pullSheets S.sheets).Map R.sheets (fun p ↦ stalk p)

lemma RingSh.Map.ext {f : Geom X Y} {S : RingSh Y} {R : RingSh X} {u v : RingSh.Map f S R} (h0 : @u.stalk = @v.stalk) : u = v := by
  cases u; cases v; cases h0; rfl

variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

/-- Module map relative to a morphism of ringed sites. -/

structure ModSh.Map (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) where
  stalk (p : X.pt) : N (f p) →ₛₗ[φ.stalk p] M p
  good : (f.pullSheets N.sheets).Map M.sheets (fun p ↦ stalk p)

lemma ModSh.Map.ext {φ : RingSh.Map f S R} {N : ModSh S} {M : ModSh R} {u v : ModSh.Map φ N M} (h0 : @u.stalk = @v.stalk) : u = v := by
  cases u; cases v; cases h0; rfl

namespace RingSh.Map

instance : CoeFun (Map f S R) (fun _ ↦ ∀ p, S (f p) →+* R p) := ⟨stalk⟩

variable (φ : Map f S R)

abbrev toHom : (f.pullRing S).Hom R where
  stalk := φ
  good := φ.good

abbrev ofHom (h : (f.pullRing S).Hom R) : Map f S R where
  stalk := h
  good := h.good

def rawMap : S.Raw →+* R.Raw where
  toFun s p := φ p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (φ p) _ _
  map_mul' _ _ := funext fun p ↦ map_mul (φ p) _ _
  map_zero' := funext fun p ↦ map_zero (φ p)
  map_one' := funext fun p ↦ map_one (φ p)

lemma rawMap_apply (s : S.Raw) (p : X.pt) : φ.rawMap s p = φ p (s (f p)) := rfl

/-- Stalk map with specified target point. -/
def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) : S q →+* R p :=
  h ▸ φ p

lemma stalk'_rfl (p : X.pt) : φ.stalk' p _ rfl = φ p := rfl

lemma rawMap_apply' (s : S.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    φ.rawMap s p = φ.stalk' p q h (s q) := by
  subst q; rfl

lemma ext_raw {φ ψ : Map f S R} (h : ∀ s, φ.rawMap s = ψ.rawMap s) : φ = ψ := by
  classical
  apply Map.ext; funext p; ext v
  let s := Function.update (0 : S.Raw) (f p) v
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p

def comp (ψ : Map g T S) : Map (g.comp f) T R where
  stalk p := (φ p).comp (ψ (f p))
  good := ψ.good.pull_trans φ.good

lemma comp_stalk (ψ : Map g T S) (p : X.pt) :
    φ.comp ψ p = (φ p).comp (ψ (f p)) := rfl

@[simp] lemma comp_rawMap_apply (ψ : Map g T S) (s : T.Raw) :
    (φ.comp ψ).rawMap s = φ.rawMap (ψ.rawMap s) := rfl

def castBase {f' : Geom X Y} (e : f = f') : Map f' S R := e ▸ φ

@[simp] lemma castBase_rawMap {f' : Geom X Y} (e : f = f') :
    (φ.castBase e).rawMap = φ.rawMap := by
  subst f'; rfl

def ofId {T : RingSh X} (h : T.Hom R) : Map (Geom.id X) T R where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good

def toId {T : RingSh X} (h : Map (Geom.id X) T R) : T.Hom R where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he

def id (R : RingSh X) : Map (Geom.id X) R R := ofId (Hom.id R)

@[simp] lemma id_rawMap : (id R).rawMap = RingHom.id R.Raw := rfl

/-- Canonical ring map into the inverse image. -/
def pull (f : Geom X Y) (S : RingSh Y) : Map f S (f.pullRing S) :=
  ofHom (Hom.id _)

end RingSh.Map

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

instance : CoeFun (Map φ N M) (fun _ ↦ ∀ p, N (f p) →ₛₗ[φ p] M p) := ⟨stalk⟩

variable (u : Map φ N M)

def rawMap : N.Raw →ₛₗ[φ.rawMap] M.Raw where
  toFun s p := u p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (u p) _ _
  map_smul' _ _ := funext fun p ↦ (u p).map_smulₛₗ _ _

lemma rawMap_apply (s : N.Raw) (p : X.pt) : u.rawMap s p = u p (s (f p)) := rfl

/-- Stalk map with specified target point. -/
def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) :
    N q →ₛₗ[φ.stalk' p q h] M p := by
  subst q; exact u p

lemma stalk'_rfl (p : X.pt) : u.stalk' p _ rfl = u p := rfl

lemma rawMap_apply' (s : N.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    u.rawMap s p = u.stalk' p q h (s q) := by
  subst q; rfl

lemma ext_raw {u v : Map φ N M} (h : ∀ s, u.rawMap s = v.rawMap s) : u = v := by
  classical
  apply Map.ext; funext p; ext w
  let s := Function.update (0 : N.Raw) (f p) w
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p

def comp (v : Map ψ P N) : Map (φ.comp ψ) P M where
  stalk p := by
    letI : RingHomCompTriple (ψ (f p)) (φ p) ((φ p).comp (ψ (f p))) := ⟨rfl⟩
    exact (LinearMap.comp (σ₁₃ := (φ p).comp (ψ (f p))) (u p) (v (f p)) :
      P (g (f p)) →ₛₗ[(φ p).comp (ψ (f p))] M p)
  good := v.good.pull_trans u.good

lemma comp_stalk_apply (v : Map ψ P N) (p : X.pt) (s : P (g (f p))) :
    u.comp v p s = u p (v (f p) s) := rfl

@[simp] lemma comp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.comp v).rawMap s = u.rawMap (v.rawMap s) := rfl

/-- Reinterpret over any equal base. -/
def castBase {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) : Map φ' N M := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  exact u

@[simp] lemma castBase_rawMap_apply {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) (s : N.Raw) :
    (u.castBase φ' e h).rawMap s = u.rawMap s := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  rfl

/-- Compose, specifying the base ring map to use. -/
def compAs (v : Map ψ P N) {g' : Geom X Z} (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) :
    Map χ P M :=
  (u.comp v).castBase χ e h

@[simp] lemma compAs_rawMap_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) (s : P.Raw) :
    (u.compAs v χ e h).rawMap s = u.rawMap (v.rawMap s) :=
  (u.comp v).castBase_rawMap_apply χ e h s

lemma stalk'_eq_of_rawMap {f' : Geom X Y} {φ' : RingSh.Map f' S R}
    (u' : Map φ' N M) (h : ∀ s, u.rawMap s = u'.rawMap s)
    (p : X.pt) (q : Y.pt) (e : f p = q) (e' : f' p = q) (s : N q) :
    u.stalk' p q e s = u'.stalk' p q e' s := by
  classical
  let t := Function.update (0 : N.Raw) q s
  have H := congrFun (h t) p
  rw [u.rawMap_apply' _ _ _ e, u'.rawMap_apply' _ _ _ e'] at H
  simpa only [t, Function.update_self] using H

lemma comp_stalk'_apply (v : Map ψ P N) (p : X.pt) (q : Y.pt) (r : Z.pt)
    (e : f p = q) (e' : g q = r) (s : P r) :
    (u.comp v).stalk' p r ((congrArg g e).trans e') s =
      u.stalk' p q e (v.stalk' q r e' s) := by
  subst q r; rfl

lemma compAs_stalk'_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s))
    (p : X.pt) (q : Y.pt) (r : Z.pt) (e₁ : f p = q) (e₂ : g q = r) (s : P r) :
    (u.compAs v χ e h).stalk' p r (by rw [← e, Geom.comp_pt, e₁, e₂]) s =
      u.stalk' p q e₁ (v.stalk' q r e₂ s) := by
  rw [← u.comp_stalk'_apply]
  exact stalk'_eq_of_rawMap _ _ (u.compAs_rawMap_apply v χ e h) _ _ _ _ _

def precomp {N' : ModSh S} (h : N'.Hom N) : Map φ N' M where
  stalk p := (u p).comp (h (f p))
  good := u.good.comp (f.pull_map h.good)

def postcomp {M' : ModSh R} (h : M.Hom M') : Map φ N M' where
  stalk p := (h p).comp (u p)
  good := h.good.comp u.good

@[simp] lemma precomp_stalk {N' : ModSh S} (h : N'.Hom N) (p : X.pt) :
    u.precomp h p = (u p).comp (h (f p)) := rfl
@[simp] lemma postcomp_stalk {M' : ModSh R} (h : M.Hom M') (p : X.pt) :
    u.postcomp h p = (h p).comp (u p) := rfl
@[simp] lemma precomp_rawMap_apply {N' : ModSh S} (h : N'.Hom N) (s : N'.Raw) :
    (u.precomp h).rawMap s = u.rawMap (h.rawMap s) := rfl
@[simp] lemma postcomp_rawMap_apply {M' : ModSh R} (h : M.Hom M') (s : N.Raw) :
    (u.postcomp h).rawMap s = h.rawMap (u.rawMap s) := rfl

def pull (f : Geom X Y) (N : ModSh S) :
    Map (RingSh.Map.pull f S) N (f.pullMod N) where
  stalk p := (LinearMap.id : N (f p) →ₗ[S (f p)] N (f p))
  good := Sheets.Map.id _

variable {M' : ModSh R}

def ofId (h : M.Hom M') : Map (RingSh.Map.id R) M M' where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good

def toId (h : Map (RingSh.Map.id R) M M') : M.Hom M' where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he

def id (M : ModSh R) : Map (RingSh.Map.id R) M M := ofId (Hom.id M)

@[simp] lemma id_rawMap_apply (s : M.Raw) : (id M).rawMap s = s := rfl

end ModSh.Map

section Sections

variable {D : X.pt → Type*} {E : Y.pt → Type*}
  {d : Sheets D} {e : Sheets E}

namespace RingSh.Map

variable (φ)

def over (h : d.Hom (f.pullSheets e)) : S.Over e →+* R.Over d where
  toFun s := {
    app p x := φ p (s (f p) (h p x))
    map := φ.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by apply Sheets.Hom.ext; funext p v; exact map_add (φ _) _ _
  map_mul' _ _ := by apply Sheets.Hom.ext; funext p v; exact map_mul (φ _) _ _
  map_one' := by apply Sheets.Hom.ext; funext p v; exact map_one (φ _)
  map_zero' := by apply Sheets.Hom.ext; funext p v; exact map_zero (φ _)

def sections : S.Sections →+* R.Sections :=
  φ.over {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }

@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : S.Over e) (p : X.pt) (x : D p) :
    φ.over h s p x = φ p (s (f p) (h p x)) := rfl

@[simp] lemma sections_apply (s : S.Sections) (p : X.pt) (x : Unit) :
    φ.sections s p x = φ p (s (f p) x) := rfl

end RingSh.Map

namespace ModSh.Map

variable (u : Map φ N M)

def over (h : d.Hom (f.pullSheets e)) :
    N.Over e →ₛₗ[φ.over h] M.Over d where
  toFun s := {
    app p x := u p (s (f p) (h p x))
    map := u.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by apply Sheets.Hom.ext; funext p v; exact map_add (u _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext p v; exact LinearMap.map_smulₛₗ (u _) _ _

def sections : N.Sections →ₛₗ[φ.sections] M.Sections :=
  u.over (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }

@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : N.Over e) (p : X.pt) (x : D p) :
    u.over h s p x = u p (s (f p) (h p x)) := rfl

@[simp] lemma sections_apply (s : N.Sections) (p : X.pt) (x : Unit) :
    u.sections s p x = u p (s (f p) x) := rfl

end ModSh.Map

variable {U : X.Obj} {V : Y.Obj}

def RingSh.Map.sec (φ : RingSh.Map f S R) (h : (f.over V).Sec U) :
    S.Sec V →+* R.Sec U :=
  φ.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }

def ModSh.Map.sec (u : ModSh.Map φ N M) (h : (f.over V).Sec U) :
    N.Sec V →ₛₗ[φ.sec h] M.Sec U :=
  u.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }

@[simp] lemma RingSh.Map.sec_apply (φ : RingSh.Map f S R) (h : (f.over V).Sec U)
    (s : S.Sec V) (p : X.pt) (x : X.ptOver U p) :
    φ.sec h s p x = φ p (s (f p) (h p x)) := rfl

@[simp] lemma ModSh.Map.sec_apply (u : ModSh.Map φ N M) (h : (f.over V).Sec U)
    (s : N.Sec V) (p : X.pt) (x : X.ptOver U p) :
    u.sec h s p x = u p (s (f p) (h p x)) := rfl

end Sections

end OAI.NumberTheory.Transcendence

end
end
end
