import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part014Linear

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.Push
section

/-!
# Direct image

For a geometric morphism `f`, `f.pushSheets a` on `f.Push a`.
Elements are represented by sections over inverse images of charts.
We give operations, adjunction, additivity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {p : S.pt} {U V : S.Obj}

lemma exists_sec (a : Sheets A) (x : A p) :
    ∃ (U : S.Obj) (y : S.ptOver U p) (s : a.Sec U), s p y = x := by
  obtain ⟨U,y,s,hs,e⟩ := a.exists_good x
  exact ⟨U,y,a.mkSec s hs,e⟩

lemma exists_sec_over (a : Sheets A) (x : S.ptOver U p) (t : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : a.Sec V, s p y = t := by
  obtain ⟨V,y,i,e,s,hs,e'⟩ := a.exists_good_over x t
  exact ⟨V,y,i,e,a.mkSec s hs,e'⟩

lemma local_res_eq (x : S.ptOver U p) (s t : a.Sec U) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ s.res i = t.res i := by
  obtain ⟨V,y,i,e,h⟩ := a.local_eq s.good t.good x h
  exact ⟨V,y,i,e,by apply Sheets.Hom.ext; funext q x; apply h⟩

section

variable {Z : Type*}
variable (g : ∀ U, S.ptOver U p → a.Sec U → Z)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
  g V y (s.res i) = g U (S.map i p y) s)
include h

lemma exists_secLift (v : A p) :
    ∃ z, ∀ U x (s : a.Sec U), s p x = v → z = g U x s := by
  obtain ⟨U,x,s,rfl⟩ := a.exists_sec v
  refine ⟨g U x s, fun V y t he => ?_⟩
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← h, ← h]
  obtain ⟨W',z',k,rfl,e⟩ := local_res_eq z (s.res i) (t.res j) he.symm
  rw [← h, ← h, e]

def secLift (v : A p) : Z := (exists_secLift g h v).choose

lemma secLift_app (x : S.ptOver U p) (s : a.Sec U) :
    secLift g h (s p x) = g U x s :=
  (exists_secLift g h _).choose_spec _ _ _ rfl

end

variable (g : ∀ U, a.Sec U → b.Sec U)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) s, g V (s.res i) = (g U s).res i)

/-- Natural transformations define maps. -/
def ofCharts : a.Hom b where
  app p := secLift (fun U x s => g U s p x)
    (fun _ _ i _ _ => by rw [h]; rfl)
  map _ s hs := (g _ (a.mkSec s hs)).good.congr fun _ x =>
    by symm; exact secLift_app _ _ x (a.mkSec s hs)

lemma ofCharts_app (x : S.ptOver U p) (s : a.Sec U) :
    ofCharts g h p (s p x) = g U s p x :=
  by simp [ofCharts, secLift_app]

lemma ofCharts_comp (s : a.Sec U) :
    (ofCharts g h).comp s = g U s := by apply Sheets.Hom.ext; funext q x; exact ofCharts_app g h _ _

end Sheets

namespace Geom

universe u v w

variable {S : Site.{u}} {T : Site.{v}} (f : Geom S T)
variable {A : S.pt → Type w} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}

def pushSetsPre (a : Sheets A) : T.Objᵒᵖ ⥤ Type (max u w) where
  obj U := (f.over U.unop).Hom a
  map i := ↾(fun s => s.comp (f.overHom i.unop))
  map_id U := by
    ext s; apply Sheets.Hom.ext; funext p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s; apply Sheets.Hom.ext; funext p x
    exact congrArg (s p) (T.map_comp ..)

def Push (a : Sheets A) (q : T.pt) : Type (max u v w) :=
  T.Stalk (f.pushSetsPre a) q

def pushSheets (a : Sheets A) : Sheets (f.Push a) :=
  T.assocSheets (f.pushSetsPre a)

abbrev pushSh (A : Sh S) : Sh T :=
  ⟨_, f.pushSheets A.sheets⟩

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

def pushGerm (x : T.ptOver U q) (s : (f.over U).Hom a) : f.Push a q :=
  T.germ (f.pushSetsPre a) x s

lemma pushGerm_res (i : V ⟶ U) (y : T.ptOver V q) (s : (f.over U).Hom a) :
    f.pushGerm y (s.comp (f.overHom i)) = f.pushGerm (T.map i q y) s :=
  T.germ_map (f.pushSetsPre a) i y s

lemma pushGerm_eq (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x s = f.pushGerm x t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (i : V ⟶ U), T.map i q y = x ∧
        s.comp (f.overHom i) = t.comp (f.overHom i) :=
  T.germ_eq (f.pushSetsPre a) x s t

lemma pushGerm_surj (z : f.Push a q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a), f.pushGerm x s = z :=
  T.germ_surj (f.pushSetsPre a) z

lemma pushGerm_surj₂ (z : f.Push a q) (z' : f.Push b q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' :=
  T.germ_surj₂ (f.pushSetsPre a) (f.pushSetsPre b) z z'

lemma pushGerm_surj₃ (z : f.Push a q) (z' : f.Push b q) (z'' : f.Push c q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b)
      (u : (f.over U).Hom c),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' ∧ f.pushGerm x u = z'' :=
  T.germ_surj₃ (f.pushSetsPre a) (f.pushSetsPre b) (f.pushSetsPre c) z z' z''

lemma pushGerm_good (s : (f.over U).Hom a) :
    (f.pushSheets a).Good (fun _ x => f.pushGerm x s) :=
  T.germ_good (f.pushSetsPre a) s

def pushSec (s : (f.over U).Hom a) : (f.pushSheets a).Sec U :=
  Sheets.mkSec _ _ (f.pushGerm_good s)

@[simp] lemma pushSec_app (s : (f.over U).Hom a) (x : T.ptOver U q) :
    f.pushSec s q x = f.pushGerm x s := rfl

def pushLift {Z : Type*} (g : ∀ U, T.ptOver U q → (f.over U).Hom a → Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s, g V y (s.comp (f.overHom i)) = g U (T.map i q y) s) :
    f.Push a q → Z :=
  T.germLift (f.pushSetsPre a) g h

lemma pushLift_germ {Z : Type*} (g : ∀ U, T.ptOver U q → (f.over U).Hom a → Z)
    (h) (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushLift g h (f.pushGerm x s) = g U x s := rfl

def counit (a : Sheets A) : (f.pullSheets (f.pushSheets a)).Hom a where
  app p := f.pushLift (fun _ x s => s p x) (by intros; rfl)
  map := T.pull_assoc_map (f.pushSetsPre a) f (fun U (s : (f.over U).Hom a) => s.map)

lemma counit_germ (x : T.ptOver U (f p)) (s : (f.over U).Hom a) :
    f.counit a p (f.pushGerm x s) = s p x := rfl

variable {D : T.pt → Type*} {d : Sheets D}

def transpose (s : (f.pullSheets d).Hom a) : d.Hom (f.pushSheets a) :=
  Sheets.ofCharts (fun _ t => f.pushSec (s.comp (f.pullSec t)))
    (fun _ _ i t => by
      apply Sheets.Hom.ext; funext q x; exact f.pushGerm_res i _ (s.comp (f.pullSec t)))

lemma transpose_app (s : (f.pullSheets d).Hom a) (x : T.ptOver U q) (t : d.Sec U) :
    f.transpose s q (t q x) = f.pushGerm x (s.comp (f.pullSec t)) := by
  rw [transpose, Sheets.ofCharts_app]
  rfl

lemma counit_transpose (s : (f.pullSheets d).Hom a) (p : S.pt) (x : D (f p)) :
    f.counit a p (f.transpose s (f p) x) = s p x := by
  obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
  rw [transpose_app]
  rfl

lemma transpose_counit (a : Sheets A) :
    f.transpose (f.counit a) = (f.pushSheets a).id := by
  apply Sheets.Hom.ext; funext q x
  obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj x
  exact f.transpose_app _ x (f.pushSec s)

def fromPushSec (s : (f.pushSheets a).Sec U) : (f.over U).Hom a :=
  (f.counit a).comp (f.pullSec s)

@[simp] lemma fromPushSec_pushSec (s : (f.over U).Hom a) :
    f.fromPushSec (f.pushSec s) = s := rfl

lemma pushGerm_fromPushSec (x : T.ptOver U q) (s : (f.pushSheets a).Sec U) :
    f.pushGerm x (f.fromPushSec s) = s q x := by
  have h := f.transpose_app (f.counit a) x s
  rw [transpose_counit] at h
  exact h.symm

@[simp] lemma pushSec_fromPushSec (s : (f.pushSheets a).Sec U) :
    f.pushSec (f.fromPushSec s) = s := by
  apply Sheets.Hom.ext; funext q x; exact f.pushGerm_fromPushSec ..

def adj (d : Sheets D) (a : Sheets A) :
    (f.pullSheets d).Hom a ≃ d.Hom (f.pushSheets a) where
  toFun := f.transpose
  invFun s := (f.counit a).comp (f.pullHom s)
  left_inv _ := by apply Sheets.Hom.ext; funext q x; exact f.counit_transpose ..
  right_inv s := by
    apply Sheets.Hom.ext; funext q x
    obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
    rw [transpose_app]
    exact f.pushGerm_fromPushSec x (s.comp t)

lemma push_ext {u v : d.Hom (f.pushSheets a)}
    (h : ∀ p x, f.counit a p (u (f p) x) = f.counit a p (v (f p) x)) : u = v :=
  (f.adj d a).symm.injective (Sheets.Hom.ext (funext fun p => funext (h p)))

lemma transpose_unique (s : (f.pullSheets d).Hom a) (t : d.Hom (f.pushSheets a))
    (h : ∀ p x, f.counit a p (t (f p) x) = s p x) :
    f.transpose s = t :=
  f.push_ext (by simp [h, counit_transpose])

def pushHom (u : a.Hom b) : (f.pushSheets a).Hom (f.pushSheets b) where
  app _ := f.pushLift (fun _ x s => f.pushGerm x (u.comp s))
    (fun _ _ i _ s => f.pushGerm_res i _ (u.comp s))
  map := T.assoc_map (f.pushSetsPre a) (fun _ s => f.pushGerm_good (u.comp s))

lemma pushHom_germ (u : a.Hom b) (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushHom u q (f.pushGerm x s) = f.pushGerm x (u.comp s) := rfl

lemma counit_pushHom (u : a.Hom b) (z : f.Push a (f p)) :
    f.counit b p (f.pushHom u (f p) z) = u p (f.counit a p z) := by
  obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj z
  rfl

lemma pushHom_id : f.pushHom (Sheets.id a) = Sheets.id (f.pushSheets a) :=
  f.push_ext fun _ _ => f.counit_pushHom ..

lemma pushHom_comp (v : b.Hom c) (u : a.Hom b) :
    f.pushHom (v.comp u) = (f.pushHom v).comp (f.pushHom u) := by
  apply f.push_ext
  simp [counit_pushHom]

def pushGlobal {s : ∀ p, A p} (h : a.Global s) : (f.pushSheets a).Sections :=
  f.transpose ⟨fun p _ => s p, fun _ _ _ => h _⟩

lemma pushGlobal_app {s : ∀ p, A p} (h : a.Global s) (x : T.ptOver U q) :
    f.pushGlobal h q () =
      f.pushGerm x ⟨fun p _ => s p, fun _ _ _ => h _⟩ :=
  f.transpose_app _ x ((Sheets.const T Unit).mkSec _ (Sheets.global_const T () U))

end Geom

namespace Sheets

def Map₂.post {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)
    {D : S.pt → Type*} {d : Sheets D}
    (s : d.Hom a) (t : d.Hom b) : d.Hom c :=
  ⟨fun p x => m p (s p x) (t p x), fun _ _ hu => h (s.map hu) (t.map hu)⟩

end Sheets

namespace Geom

variable (f : Geom S T)
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {p : S.pt} {q : T.pt}

section

variable {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)

def pushOp₂ (q : T.pt) : f.Push a q → f.Push b q → f.Push c q :=
  T.germLift₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ x s t => f.pushGerm x (h.post s t))
    (fun _ _ i y s t => f.pushGerm_res i y (h.post s t))

lemma pushOp₂_germ (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b) :
    f.pushOp₂ h q (f.pushGerm x s) (f.pushGerm x t) = f.pushGerm x (h.post s t) := by
  erw [pushOp₂, pushGerm, pushGerm, Site.germLift₂_germ]

lemma map_pushOp₂ : (f.pushSheets a).Map₂ (f.pushSheets b) (f.pushSheets c) (f.pushOp₂ h) :=
  T.assoc_map₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ s t => (f.pushGerm_good (h.post s t)).congr (fun _ x => (f.pushOp₂_germ h x s t).symm))

lemma counit_pushOp₂ (x : f.Push a (f p)) (y : f.Push b (f p)) :
    f.counit c p (f.pushOp₂ h (f p) x y) = m p (f.counit a p x) (f.counit b p y) := by
  obtain ⟨U,x,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [pushOp₂_germ]
  rfl

end

section

variable [∀ p, AddCommGroup (A p)]

abbrev pushAbPre (a : Sheets A) [a.Additive] : T.Objᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ((f.over U.unop).Hom a)
  map i := AddCommGrpCat.ofHom {
    toFun := fun s => s.comp (f.overHom i.unop)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_id U := by
    ext s; apply Sheets.Hom.ext; funext p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s; apply Sheets.Hom.ext; funext p x
    exact congrArg (s p) (T.map_comp ..)

variable [ha : a.Additive]

instance : AddCommGroup (f.Push a q) :=
  let x := (T.inhabited q).choose_spec.some
  { (inferInstance : AddCommGroup (T.AbStalk (f.pushAbPre a) q)) with
    zero := f.pushGerm x 0
    add := f.pushOp₂ (a := a) (b := a) (c := a) ha.add q
    neg := f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q
    sub := fun y z =>
      f.pushOp₂ (a := a) (b := a) (c := a) ha.add q y
        (f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q z)
    nsmul := fun n => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar n⟩ q
    zsmul := fun z => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar z⟩ q }

instance : (f.pushSheets a).Additive :=
  (T.assocAb (f.pushAbPre a)).additive

def pushGermAdd (x : T.ptOver U q) : (f.over U).Hom a →+ f.Push a q :=
  T.abGerm (f.pushAbPre a) x

@[simp] lemma pushGermAdd_apply (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushGermAdd x s = f.pushGerm x s := rfl

@[simp] lemma pushGerm_zero (x : T.ptOver U q) :
    f.pushGerm (a := a) x 0 = 0 := map_zero (f.pushGermAdd x)

@[simp] lemma pushGerm_add (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x (s+t) = f.pushGerm x s + f.pushGerm x t :=
  map_add (f.pushGermAdd x) s t

@[simp] lemma pushGerm_neg (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushGerm x (-s) = -f.pushGerm x s := rfl

@[simp] lemma pushGerm_sub (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x (s-t) = f.pushGerm x s - f.pushGerm x t :=
  map_sub (f.pushGermAdd x) s t

@[simp] lemma counit_zero (p : S.pt) : f.counit a p 0 = 0 := by
  obtain ⟨U,⟨x⟩⟩ := T.inhabited (f p)
  rw [← f.pushGerm_zero x]
  rfl

@[simp] lemma counit_add (x y : f.Push a (f p)) :
    f.counit a p (x+y) = f.counit a p x + f.counit a p y := by
  obtain ⟨U,z,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [← pushGerm_add]
  rfl

def counitAdd (p : S.pt) : f.Push a (f p) →+ A p :=
  ⟨⟨f.counit a p, f.counit_zero p⟩, f.counit_add⟩

@[simp] lemma counitAdd_apply (x : f.Push a (f p)) :
    f.counitAdd p x = f.counit a p x := rfl

variable {D : T.pt → Type*} {d : Sheets D}

@[simp] lemma transpose_zero : f.transpose (0 : (f.pullSheets d).Hom a) = 0 :=
  f.transpose_unique _ _ (fun p _ => f.counit_zero p)

@[simp] lemma transpose_add (s t : (f.pullSheets d).Hom a) :
    f.transpose (s+t) = f.transpose s + f.transpose t :=
  f.transpose_unique _ _ (by simp [counit_transpose])

def adjAdd (d : Sheets D) (a : Sheets A) [a.Additive] :
    (f.pullSheets d).Hom a ≃+ d.Hom (f.pushSheets a) where
  toEquiv := f.adj d a
  map_add' := f.transpose_add

variable {K : Type*} [Ring K] [∀ p, Module K (A p)] [a.HasScalar K]

instance (priority := low) : Module K (f.Push a q) :=
  letI : ∀ U, Module K ((f.pushAbPre a).obj U) :=
    fun U => (inferInstance : Module K ((f.over U.unop).Hom a))
  { T.abModule (f.pushAbPre a) (fun _ _ _ _ _ => rfl) q with
    smul := fun r => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar r⟩ q }

@[simp] lemma pushGerm_scalar (x : T.ptOver U q) (r : K) (s : (f.over U).Hom a) :
    f.pushGerm x (r • s) = r • f.pushGerm x s := rfl

instance : (f.pushSheets a).HasScalar K where
  map r := T.assoc_map (f.pushSetsPre a)
    (fun U (s : (f.over U).Hom a) => f.pushGerm_good (r • s))

@[simp] lemma counit_scalar (x : f.Push a (f p)) (r : K) :
    f.counit a p (r • x) = r • f.counit a p x := by
  obtain ⟨U,z,s,rfl⟩ := f.pushGerm_surj x
  rfl

@[simp] lemma transpose_scalar (s : (f.pullSheets d).Hom a) (r : K) :
    f.transpose (r • s) = r • f.transpose s :=
  f.transpose_unique _ _ (by simp [Sheets.Hom.scalar_app, counit_transpose])

end

abbrev pushAb (A : AbSh S) : AbSh T where
  stalk q := AddCommGrpCat.of (f.Push A.sheets q)
  sheets := f.pushSheets A.sheets
  additive := inferInstance

instance scalarPushAb {K : Type*} [Ring K] (A : AbSh S) [A.Scalar K] :
    (f.pushAb A).Scalar K where
  inst q := (inferInstance : Module K (f.Push A.sheets q))
  map r := (f.pushSheets A.sheets).map_scalar r

def counitAb (A : AbSh S) : (f.pullAb (f.pushAb A)).Hom A where
  app p := f.counitAdd p
  map := (f.counit A.sheets).map

section

variable {A : AbSh S} {B : AbSh S}

def pushAbHom (u : A.Hom B) : (f.pushAb A).Hom (f.pushAb B) where
  app q := T.abGermLift (f.pushAbPre A.sheets)
    (fun _ x =>
      (f.pushGermAdd x).comp {
        toFun := fun s => (⟨_,u.map⟩ : A.sheets.Hom B.sheets).comp s
        map_zero' := by apply Sheets.Hom.ext; funext q x; exact map_zero (u.app _)
        map_add' := by intros; apply Sheets.Hom.ext; funext q x; exact map_add (u.app _) _ _ })
    (fun _ _ i y s => f.pushGerm_res i y ((⟨_,u.map⟩ : A.sheets.Hom B.sheets).comp s))
  map := (f.pushHom (a := A.sheets) (b := B.sheets) ⟨_,u.map⟩).map

end

end Geom

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.PushCx
section

/-!
# Direct image of complexes

`f.pushCx`: Termwise direct image.
`f.counitCx A`: the arrow from that to A over f.
`f.pushSection A U`: identifies sections of push with sections of A.
The counit is universal, also in the fibered sense
(`f.intoPush`, `f.intoPush_ext`).
This gives the strictly functorial `Arrow.push` over a commuting square.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace Geom

variable (f : Geom S T)

def pushCx (A : CxSh S) : CxSh T where
  stalk q := {
    E i := (f.pushAb (A.term i)).stalk q
    d h := (f.pushAbHom (A.d h)).app q
    d_d {i j k} h h' t := by
      obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj (a := A.sheets i) t
      change f.pushGerm (a := A.sheets k) x
        ((A.sectionCx (f.overSh U)).d h' ((A.sectionCx (f.overSh U)).d h s)) = _
      rw [Cx.d_d]
      exact f.pushGerm_zero _ }
  sheets i := f.pushSheets (A.sheets i)
  additive i := show (f.pushSheets (A.sheets i)).Additive from inferInstance
  d_map h := (f.pushAbHom (A.d h)).map

section
variable (A : CxSh S)

/-- Restriction to the source. -/
abbrev counitCx : (f.pushCx A).Arrow A where
  base := f
  app p := {
    f i := f.counitAdd (a := A.sheets i) p
    comm {i j} h x := by
      obtain ⟨U,z,s,rfl⟩ := f.pushGerm_surj (a := A.sheets i) x
      rfl }
  map i := (f.counit (A.sheets i)).map

def pushSection (U : Sh T) :
    (OAI.NumberTheory.Transcendence.Cx.Hom ((f.pushCx A).sectionCx U) (A.sectionCx (f.pullSh U))) :=
  (f.counitCx A).onSection (.canonical f U)

lemma pushSection_bijective (U : Sh T) (i : ℤ) :
    Function.Bijective ((f.pushSection A U).f i) :=
  (f.adj U.sheets (A.sheets i)).symm.bijective

def pushGlobalCx : (OAI.NumberTheory.Transcendence.Cx.Hom ((f.pushCx A).globalCx) (A.globalCx)) :=
  (f.counitCx A).onSection (.unit f _)

lemma pushGlobalCx_bijective (i : ℤ) :
    Function.Bijective ((f.pushGlobalCx A).f i) := by
  let c : (f.pullSh (Sh.const T Unit)).Hom (Sh.const S Unit) :=
    ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const S () _⟩
  let d : (Sh.const S Unit).Hom (f.pullSh (Sh.const T Unit)) :=
    (Sh.Piece.unit f (Sh.const S Unit)).hom
  have b : Function.Bijective ((A.res d).f i) :=
    Function.bijective_iff_has_inverse.mpr ⟨(A.res c).f i, fun _ => rfl, fun _ => rfl⟩
  exact b.comp (f.pushSection_bijective A _ i)

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

def pushCxGerm (x : T.ptOver U q) :
    (OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx (f.overSh U)) ((f.pushCx A).stalk q)) where
  f i := f.pushGermAdd (a := A.sheets i) x
  comm _ _ := rfl

lemma counitCx_germ (x : T.ptOver U (f p)) :
    ((f.counitCx A).app p).comp (f.pushCxGerm A x) = A.sectionEval (f.overSh U) p x :=
  Cx.Hom.ext fun _ _ => rfl

lemma pushCxGerm_res (g : V ⟶ U) (y : T.ptOver V q) (i s) :
    (f.pushCxGerm A y).f i ((A.res (f.overHom g)).f i s) =
      (f.pushCxGerm A (T.map g q y)).f i s :=
  f.pushGerm_res (a := A.sheets i) g y s

lemma pushCxGerm_surj (i : ℤ) (t : ((f.pushCx A).stalk q).E i) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (A.sectionCx (f.overSh U)).E i),
      (f.pushCxGerm A x).f i s = t :=
  f.pushGerm_surj (a := A.sheets i) t

lemma pushCxGerm_eq (x : T.ptOver U q) (i s t) :
    (f.pushCxGerm A x).f i s = (f.pushCxGerm A x).f i t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (g : V ⟶ U), T.map g q y = x ∧
        (A.res (f.overHom g)).f i s = (A.res (f.overHom g)).f i t :=
  f.pushGerm_eq (a := A.sheets i) x s t

variable [A.Scalar K]

instance : (f.pushCx A).Scalar K where
  scalar q := {
    inst i := (inferInstance : Module K (f.Push (A.sheets i) q))
    d_smul h r t := by
      obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A _ t
      change (f.pushCxGerm A x).f _ ((A.sectionCx _).d h (r • s)) =
        (f.pushCxGerm A x).f _ (r • (A.sectionCx _).d h s)
      rw [Cx.d_smul] }
  map i r := (f.pushSheets (A.sheets i)).map_scalar r

lemma counitCx_linear : (f.counitCx A).Linear K :=
  fun _ i _ _ => f.counit_scalar (a := A.sheets i) ..

lemma pushCxGerm_linear (x : T.ptOver U q) :
    (f.pushCxGerm A x).Linear K :=
  fun _ _ _ => rfl

lemma pushSection_linear (U : Sh T) : (f.pushSection A U).Linear K :=
  (f.counitCx_linear (K := K) A).onSection _

lemma pushGlobalCx_linear : (f.pushGlobalCx A).Linear K :=
  (f.counitCx_linear (K := K) A).onSection _

end

end Geom

namespace CxSh

variable (B : CxSh T)
variable {U V : T.Obj} {q : T.pt}

abbrev chartCx (U : T.Obj) := B.sectionCx (T.yon U)

def chartEval (x : T.ptOver U q) : (OAI.NumberTheory.Transcendence.Cx.Hom (B.chartCx U) (B.stalk q)) :=
  B.sectionEval (T.yon U) q x

def chartRes (g : V ⟶ U) : (OAI.NumberTheory.Transcendence.Cx.Hom (B.chartCx U) (B.chartCx V)) :=
  B.res (T.yonMap g)

lemma chartEval_res (g : V ⟶ U) (y : T.ptOver V q) (i s) :
    (B.chartEval y).f i ((B.chartRes g).f i s) =
      (B.chartEval (T.map g q y)).f i s := rfl

lemma chartEval_linear [B.Scalar K] (x : T.ptOver U q) :
    (B.chartEval x).Linear K :=
  B.sectionEval_linear (T.yon U) q x

lemma chartEval_surj (i) (t : (B.stalk q).E i) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (B.chartCx U).E i),
      (B.chartEval x).f i s = t :=
  (B.sheets i).exists_sec t

lemma chartEval_surj_over (i) (t : (B.stalk q).E i) (x : T.ptOver U q) :
    ∃ (V : T.Obj) (y : T.ptOver V q) (g : V ⟶ U), T.map g q y = x ∧
      ∃ s : (B.chartCx V).E i, (B.chartEval y).f i s = t :=
  (B.sheets i).exists_sec_over x t

lemma chartEval_surj₂ (C : CxSh T) (i j) (z : (B.stalk q).E i) (w : (C.stalk q).E j) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (B.chartCx U).E i) (t : (C.chartCx U).E j),
      (B.chartEval x).f i s = z ∧ (C.chartEval x).f j t = w := by
  obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
  obtain ⟨V,y,g,rfl,t,rfl⟩ := C.chartEval_surj_over j w x
  exact ⟨V,y,_,t,B.chartEval_res g y i s,rfl⟩

lemma chartEval_eq (x : T.ptOver U q) (i s t) :
    (B.chartEval x).f i s = (B.chartEval x).f i t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (g : V ⟶ U), T.map g q y = x ∧
        (B.chartRes g).f i s = (B.chartRes g).f i t := by
  refine ⟨Sheets.local_res_eq (a := B.sheets i) x s t, ?_⟩
  rintro ⟨V,y,g,rfl,e⟩
  rw [← chartEval_res, ← chartEval_res, e]

section

variable {Z : Cx} (k : ∀ U, T.ptOver U q → ((OAI.NumberTheory.Transcendence.Cx.Hom (B.chartCx U) (Z))))
variable (h : ∀ ⦃U V⦄ (g : V ⟶ U) y i s,
  (k V y).f i ((B.chartRes g).f i s) = (k U (T.map g q y)).f i s)

def secLiftFn (i : ℤ) : (B.stalk q).E i → Z.E i :=
  Sheets.secLift (a := B.sheets i)
    (fun U x s => (k U x).f i s)
    (fun _ _ g y _ => h g y i _)

lemma secLiftFn_eval (x : T.ptOver U q) (i s) :
    B.secLiftFn k h i ((B.chartEval x).f i s) = (k U x).f i s := by
  unfold secLiftFn
  exact Sheets.secLift_app _ _ x s

def secLift : (OAI.NumberTheory.Transcendence.Cx.Hom (B.stalk q) (Z)) where
  f i := {
    toFun := B.secLiftFn k h i
    map_zero' := by
      obtain ⟨U,⟨x⟩⟩ := T.inhabited q
      rw [← map_zero ((B.chartEval x).f i), secLiftFn_eval, map_zero]
    map_add' := by
      intro z w
      obtain ⟨U,x,s,t,rfl,rfl⟩ := B.chartEval_surj₂ B i i z w
      rw [← map_add, secLiftFn_eval, secLiftFn_eval, secLiftFn_eval, map_add] }
  comm {i j} e z := by
    obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Cx.Hom.comm, secLiftFn_eval, secLiftFn_eval, Cx.Hom.comm]

lemma secLift_eval (x : T.ptOver U q) (i s) :
    (B.secLift k h).f i ((B.chartEval x).f i s) = (k U x).f i s :=
  B.secLiftFn_eval k h x i s

end

namespace Arrow

variable {B} (f : Geom S T) {A : CxSh S}
variable (k : Cx.NatX B.presheaf (f.pushPre A))

def ofPresheafApp (p : S.pt) : (OAI.NumberTheory.Transcendence.Cx.Hom (B.stalk (f p)) (A.stalk p)) :=
  B.secLift
    (fun U x => (A.sectionEval (f.overSh U) p x).comp (k.app (op U)))
    (by
      intro U V g y i s
      change (A.sectionEval (f.overSh V) p y).f i
        ((k.app _).f i ((B.presheaf.map g.op).f i s)) = _
      rw [← k.naturality_apply]
      rfl)

lemma ofPresheafApp_eval (p : S.pt) (x : T.ptOver U (f p)) (i s) :
    (ofPresheafApp f k p).f i ((B.chartEval x).f i s) =
      (A.sectionEval (f.overSh U) p x).f i ((k.app (op U)).f i s) := by
  rw [ofPresheafApp, secLift_eval]; rfl

abbrev ofPresheaf : B.Arrow A where
  base := f
  app := ofPresheafApp f k
  map i := by
    apply f.from_pull
    intro U s V y hy
    exact (A.map_sectionEval (U := f.overSh U) ((k.app (op U)).f i s) hy).congr
      (fun p x => (ofPresheafApp_eval f k p (y p x) i s).symm)

lemma presheaf_ofPresheaf : (ofPresheaf f k).presheaf = k :=
  Cx.NatX.ext fun _ => Cx.Hom.ext fun i s =>
    section_ext fun p x => ofPresheafApp_eval f k p x i s

lemma ofPresheaf_presheaf (u : B.Arrow A) :
    ofPresheaf u.base u.presheaf = u :=
  ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
    exact ofPresheafApp_eval u.base u.presheaf p x i s)

lemma presheaf_ext {u v : B.Arrow A} (h : u.base = v.base)
    (h' : HEq u.presheaf v.presheaf) : u = v := by
  rw [← ofPresheaf_presheaf u, ← ofPresheaf_presheaf v]
  congr 1

lemma semilinear_iff_presheaf (u : B.Arrow A) (σ : K →+* L)
    [B.Scalar K] [A.Scalar L] :
    u.Semilinear σ ↔ u.presheaf.Semilinear σ := by
  refine ⟨fun h => h.presheaf, fun h p i r z => ?_⟩
  obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
  exact congrArg ((A.sectionEval (u.base.overSh U) p x).f i)
    (h (op U) i r s)

/-- Replace base by the specified one in the presheaf map. -/
def preOver (u : B.Arrow A) (f : Geom S T) (h : u.base = f) :
    Cx.NatX B.presheaf (f.pushPre A) := h ▸ u.presheaf

lemma ofPresheaf_preOver (u : B.Arrow A) (f : Geom S T) (h : u.base = f) :
    ofPresheaf f (u.preOver f h) = u := by
  subst f; exact ofPresheaf_presheaf u

end Arrow
end CxSh

namespace Geom

variable (f : Geom S T) (g : Geom T R)
variable {B : CxSh R} {A : CxSh S}

/-- The inverse of the counit identification. -/
def sectionsPush (A : CxSh S) (U : Sh T) :
    (OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx (f.pullSh U)) ((f.pushCx A).sectionCx U)) where
  f i := (f.adjAdd U.sheets (A.sheets i)).toAddMonoidHom
  comm {i j} h z := by
    apply (f.pushSection_bijective A U j).1
    rw [← Cx.Hom.comm]
    change (A.sectionCx (f.pullSh U)).d h
      ((f.adj U.sheets (A.sheets i)).symm (f.adj U.sheets (A.sheets i) z)) =
      (f.adj U.sheets (A.sheets j)).symm (f.adj U.sheets (A.sheets j) _)
    erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] lemma pushSection_sectionsPush (A : CxSh S) (U : Sh T) (i s) :
    (f.pushSection A U).f i ((f.sectionsPush A U).f i s) = s :=
  (f.adj U.sheets (A.sheets i)).symm_apply_apply s

@[simp] lemma sectionsPush_pushSection (A : CxSh S) (U : Sh T) (i s) :
    (f.sectionsPush A U).f i ((f.pushSection A U).f i s) = s :=
  (f.adj U.sheets (A.sheets i)).apply_symm_apply s

def pushPushPre (A : CxSh S) :
    Cx.NatX (g.pushPre (f.pushCx A)) ((g.comp f).pushPre A) where
  app U := f.pushSection A (g.overSh U.unop)
  naturality _ := rfl

def pushPushPreInv (A : CxSh S) :
    Cx.NatX ((g.comp f).pushPre A) (g.pushPre (f.pushCx A)) where
  app U := f.sectionsPush A (g.overSh U.unop)
  naturality {U V} i := Cx.Hom.ext fun j s => by
    apply (f.pushSection_bijective A (g.overSh V.unop) j).1
    change ((f.pushPushPre g A).app V).f _ (((g.pushPre _).map i).f j _) = _
    rw [← Cx.NatX.naturality_apply]
    exact (congrArg ((((g.comp f).pushPre A).map i).f j)
      (f.pushSection_sectionsPush A (g.overSh U.unop) j s)).trans
        (f.pushSection_sectionsPush A (g.overSh V.unop) j _).symm

lemma counit_comp_presheaf (u : B.Arrow (f.pushCx A)) :
    ((f.counitCx A).comp u).presheaf = (f.pushPushPre u.base A).comp u.presheaf := rfl

lemma intoPush_ext {u v : B.Arrow (f.pushCx A)} (h : u.base = v.base)
    (h' : (f.counitCx A).comp u = (f.counitCx A).comp v) : u = v := by
  rcases u with ⟨g,u,hu⟩
  rcases v with ⟨g',v,hv⟩
  change g = g' at h
  subst g'
  let x : B.Arrow (f.pushCx A) := ⟨g,u,hu⟩
  let y : B.Arrow (f.pushCx A) := ⟨g,v,hv⟩
  have hh : HEq ((f.counitCx A).comp x).presheaf ((f.counitCx A).comp y).presheaf := by
    rw [show (f.counitCx A).comp x = _ from h']
  change x = y
  refine CxSh.Arrow.presheaf_ext rfl (heq_of_eq (Cx.NatX.ext fun U => Cx.Hom.ext fun i s => ?_))
  apply (f.pushSection_bijective A (g.overSh U.unop) i).1
  exact congrArg (fun k => (k.app U).f i s) (eq_of_heq hh)

abbrev intoPush (u : B.Arrow A) (h : u.base = g.comp f) : B.Arrow (f.pushCx A) :=
  .ofPresheaf g ((f.pushPushPreInv g A).comp (u.preOver _ h))

lemma intoPush_base (u : B.Arrow A) (h) : (f.intoPush g u h).base = g := rfl

lemma counit_intoPush (u : B.Arrow A) (h : u.base = g.comp f) :
    (f.counitCx A).comp (f.intoPush g u h) = u := by
  refine Eq.trans ?_ (u.ofPresheaf_preOver _ h)
  refine CxSh.Arrow.presheaf_ext rfl (heq_of_eq ?_)
  unfold intoPush
  rw [counit_comp_presheaf, CxSh.Arrow.presheaf_ofPresheaf,
    CxSh.Arrow.presheaf_ofPresheaf]
  exact Cx.NatX.ext fun U => Cx.Hom.ext fun i s =>
    f.pushSection_sectionsPush A (g.overSh U.unop) i _

lemma intoPush_unique (u : B.Arrow A) (h : u.base = g.comp f)
    (v : B.Arrow (f.pushCx A)) (hv : v.base = g)
    (e : (f.counitCx A).comp v = u) : f.intoPush g u h = v :=
  f.intoPush_ext hv.symm ((f.counit_intoPush g u h).trans e.symm)

lemma semilinear_of_counit [B.Scalar K] [A.Scalar L] {σ : K →+* L}
    {u : B.Arrow (f.pushCx A)} (h : ((f.counitCx A).comp u).Semilinear σ) :
    u.Semilinear σ := by
  rw [CxSh.Arrow.semilinear_iff_presheaf]
  intro U i r s
  apply (f.pushSection_bijective A (u.base.overSh U.unop) i).1
  rw [f.pushSection_linear (K := L)]
  exact h.presheaf U i r s

end Geom

namespace CxSh

section

variable {A : CxSh T} {B : CxSh T}

lemma Hom.arrow_injective : Function.Injective (arrow : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ e
  cases e
  rfl

/-- Arrow over identity is just a chain map. -/
def Arrow.vertical (u : A.Arrow B) (h : u.base = .id T) : A.Hom B where
  app := (h ▸ u.app : ∀ p : T.pt, (OAI.NumberTheory.Transcendence.Cx.Hom (A.stalk (Geom.id T p)) (B.stalk p)))
  map i := by
    rcases u with ⟨f,u,hu⟩
    change f = _ at h
    subst f
    have e := hu i
    rw [Geom.pull_id] at e
    exact e

@[simp] lemma Arrow.arrow_vertical (u : A.Arrow B) (h) :
    (u.vertical h).arrow = u := by
  rcases u with ⟨f,u,hu⟩
  change f = _ at h
  subst f
  rfl

end

namespace Arrow

variable {S' : Site} {S'' : Site} {T' : Site} {T'' : Site}
variable {A : CxSh S} {B : CxSh S'} {C : CxSh S''}

/-- Direct image map over commuting squares; often called base change. -/
abbrev push (u : A.Arrow B) (f : Geom S T) (g : Geom S' T') (i : Geom T' T)
    (h : i.comp g = f.comp u.base) :
    (f.pushCx A).Arrow (g.pushCx B) :=
  g.intoPush i (u.comp (f.counitCx A)) h.symm

variable {f : Geom S T} {g : Geom S' T'} {k : Geom S'' T''}
variable {i : Geom T' T} {j : Geom T'' T'}

lemma push_base (u : A.Arrow B) (h) : (u.push f g i h).base = i := rfl

lemma counit_push (u : A.Arrow B) (h) :
    (g.counitCx B).comp (u.push f g i h) = u.comp (f.counitCx A) :=
  g.counit_intoPush ..

lemma push_unique (u : A.Arrow B) (h : i.comp g = f.comp u.base)
    (v : (f.pushCx A).Arrow (g.pushCx B)) (hv : v.base = i)
    (he : (g.counitCx B).comp v = u.comp (f.counitCx A)) :
    u.push f g i h = v :=
  g.intoPush_unique _ _ _ _ hv he

lemma push_congr {u u' : A.Arrow B} {i' : Geom T' T}
    (hu : u = u') (hi : i = i') (h h') :
    u.push f g i h = u'.push f g i' h' := by subst_vars; rfl

@[simp] lemma push_id (h) : (id A).push f f (.id _) h = id _ :=
  push_unique _ _ _ rfl (by simp)

lemma push_comp (v : B.Arrow C) (u : A.Arrow B)
    (hv : j.comp k = g.comp v.base) (hu : i.comp g = f.comp u.base) :
    (v.push g k j hv).comp (u.push f g i hu) =
      (v.comp u).push f k (i.comp j)
        (by rw [Geom.comp_assoc, hv, ← Geom.comp_assoc, hu, Geom.comp_assoc]) := by
  refine (push_unique _ _ _ rfl ?_).symm
  rw [← comp_assoc, counit_push, comp_assoc, counit_push, comp_assoc]

lemma Semilinear.push [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Arrow B} (hu : u.Semilinear σ) (h) :
    (u.push f g i h).Semilinear σ :=
  g.semilinear_of_counit (by
    rw [counit_push]
    exact hu.comp (f.counitCx_linear A).semi)

lemma Linear.push [A.Scalar K] [B.Scalar K] {u : A.Arrow B}
    (hu : u.Linear K) (h) : (u.push f g i h).Linear K :=
  hu.semi.push h

end Arrow

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable (f : Geom S T)

def push (u : A.Hom B) (f : Geom S T) : (f.pushCx A).Hom (f.pushCx B) where
  app q := {
    f i := (f.pushAbHom (u.term i)).app q
    comm {i j} h x := by
      obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i x
      exact congrArg ((f.pushCxGerm B x).f j)
        ((u.onSection (f.overSh U)).comm h s) }
  map i := (f.pushAbHom (u.term i)).map

lemma push_germ (u : A.Hom B) {q : T.pt} {U : T.Obj} (x : T.ptOver U q) (i s) :
    ((u.push f).app q).f i ((f.pushCxGerm A x).f i s) =
      (f.pushCxGerm B x).f i ((u.onSection (f.overSh U)).f i s) := rfl

lemma counit_push (u : A.Hom B) :
    (f.counitCx B).comp (u.push f).arrow = u.arrow.comp (f.counitCx A) :=
  Arrow.ext ((Geom.id_comp f).trans (Geom.comp_id f).symm) fun p =>
    heq_of_eq (Cx.Hom.ext fun i z => by
      obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
      rfl)

lemma arrow_push (u : A.Hom B) :
    (u.push f).arrow = u.arrow.push f f (.id _) ((Geom.id_comp f).trans (Geom.comp_id f).symm) :=
  (u.arrow.push_unique _ _ rfl (u.counit_push f)).symm

@[simp] lemma push_id : (id A).push f = id _ :=
  arrow_injective (by rw [arrow_push]; exact Arrow.push_id _)

lemma push_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).push f = (v.push f).comp (u.push f) :=
  ext fun q => Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
    rfl

@[simp] lemma push_zero : (0 : A.Hom B).push f = 0 :=
  ext fun q => Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
    exact map_zero ((f.pushCxGerm B x).f i)

@[simp] lemma push_add (u v : A.Hom B) : (u+v).push f = u.push f + v.push f :=
  ext fun q => Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
    exact map_add ((f.pushCxGerm B x).f i)
      ((u.onSection (f.overSh U)).f i s) ((v.onSection (f.overSh U)).f i s)

lemma Semilinear.push [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Hom B} (hu : u.Semilinear σ) : (u.push f).Semilinear σ := by
  change (u.push f).arrow.Semilinear σ
  rw [arrow_push]
  exact hu.arrow.push _

lemma Linear.push [A.Scalar K] [B.Scalar K] {u : A.Hom B} (hu : u.Linear K) :
    (u.push f).Linear K := hu.semi.push f

end Hom

end CxSh

namespace CxSh.Arrow

variable {A : CxSh T} {B : CxSh S}

/-- Map on global sections. -/
def global (u : A.Arrow B) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.globalCx) (B.globalCx)) :=
  u.onSection (.unit _ _)

@[simp] lemma global_id : (id A).global = .id _ := rfl

lemma global_comp {C : CxSh R} (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).global = v.global.comp u.global := rfl

lemma push_global {S' : Site} {T' : Site}
    {f : Geom T T'} {g : Geom S S'} {i : Geom S' T'} (u : A.Arrow B) (h) :
    (g.pushGlobalCx B).comp (u.push f g i h).global =
      u.global.comp (f.pushGlobalCx A) :=
  congrArg global (u.counit_push h)

end CxSh.Arrow
end OAI.NumberTheory.Transcendence

end
end
end
