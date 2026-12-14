import Mathlib.Algebra.Exact.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part011Finite
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part014Linear
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part058Godement

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow
section

/-!
# Arrows on abelian sheaves; low-degree Godement cochains

Abelian sheaf maps API patterned on `CxSh`. `AbSh.D0`, `D1`, `D2`
explicit discontinuous cochains in Godement degrees 0,1,2.

`δ0` has sign global minus coaction; `δ1` alternates global minus
duplication plus coaction. The comparison with the actual Godement
total complex is developed separately. Includes naturality, exactness
(vertical), `Hom.Connecting` (connecting cocycle in degree 1, sign +δ).
Also `AbSh.sub` for open subgroups and `AbSh.Hom.kernel`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function Site

variable {S : Site} {T : Site} {R : Site} {Q : Site}

namespace AbSh

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

def id (A : AbSh S) : A.Hom A :=
  ⟨fun _ => .id _, .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), g.map.comp f.map⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ => Sheets.good_zero _ _⟩⟩

instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩

instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩

instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩

instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩

instance : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩

instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

end Hom

structure Arrow (A : AbSh T) (B : AbSh S) where
  base : Geom S T
  app (p : S.pt) : A.stalk (base p) →+ B.stalk p
  map : (base.pullSheets A.sheets).Map B.sheets (fun p => app p)

def Hom.arrow {A : AbSh S} {B : AbSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map := by rw [Geom.pull_id]; exact u.map

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R} {D : AbSh Q}

lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl

lemma ext_apply {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p (h : f.base p = g.base p) x,
      f.app p x = g.app p (h ▸ x)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => AddMonoidHom.ext (ha p rfl)
  rfl

def ofHom (f : Geom S T) (u : (f.pullAb A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

def hom (u : A.Arrow B) : (u.base.pullAb A).Hom B :=
  ⟨u.app, u.map⟩

def id (A : AbSh T) : A.Arrow A := (Hom.id A).arrow

def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map := u.map.pull_trans v.map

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

lemma Hom.comp_arrow {A : AbSh S} {B : AbSh S} {C : AbSh S}
    (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (Geom.comp_id _).symm fun _ => .refl _

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

def Hom.const (S : Site) (u : X →+ Y) : (AbSh.const S X).Hom (AbSh.const S Y) :=
  ⟨fun _ => u, Sheets.map_const S u⟩

def Arrow.const (f : Geom S T) (u : X →+ Y) : (AbSh.const T X).Arrow (AbSh.const S Y) where
  base := f
  app _ := u
  map := show (f.pullSheets (.const T X)).Map _ _ from
    (f.pull_const X).symm ▸ Sheets.map_const S u

end AbSh

def Geom.pullAbHom (f : Geom S T) {A : AbSh T} {B : AbSh T} (u : A.Hom B) :
    (f.pullAb A).Hom (f.pullAb B) :=
  ⟨fun p => u.app (f p), f.pull_map u.map⟩

def CxSh.Arrow.term {A : CxSh T} {B : CxSh S} (u : A.Arrow B) (i : ℤ) :
    (A.term i).Arrow (B.term i) :=
  ⟨u.base, fun p => (u.app p).f i, u.map i⟩

namespace AbSh

/-! ## Discontinuous cochains -/

def sky (A : AbSh S) : AbSh S where
  stalk p := .of (G (fun q => A.stalk q) p)
  sheets := G.sheets _
  additive := inferInstanceAs (Sheets.Additive (G.sheets (fun q => A.stalk q)))

def coact (A : AbSh S) : A.Hom A.sky where
  app := A.sheets.coactAddHom
  map := G.sheets_coact A.sheets

abbrev D0 (A : AbSh S) := ∀ p, A.stalk p
abbrev D1 (A : AbSh S) := ∀ p, G (fun q => A.stalk q) p
abbrev D2 (A : AbSh S) := ∀ p, G (G (fun q => A.stalk q)) p

def δ0 (A : AbSh S) : A.D0 →+ A.D1 where
  toFun x p := G.global x p - A.sheets.coact p (x p)
  map_zero' := by ext; simp; rfl
  map_add' x y := by
    funext p
    have h : G.global (x+y) p = _ := G.global_add x y p
    rw [h, Pi.add_apply, Pi.add_apply, Sheets.coact_add, add_sub_add_comm]

lemma δ0_apply (A : AbSh S) (x) (p) :
    A.δ0 x p = G.global x p - A.sheets.coact p (x p) := rfl

lemma δ0_zero_iff (A : AbSh S) (x) :
    A.δ0 x = 0 ↔ A.sheets.Global x := by
  simp [funext_iff, δ0_apply, sub_eq_zero, Sheets.global_iff_coact]
  exact forall_congr' fun _ => eq_comm

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

def sky (f : A.Hom B) : A.sky.Hom B.sky :=
  ⟨fun _ => G.mapAddHom f.app, G.sheets_map _⟩

def d0 (f : A.Hom B) : A.D0 →+ B.D0 where
  toFun x p := f.app p (x p)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

def d1 (f : A.Hom B) : A.D1 →+ B.D1 := f.sky.d0
def d2 (f : A.Hom B) : A.D2 →+ B.D2 := f.sky.d1

lemma d0_apply (f : A.Hom B) (x p) : f.d0 x p = f.app p (x p) := rfl
lemma d1_apply (f : A.Hom B) (x p) :
    f.d1 x p = G.map (fun q => f.app q) (x p) := rfl
lemma d2_apply (f : A.Hom B) (x p) :
    f.d2 x p = G.map (fun _ => G.map (fun q => f.app q)) (x p) := rfl

lemma coact (f : A.Hom B) : B.coact.comp f = f.sky.comp A.coact := by
  apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro x
  exact f.map.coact p x

@[simp] lemma sky_id : (id A).sky = id _ := by
  apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro x
  exact G.map_id _

@[simp] lemma sky_comp (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).sky = g.sky.comp f.sky := by
  apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro x
  exact (G.map_map _ _ x).symm

@[simp] lemma id_d0 (x) : (id A).d0 x = x := rfl

lemma comp_d0 (g : B.Hom C) (f : A.Hom B) (x) :
    (g.comp f).d0 x = g.d0 (f.d0 x) := rfl

@[simp] lemma id_d1 (x) : (id A).d1 x = x := by
  unfold d1; rw [sky_id]
  exact id_d0 (A := A.sky) x

lemma comp_d1 (g : B.Hom C) (f : A.Hom B) (x) :
    (g.comp f).d1 x = g.d1 (f.d1 x) := by
  unfold d1; rw [sky_comp]
  exact comp_d0 g.sky f.sky x

@[simp] lemma id_d2 (x) : (id A).d2 x = x := by
  unfold d2; rw [sky_id]
  exact id_d1 (A := A.sky) x

lemma comp_d2 (g : B.Hom C) (f : A.Hom B) (x) :
    (g.comp f).d2 x = g.d2 (f.d2 x) := by
  unfold d2; rw [sky_comp]
  exact comp_d1 g.sky f.sky x

end Hom

def δ1 (A : AbSh S) : A.D1 →+ A.D2 :=
  (show A.D1 →+ A.D2 from A.sky.δ0) + (show A.D1 →+ A.D2 from A.coact.d1)

lemma δ1_apply (A : AbSh S) (x) (p) :
    A.δ1 x p = G.global x p - (x p).dup + G.map A.sheets.coact (x p) := by
  have h : A.sky.sheets.coact p (x p) = (x p).dup :=
    congrFun (congrFun (G.coact_sheets _) p) _
  rw [← h]
  rfl

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}

def sky (f : A.Arrow B) : A.sky.Arrow B.sky :=
  ⟨f.base, fun _ => f.base.gOverAddHom f.app, f.base.sheets_gOver _⟩

lemma sky_app (f : A.Arrow B) (p) (x) :
    f.sky.app p x = f.base.gOver (fun q => f.app q) x := rfl

def d0 (f : A.Arrow B) : A.D0 →+ B.D0 where
  toFun x p := f.app p (x (f.base p))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

def d1 (f : A.Arrow B) : A.D1 →+ B.D1 := f.sky.d0
def d2 (f : A.Arrow B) : A.D2 →+ B.D2 := f.sky.d1

lemma d0_apply (f : A.Arrow B) (x p) : f.d0 x p = f.app p (x (f.base p)) := rfl
lemma d1_apply (f : A.Arrow B) (x p) :
    f.d1 x p = f.base.gOver (fun q => f.app q) (x (f.base p)) := rfl
lemma d2_apply (f : A.Arrow B) (x p) :
    f.d2 x p = f.base.gOver (fun _ => f.base.gOver (fun q => f.app q)) (x (f.base p)) := rfl

lemma arrow_sky
    {E : AbSh T} (f : A.Hom E) : f.arrow.sky = f.sky.arrow :=
  ext rfl fun _ => heq_of_eq <| AddMonoidHom.ext (Geom.id_gOver _ _)

@[simp] lemma sky_id : (id A).sky = id _ := by
  rw [id, arrow_sky, Hom.sky_id]; rfl

@[simp] lemma sky_comp (g : B.Arrow C) (f : A.Arrow B) :
    (g.comp f).sky = g.sky.comp f.sky :=
  ext rfl fun p => heq_of_eq <| AddMonoidHom.ext fun x =>
    (Geom.gOver_gOver (X := fun p => B.stalk p) (Z := fun p => C.stalk p)
      (A := fun p => A.stalk p) f.base (fun q => f.app q) g.base (fun q => g.app q) p x).symm

lemma coact_app (f : A.Arrow B) (p x) :
    B.sheets.coact p (f.app p x) =
      f.base.gOver (fun q => f.app q) (A.sheets.coact _ x) :=
  (f.base.map_pull_iff_coact ..).mp f.map ..

lemma coact (f : A.Arrow B) :
    B.coact.arrow.comp f = f.sky.comp A.coact.arrow :=
  ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun p =>
    heq_of_eq <| AddMonoidHom.ext (f.coact_app p)

@[simp] lemma id_d0 (x) : (id A).d0 x = x := rfl

lemma comp_d0 (g : B.Arrow C) (f : A.Arrow B) (x) :
    (g.comp f).d0 x = g.d0 (f.d0 x) := rfl

@[simp] lemma id_d1 (x) : (id A).d1 x = x := by
  unfold d1; rw [sky_id]
  exact id_d0 (A := A.sky) x

lemma comp_d1 (g : B.Arrow C) (f : A.Arrow B) (x) :
    (g.comp f).d1 x = g.d1 (f.d1 x) := by
  unfold d1; rw [sky_comp]
  exact comp_d0 g.sky f.sky x

@[simp] lemma id_d2 (x) : (id A).d2 x = x := by
  unfold d2; rw [sky_id]
  exact id_d1 (A := A.sky) x

lemma comp_d2 (g : B.Arrow C) (f : A.Arrow B) (x) :
    (g.comp f).d2 x = g.d2 (f.d2 x) := by
  unfold d2; rw [sky_comp]
  exact comp_d1 g.sky f.sky x

lemma δ0_d0 (f : A.Arrow B) (x) : B.δ0 (f.d0 x) = f.d1 (A.δ0 x) := by
  funext p
  change B.δ0 _ _ = f.sky.app p (A.δ0 _ (f.base p))
  erw [δ0_apply, δ0_apply, map_sub, sky_app, sky_app, Geom.gOver_global, d0_apply,
    coact_app]
  rfl

end Arrow

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

@[simp] lemma arrow_d0 (f : A.Hom B) : f.arrow.d0 = f.d0 := rfl

@[simp] lemma arrow_d1 (f : A.Hom B) : f.arrow.d1 = f.d1 := by
  rw [Arrow.d1, Arrow.arrow_sky]; rfl

@[simp] lemma arrow_d2 (f : A.Hom B) : f.arrow.d2 = f.d2 := by
  rw [Arrow.d2, Arrow.arrow_sky, arrow_d1]; rfl

lemma δ0_d0 (f : A.Hom B) (x) : B.δ0 (f.d0 x) = f.d1 (A.δ0 x) := by
  simpa using f.arrow.δ0_d0 x

end Hom

lemma Arrow.δ1_d1 {A : AbSh T} {B : AbSh S} (f : A.Arrow B) (x) :
    B.δ1 (f.d1 x) = f.d2 (A.δ1 x) := by
  have h : B.coact.d1 (f.d1 x) = f.sky.d1 (A.coact.d1 x) := by
    rw [← Hom.arrow_d1, ← Hom.arrow_d1, ← Arrow.comp_d1, f.coact, Arrow.comp_d1]
  unfold δ1
  erw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, h, map_add]
  exact congrArg₂ (· + ·) (f.sky.δ0_d0 x) rfl

@[simp] lemma δ1_δ0 (A : AbSh S) (x) : A.δ1 (A.δ0 x) = 0 := by
  have h : A.δ0 x + (show A.D1 from A.coact.d0 x) = G.global x := funext fun _ => sub_add_cancel ..
  erw [δ1, AddMonoidHom.add_apply, ← Hom.δ0_d0, ← map_add, h, δ0_zero_iff]
  exact G.sheets_global x

namespace Hom
variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

lemma δ1_d1 (f : A.Hom B) (x) : B.δ1 (f.d1 x) = f.d2 (A.δ1 x) := by
  simpa using f.arrow.δ1_d1 x

/-! ### Additivity and exactness -/

@[simp] lemma sky_zero : (0 : A.Hom B).sky = 0 := by
  apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro x
  change G.map (fun q (_ : A.stalk q) => (0 : B.stalk q)) x = 0
  induction x using G.inductionOn with
  | of_germ => rw [G.map_germ]; exact G.germ_zero _

@[simp] lemma sky_add (f g : A.Hom B) : (f+g).sky = f.sky + g.sky := by
  apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro x
  change G.map (fun q y => f.app q y + g.app q y) x =
    G.map (fun q => f.app q) x + G.map (fun q => g.app q) x
  induction x using G.inductionOn with
  | of_germ => rw [G.map_germ,G.map_germ,G.map_germ]; exact G.germ_add ..

lemma sky_injective (f : A.Hom B) (h : ∀ p, Injective (f.app p)) (p) :
    Injective (f.sky.app p) :=
  G.map_injective h

lemma sky_surjective (f : A.Hom B) (h : ∀ p, Surjective (f.app p)) (p) :
    Surjective (f.sky.app p) :=
  G.map_surjective h

lemma sky_exact (f : A.Hom B) (g : B.Hom C) (h : ∀ p, Exact (f.app p) (g.app p)) (p) :
    Exact (f.sky.app p) (g.sky.app p) := by
  intro y
  constructor
  · change G.map (fun q => g.app q) y = 0 → _
    induction y using G.inductionOn with
    | of_germ U s x =>
      intro e
      rw [G.map_germ, ← G.germ_zero x] at e
      obtain ⟨V,z,i,_,rfl,_,e⟩ := (G.germ_eq_iff ..).mp e
      choose a ha using fun q w => (h q _).mp (e q w)
      refine ⟨G.germ a z, ?_⟩
      change G.map (fun q => f.app q) (G.germ a z) = _
      rw [G.map_germ, ← G.germ_res s]
      simp_rw [ha]
  · rintro ⟨x,rfl⟩
    have e : g.comp f = 0 := by
      apply AbSh.Hom.ext; funext q; apply AddMonoidHom.ext; intro z
      exact (h q _).mpr ⟨z,rfl⟩
    change (g.sky.comp f.sky).app p x = 0
    rw [← sky_comp,e,sky_zero]; rfl

@[simp] lemma zero_d0 : (0 : A.Hom B).d0 = 0 := rfl

@[simp] lemma add_d0 (f g : A.Hom B) : (f+g).d0 = f.d0 + g.d0 := rfl

lemma d0_injective (f : A.Hom B) (h : ∀ p, Injective (f.app p)) : Injective f.d0 :=
  fun _ _ e => funext fun p => h p (congrFun e p)

lemma d0_surjective (f : A.Hom B) (h : ∀ p, Surjective (f.app p)) : Surjective f.d0 :=
  fun y => by
    choose x hx using fun p => h p (y p)
    exact ⟨x,funext hx⟩

lemma d0_exact (f : A.Hom B) (g : B.Hom C) (h : ∀ p, Exact (f.app p) (g.app p)) :
    Exact f.d0 g.d0 := by
  intro y
  constructor
  · intro e
    choose x hx using fun p => (h p _).mp (congrFun e p)
    exact ⟨x,funext hx⟩
  · rintro ⟨x,rfl⟩
    exact funext fun p => (h p _).mpr ⟨x p,rfl⟩

@[simp] lemma zero_d1 : (0 : A.Hom B).d1 = 0 := by
  unfold d1; rw [sky_zero,zero_d0]; rfl

@[simp] lemma add_d1 (f g : A.Hom B) : (f+g).d1 = f.d1 + g.d1 := by
  unfold d1; rw [sky_add,add_d0]; rfl

lemma d1_injective (f : A.Hom B) (h : ∀ p, Injective (f.app p)) : Injective f.d1 :=
  f.sky.d0_injective (f.sky_injective h)

lemma d1_surjective (f : A.Hom B) (h : ∀ p, Surjective (f.app p)) : Surjective f.d1 :=
  f.sky.d0_surjective (f.sky_surjective h)

lemma d1_exact (f : A.Hom B) (g : B.Hom C) (h : ∀ p, Exact (f.app p) (g.app p)) :
    Exact f.d1 g.d1 := f.sky.d0_exact g.sky (f.sky_exact g h)

@[simp] lemma zero_d2 : (0 : A.Hom B).d2 = 0 := by
  unfold d2; rw [sky_zero,zero_d1]; rfl

@[simp] lemma add_d2 (f g : A.Hom B) : (f+g).d2 = f.d2 + g.d2 := by
  unfold d2; rw [sky_add,add_d1]; rfl

lemma d2_injective (f : A.Hom B) (h : ∀ p, Injective (f.app p)) : Injective f.d2 :=
  f.sky.d1_injective (f.sky_injective h)

lemma d2_surjective (f : A.Hom B) (h : ∀ p, Surjective (f.app p)) : Surjective f.d2 :=
  f.sky.d1_surjective (f.sky_surjective h)

lemma d2_exact (f : A.Hom B) (g : B.Hom C) (h : ∀ p, Exact (f.app p) (g.app p)) :
    Exact f.d2 g.d2 := f.sky.d1_exact g.sky (f.sky_exact g h)

/-! ### Low connecting homomorphism, differential with positive sign -/

def Connecting (f : A.Hom B) (g : B.Hom C) (x : C.D0) (z : A.D1) : Prop :=
  ∃ y, g.d0 y = x ∧ f.d1 z = B.δ0 y

lemma exists_connecting (f : A.Hom B) (g : B.Hom C)
    (hs : ∀ p, Surjective (g.app p)) (he : ∀ p, Exact (f.app p) (g.app p))
    (x) (hx : C.sheets.Global x) :
    ∃ z, Connecting f g x z := by
  obtain ⟨y,rfl⟩ := g.d0_surjective hs x
  obtain ⟨z,hz⟩ := (d1_exact f g he (B.δ0 y)).mp (by
    rw [← g.δ0_d0, C.δ0_zero_iff]; exact hx)
  exact ⟨z,y,rfl,hz⟩

namespace Connecting
variable {f : A.Hom B} {g : B.Hom C} {x : C.D0} {z z' : A.D1}

lemma cycle (h : Connecting f g x z) (hi : ∀ p, Injective (f.app p)) :
    A.δ1 z = 0 := by
  obtain ⟨y,_,e⟩ := h
  apply f.d2_injective hi
  rw [map_zero, ← f.δ1_d1, e, δ1_δ0]

lemma unique_mod (h : Connecting f g x z) (h' : Connecting f g x z')
    (hi : ∀ p, Injective (f.app p)) (he : ∀ p, Exact (f.app p) (g.app p)) :
    ∃ u, A.δ0 u = z - z' := by
  obtain ⟨y,hy,ey⟩ := h
  obtain ⟨v,hv,ev⟩ := h'
  obtain ⟨u,hu⟩ := (d0_exact f g he (y-v)).mp (by rw [map_sub,hy,hv,sub_self])
  exact ⟨u,f.d1_injective hi (by rw [← f.δ0_d0,hu,map_sub,map_sub,ey,ev])⟩

lemma map (h : Connecting f g x z)
    {A' : AbSh T} {B' : AbSh T} {C' : AbSh T}
    {f' : A'.Hom B'} {g' : B'.Hom C'}
    (a : A.Arrow A') (b : B.Arrow B') (c : C.Arrow C')
    (hf : f'.arrow.comp a = b.comp f.arrow)
    (hg : g'.arrow.comp b = c.comp g.arrow) :
    Connecting f' g' (c.d0 x) (a.d1 z) := by
  obtain ⟨y,rfl,e⟩ := h
  refine ⟨b.d0 y, ?_, ?_⟩
  · rw [← arrow_d0, ← Arrow.comp_d0, hg]
    rfl
  · rw [← arrow_d1, ← Arrow.comp_d1, hf, Arrow.comp_d1, arrow_d1, e, b.δ0_d0]

end Connecting
end Hom

/-! ## Subgroups and kernels -/

abbrev Subgroups (A : AbSh S) := ∀ p, AddSubgroup (A.stalk p)
abbrev IsOpenSub (A : AbSh S) (P : A.Subgroups) := A.sheets.Open (fun p x => x ∈ P p)

def sub (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) : AbSh S where
  stalk p := .of (P p)
  sheets := h.sub
  additive := {
    zero := A.additive.zero
    add := fun _ _ _ hs ht => A.additive.add hs ht
    neg := fun _ _ hs => A.additive.neg hs
  }

def subtype (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) :
    (A.sub P h).Hom A :=
  ⟨fun p => (P p).subtype, h.map_val⟩

lemma sub_good {A : AbSh S} (P : A.Subgroups) (h : A.IsOpenSub P)
    {U : S.Obj} (s : S.Fam (fun p => P p) U) :
    (A.sub P h).sheets.Good s ↔ A.sheets.Good (fun p x => s p x) := Iff.rfl

namespace Arrow

variable {A : AbSh T} {B : AbSh S}

def liftSub (f : A.Arrow B) {Q : B.Subgroups} (h : B.IsOpenSub Q)
    (hf : ∀ p x, f.app p x ∈ Q p) :
    A.Arrow (B.sub Q h) :=
  ⟨f.base, fun p => (f.app p).codRestrict (Q p) (hf p), f.map⟩

def restrict (f : A.Arrow B) {P : A.Subgroups} {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P (f.base p), f.app p x ∈ Q p) :
    (A.sub P h).Arrow (B.sub Q k) where
  base := f.base
  app p := ((f.app p).comp (P _).subtype).codRestrict (Q p) (fun x => hf p _ x.2)
  map := f.map.comp (f.base.pull_map (A.subtype P h).map)

end Arrow

namespace Hom

variable {A : AbSh S} {B : AbSh S}

def liftSub (f : A.Hom B) {Q : B.Subgroups} (h : B.IsOpenSub Q)
    (hf : ∀ p x, f.app p x ∈ Q p) :
    A.Hom (B.sub Q h) :=
  ⟨fun p => (f.app p).codRestrict (Q p) (hf p), f.map⟩

def restrict (f : A.Hom B) {P : A.Subgroups} {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P p, f.app p x ∈ Q p) :
    (A.sub P h).Hom (B.sub Q k) :=
  (f.comp (A.subtype P h)).liftSub k fun p x => hf p _ x.2

lemma kernel_open (f : A.Hom B) :
    A.IsOpenSub (fun p => (f.app p).ker) :=
  f.map.open_equal (0 : A.Hom B).map

def kernel (f : A.Hom B) : AbSh S :=
  A.sub _ f.kernel_open

def kernelι (f : A.Hom B) : f.kernel.Hom A :=
  A.subtype _ f.kernel_open

lemma kernelι_injective (f : A.Hom B) (p) : Injective (f.kernelι.app p) :=
  Subtype.val_injective

lemma kernelι_exact (f : A.Hom B) (p) : Exact (f.kernelι.app p) (f.app p) := by
  intro x
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩

@[simp] lemma comp_kernelι (f : A.Hom B) : f.comp f.kernelι = 0 := by
  apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro x
  exact x.2

end Hom
end AbSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle
section

/-!
# An abelian sheaf in a single degree

`A.single n` has stalk complexes `Cx.single n _` (subgroups).
This file also records scalar-compatibility lemmas for
`AbSh.Hom` and `AbSh.Arrow`.

* For arrows (varying site) and homs (same site),
  `.single` on morphisms, `.descSingle` and `.liftSingle`.
* `AbSh.single.val` and `mk` component maps,
  `toConst`/`fromConst` and `toPull`/`fromPull`
  (identity on stalks).
* `.constSingle` and `.descConstSingle` variants when mapping
  from constant single coefficients (e.g. periods).
* `AbSh.ShortExact`, `ShortExact.single`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {R : Site}
variable {K L M : Type*} [Ring K] [Ring L] [Ring M]
variable {σ : K →+* L} {τ : L →+* M} {n : ℤ}

namespace AbSh

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}
variable {u : A.Arrow B} {v : B.Arrow C}

def Semilinear (u : A.Arrow B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ (p : S.pt) (r : K) x, u.app p (r • x) = σ r • u.app p x

def Linear (u : A.Arrow B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ (p : S.pt) (r : K) x, u.app p (r • x) = r • u.app p x

lemma Semilinear.hom [A.Scalar K] [B.Scalar L] (hu : u.Semilinear σ) :
    u.hom.Semilinear σ := hu

lemma Linear.hom [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.hom.Linear K := hu

lemma Linear.semi [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.Semilinear (RingHom.id K) := hu

lemma Semilinear.comp [A.Scalar K] [B.Scalar L] [C.Scalar M] {ρ : K →+* M}
    [RingHomCompTriple σ τ ρ] (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.comp u).Semilinear ρ := by
  intro p r x
  erw [comp_app, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hu, hv,
    RingHomCompTriple.comp_apply]
  rfl
lemma Linear.comp [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hv : v.Linear K) (hu : u.Linear K) :
    (v.comp u).Linear K :=
  hv.semi.comp hu.semi

@[simp] lemma linear_id [A.Scalar K] : (id A).Linear K :=
  fun _ _ _ => rfl

end Arrow
namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}
variable {u : A.Hom B} {v : B.Hom C}

lemma Semilinear.arrow [A.Scalar K] [B.Scalar L] (hu : u.Semilinear σ) :
    u.arrow.Semilinear σ := hu

lemma Linear.arrow [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.arrow.Linear K := hu

lemma Linear.semi [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.Semilinear (RingHom.id K) := hu

lemma Semilinear.comp [A.Scalar K] [B.Scalar L] [C.Scalar M] {ρ : K →+* M}
    [RingHomCompTriple σ τ ρ] (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.comp u).Semilinear ρ := by
  intro p r x
  rw [comp_app, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hu, hv,
    RingHomCompTriple.comp_apply]

lemma Linear.comp [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hv : v.Linear K) (hu : u.Linear K) :
    (v.comp u).Linear K :=
  hv.semi.comp hu.semi

@[simp] lemma linear_id [A.Scalar K] : (id A).Linear K :=
  fun _ _ _ => rfl

end Hom

lemma open_supported (A : AbSh S) (P : Prop) :
    A.IsOpenSub (fun p => Cx.supported P (A.stalk p)) := by
  by_cases h : P
  · exact A.sheets.open_true.congr fun _ _ =>
      ⟨fun _ hn => (hn h).elim, fun _ => trivial⟩
  · exact (Hom.id A).kernel_open.congr fun _ _ =>
      ⟨fun e _ => e, fun e => e h⟩

def single (n : ℤ) (A : AbSh S) : CxSh S where
  stalk p := Cx.single n (A.stalk p)
  sheets i := (A.sub _ (A.open_supported (i=n))).sheets
  additive i := (A.sub _ (A.open_supported (i=n))).additive
  d_map {_ j} _ _ _ _ := (A.sub _ (A.open_supported (j=n))).sheets.good_zero _

instance (n : ℤ) (A : AbSh S) [A.Scalar K] : (A.single n).Scalar K where
  scalar p := inferInstanceAs ((Cx.single n (A.stalk p)).Scalar K)
  map _ r _ _ hs := A.sheets.map_scalar r hs

namespace single

def val (n : ℤ) (A : AbSh S) (i : ℤ) : ((A.single n).term i).Hom A :=
  A.subtype _ (A.open_supported (i=n))

def mk (n : ℤ) (A : AbSh S) : A.Hom ((A.single n).term n) :=
  ⟨fun _ => Cx.single.mk n, fun _ _ hs => hs⟩

lemma val_app (n : ℤ) (A : AbSh S) (i : ℤ) (p) :
    (val n A i).app p = Cx.single.val := rfl

lemma mk_app (n : ℤ) (A : AbSh S) (p) :
    (mk n A).app p = Cx.single.mk n := rfl

@[simp] lemma val_mk (A : AbSh S) :
    (val n A n).comp (mk n A) = Hom.id _ := rfl

@[simp] lemma mk_val (A : AbSh S) :
    (mk n A).comp (val n A n) = Hom.id _ := rfl

@[simp] lemma linear_val (A : AbSh S) [A.Scalar K] (i) : (val n A i).Linear K :=
  fun _ _ _ => rfl

@[simp] lemma linear_mk (A : AbSh S) [A.Scalar K] : (mk n A).Linear K :=
  fun _ _ _ => rfl

end single

/-! ## Functoriality -/
namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}

def single (n : ℤ) (u : A.Arrow B) :
    (A.single n).Arrow (B.single n) where
  base := u.base
  app p := Cx.single.map n (u.app p)
  map i := u.map.comp (u.base.pull_map (AbSh.single.val n A i).map)

lemma single_app (u : A.Arrow B) (p) :
    (u.single n).app p = Cx.single.map n (u.app p) := rfl

@[simp] lemma single_id : (id A).single n = CxSh.Arrow.id _ := rfl

lemma single_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).single n = (v.single n).comp (u.single n) := rfl

lemma semilinear_single_iff [A.Scalar K] [B.Scalar L] (u : A.Arrow B) :
    (u.single n).Semilinear σ ↔ u.Semilinear σ := by
  constructor
  · intro h p r x
    exact congrArg Cx.single.val (h p n r (Cx.single.mk n x))
  · exact fun h p => Cx.single.semilinear_map (h p)

lemma Semilinear.single [A.Scalar K] [B.Scalar L] {u : A.Arrow B} (hu : u.Semilinear σ)
    (n : ℤ) : (u.single n).Semilinear σ :=
  u.semilinear_single_iff.mpr hu

lemma Linear.single [A.Scalar K] [B.Scalar K] {u : A.Arrow B} (hu : u.Linear K)
    (n : ℤ) : (u.single n).Linear K :=
  hu.semi.single n

end Arrow
namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

def single (n : ℤ) (u : A.Hom B) :
    (A.single n).Hom (B.single n) where
  app p := Cx.single.map n (u.app p)
  map i := u.map.comp (AbSh.single.val n A i).map

lemma single_app (u : A.Hom B) (p) :
    (u.single n).app p = Cx.single.map n (u.app p) := rfl

lemma single_arrow (u : A.Hom B) :
    (u.single n).arrow = u.arrow.single n := rfl

@[simp] lemma single_id : (id A).single n = CxSh.Hom.id _ := rfl

lemma single_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).single n = (v.single n).comp (u.single n) := rfl

lemma semilinear_single_iff [A.Scalar K] [B.Scalar L] (u : A.Hom B) :
    (u.single n).Semilinear σ ↔ u.Semilinear σ := by
  constructor
  · intro h p r x
    exact congrArg Cx.single.val (h p n r (Cx.single.mk n x))
  · exact fun h p => Cx.single.semilinear_map (h p)

lemma Semilinear.single [A.Scalar K] [B.Scalar L] {u : A.Hom B} (hu : u.Semilinear σ)
    (n : ℤ) : (u.single n).Semilinear σ :=
  u.semilinear_single_iff.mpr hu

lemma Linear.single [A.Scalar K] [B.Scalar K] {u : A.Hom B} (hu : u.Linear K)
    (n : ℤ) : (u.single n).Linear K :=
  hu.semi.single n

@[simp] lemma single_zero : (0 : A.Hom B).single n = 0 := rfl

@[simp] lemma single_add (u v : A.Hom B) : (u + v).single n = u.single n + v.single n := rfl

def singleAdd (n : ℤ) : A.Hom B →+ ((A.single n).Hom (B.single n)) :=
  ⟨⟨single n, single_zero⟩, single_add⟩

end Hom

/-! ## Maps from or into a single -/

lemma single.semilinear_desc
    {A : Type*} [AddCommGroup A] [Module K A] {X : Cx} [X.Scalar L]
    {f : A →+ X.E n} (hf : ∀ x, X.Cycle (f x))
    (h : ∀ (r : K) x, f (r • x) = σ r • f x) :
    (Cx.single.desc f hf).Semilinear σ := by
  intro i r x
  by_cases e : i = n
  · subst i
    rw [Cx.single.desc_f]
    exact h _ _
  · have := Cx.single.subsingleton (A := A) e
    rw [Subsingleton.elim x 0, smul_zero, map_zero, smul_zero]

lemma single.semilinear_lift
    {A : Type*} [AddCommGroup A] [Module L A] {X : Cx} [X.Scalar K]
    {f : X.E n →+ A} (hf : ∀ x, X.Bdry x → f x = 0)
    (h : ∀ (r : K) x, f (r • x) = σ r • f x) :
    (Cx.single.lift f hf).Semilinear σ := by
  intro i r x
  by_cases e : i = n
  · subst i
    rw [Cx.single.lift_f]
    exact Cx.single.ext (h _ _)
  · exact (Cx.single.subsingleton e).allEq ..

namespace Arrow

section
variable {X : AbSh T} {Y : CxSh S} (f : X.Arrow (Y.term n))
  (hf : ∀ p x, (Y.stalk p).Cycle (f.app p x))

def descSingle :
    (X.single n).Arrow Y where
  base := f.base
  app p := Cx.single.desc (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.desc_f]
      exact f.map (f.base.pull_map (AbSh.single.val n X n).map hs)
    · refine ((Y.sheets i).good_zero U).congr fun p x => ?_
      rw [(Cx.single.subsingleton e).allEq (s p x) 0]
      exact (map_zero _).symm

lemma descSingle_app (p) :
    (f.descSingle hf).app p = Cx.single.desc (f.app p) (hf p) := rfl

lemma descSingle_app_f (p) :
    ((f.descSingle hf).app p).f n = (f.app p).comp Cx.single.val :=
  Cx.single.desc_f _ (hf p)

variable {f}

lemma Semilinear.descSingle [X.Scalar K] [Y.Scalar L] (h : f.Semilinear σ) :
    (f.descSingle hf).Semilinear σ :=
  fun p => AbSh.single.semilinear_desc (hf p) (h p)

end
section
variable {X : CxSh T} {Y : AbSh S} (f : (X.term n).Arrow Y)
  (hf : ∀ p x, (X.stalk (f.base p)).Bdry x → f.app p x = 0)

def liftSingle : X.Arrow (Y.single n) where
  base := f.base
  app p := Cx.single.lift (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.lift_f]
      exact f.map hs
    · exact (((Y.single n).sheets i).good_zero U).congr
        (fun _ _ => (Cx.single.subsingleton e).allEq ..)

lemma liftSingle_app (p) :
    (f.liftSingle hf).app p = Cx.single.lift (f.app p) (hf p) := rfl

lemma liftSingle_app_f (p) :
    ((f.liftSingle hf).app p).f n = (Cx.single.mk n).comp (f.app p) :=
  Cx.single.lift_f _ (hf p)

variable {f}

lemma Semilinear.liftSingle [X.Scalar K] [Y.Scalar L] (h : f.Semilinear σ) :
    (f.liftSingle hf).Semilinear σ :=
  fun p => AbSh.single.semilinear_lift (hf p) (h p)
end
end Arrow

namespace Hom

section
variable {X : AbSh S} {Y : CxSh S} (f : X.Hom (Y.term n))
  (hf : ∀ p x, (Y.stalk p).Cycle (f.app p x))

def descSingle :
    (X.single n).Hom Y where
  app p := Cx.single.desc (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.desc_f]
      exact f.map ((AbSh.single.val n X n).map hs)
    · refine ((Y.sheets i).good_zero U).congr fun p x => ?_
      rw [(Cx.single.subsingleton e).allEq (s p x) 0]
      exact (map_zero _).symm

lemma descSingle_app (p) :
    (f.descSingle hf).app p = Cx.single.desc (f.app p) (hf p) := rfl

lemma descSingle_app_f (p) :
    ((f.descSingle hf).app p).f n = (f.app p).comp Cx.single.val :=
  Cx.single.desc_f _ (hf p)

variable {f}

lemma Semilinear.descSingle [X.Scalar K] [Y.Scalar L] (h : f.Semilinear σ) :
    (f.descSingle hf).Semilinear σ :=
  fun p => AbSh.single.semilinear_desc (hf p) (h p)

end
section
variable {X : CxSh S} {Y : AbSh S} (f : (X.term n).Hom Y)
  (hf : ∀ p x, (X.stalk p).Bdry x → f.app p x = 0)

def liftSingle : X.Hom (Y.single n) where
  app p := Cx.single.lift (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.lift_f]
      exact f.map hs
    · exact (((Y.single n).sheets i).good_zero U).congr
        (fun _ _ => (Cx.single.subsingleton e).allEq ..)

lemma liftSingle_app (p) :
    (f.liftSingle hf).app p = Cx.single.lift (f.app p) (hf p) := rfl

lemma liftSingle_app_f (p) :
    ((f.liftSingle hf).app p).f n = (Cx.single.mk n).comp (f.app p) :=
  Cx.single.lift_f _ (hf p)

variable {f}

lemma Semilinear.liftSingle [X.Scalar K] [Y.Scalar L] (h : f.Semilinear σ) :
    (f.liftSingle hf).Semilinear σ :=
  fun p => AbSh.single.semilinear_lift (hf p) (h p)
end
end Hom

lemma single.desc_ext {A : AbSh S} {X : CxSh S} {f g : (A.single n).Hom X}
    (h : ∀ p x, (f.app p).f n (Cx.single.mk n x) = (g.app p).f n (Cx.single.mk n x)) :
    f = g :=
  CxSh.Hom.ext fun p => Cx.single.desc_ext (h p)

lemma single.lift_ext {A : AbSh S} {X : CxSh S} {f g : X.Hom (A.single n)}
    (h : ∀ p x, Cx.single.val ((f.app p).f n x) = Cx.single.val ((g.app p).f n x)) :
    f = g :=
  CxSh.Hom.ext fun p => Cx.single.lift_ext (h p)

/-! ## Constants and pullback -/
namespace single

variable (S n) (X : Type*) [AddCommGroup X]

def fromConst :
    (CxSh.const S (Cx.single n X)).Hom ((AbSh.const S X).single n) where
  app _ := .id _
  map i := Sheets.map_const S (⇑(Cx.single.val (A := X) (n := n) (i := i)))

def toConst :
    ((AbSh.const S X).single n).Hom (CxSh.const S (Cx.single n X)) where
  app _ := .id _
  map i := by
    intro U s hs
    exact (fromConst S n X).map i |>.reflect (fun _ => Function.injective_id) hs

lemma fromConst_app (p) : (fromConst S n X).app p = .id _ := rfl
lemma toConst_app (p) : (toConst S n X).app p = .id _ := rfl

@[simp] lemma fromConst_toConst : (fromConst S n X).comp (toConst S n X) = .id _ := rfl

@[simp] lemma toConst_fromConst : (toConst S n X).comp (fromConst S n X) = .id _ := rfl

@[simp] lemma linear_fromConst [Module K X] : (fromConst S n X).Linear K :=
  fun _ _ _ _ => rfl

@[simp] lemma linear_toConst [Module K X] : (toConst S n X).Linear K :=
  fun _ _ _ _ => rfl

variable {S X} {Y : Type*} [AddCommGroup Y]

lemma toConst_natural (f : Geom S T) (u : X →+ Y) :
    (toConst S n Y).arrow.comp ((Arrow.const f u).single n) =
      (CxSh.Arrow.const f (Cx.single.map n u)).comp (toConst T n X).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun _ => .refl _

lemma fromConst_natural (f : Geom S T) (u : X →+ Y) :
    (fromConst S n Y).arrow.comp (CxSh.Arrow.const f (Cx.single.map n u)) =
      ((Arrow.const f u).single n).comp (fromConst T n X).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun _ => .refl _

variable (f : Geom S T) (A : AbSh T)

def fromPull : (f.pullCx (A.single n)).Hom ((f.pullAb A).single n) where
  app _ := .id _
  map i := f.pull_map (val n A i).map

def toPull : ((f.pullAb A).single n).Hom (f.pullCx (A.single n)) where
  app _ := .id _
  map i := by
    intro U s hs
    exact (fromPull n f A).map i |>.reflect (fun _ => Function.injective_id) hs

lemma fromPull_app (p) : (fromPull n f A).app p = .id _ := rfl
lemma toPull_app (p) : (toPull n f A).app p = .id _ := rfl

@[simp] lemma fromPull_toPull : (fromPull n f A).comp (toPull n f A) = .id _ := rfl

@[simp] lemma toPull_fromPull : (toPull n f A).comp (fromPull n f A) = .id _ := rfl

@[simp] lemma linear_fromPull [A.Scalar K] : (fromPull n f A).Linear K :=
  fun _ _ _ _ => rfl

@[simp] lemma linear_toPull [A.Scalar K] : (toPull n f A).Linear K :=
  fun _ _ _ _ => rfl

lemma fromPull_natural {B : AbSh T} (u : A.Hom B) :
    (fromPull n f B).comp (f.pullCxHom (u.single n)) =
      ((f.pullAbHom u).single n).comp (fromPull n f A) := rfl

end single

variable {X : Type*} [AddCommGroup X]

namespace Arrow

variable {A : AbSh S} {B : CxSh S}

def constSingle (n : ℤ) (u : (AbSh.const T X).Arrow A) :
    (CxSh.const T (Cx.single n X)).Arrow (A.single n) where
  base := u.base
  app := (u.single n).app
  map i := ((u.single n).map i).comp
    (u.base.pull_map ((AbSh.single.fromConst T n X).map i))

def descConstSingle (f : (AbSh.const T X).Arrow (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) :
    (CxSh.const T (Cx.single n X)).Arrow B where
  base := f.base
  app := (f.descSingle hf).app
  map i := ((f.descSingle hf).map i).comp
    (f.base.pull_map ((AbSh.single.fromConst T n X).map i))

lemma constSingle_app (u : (AbSh.const T X).Arrow A) (p) :
    (u.constSingle n).app p = Cx.single.map n (u.app p) := rfl

lemma descConstSingle_app (f : (AbSh.const T X).Arrow (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) (p) :
    (f.descConstSingle hf).app p = Cx.single.desc (f.app p) (hf p) := rfl

lemma Semilinear.constSingle [Module K X] [A.Scalar L]
    {u : (AbSh.const T X).Arrow A} (h : u.Semilinear σ) (n : ℤ) :
    (u.constSingle n).Semilinear σ :=
  h.single n

lemma Semilinear.descConstSingle [Module K X] [B.Scalar L]
    {f : (AbSh.const T X).Arrow (B.term n)}
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) (h : f.Semilinear σ) :
    (f.descConstSingle hf).Semilinear σ :=
  h.descSingle hf

end Arrow

namespace Hom

variable {A : AbSh S} {B : CxSh S}

def constSingle (n : ℤ) (u : (AbSh.const S X).Hom A) :
    (CxSh.const S (Cx.single n X)).Hom (A.single n) where
  app := (u.single n).app
  map i := ((u.single n).map i).comp
    ((AbSh.single.fromConst S n X).map i)

def descConstSingle (f : (AbSh.const S X).Hom (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) :
    (CxSh.const S (Cx.single n X)).Hom B where
  app := (f.descSingle hf).app
  map i := ((f.descSingle hf).map i).comp
    ((AbSh.single.fromConst S n X).map i)

lemma constSingle_app (u : (AbSh.const S X).Hom A) (p) :
    (u.constSingle n).app p = Cx.single.map n (u.app p) := rfl

lemma descConstSingle_app (f : (AbSh.const S X).Hom (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) (p) :
    (f.descConstSingle hf).app p = Cx.single.desc (f.app p) (hf p) := rfl

lemma Semilinear.constSingle [Module K X] [A.Scalar L]
    {u : (AbSh.const S X).Hom A} (h : u.Semilinear σ) (n : ℤ) :
    (u.constSingle n).Semilinear σ :=
  h.single n

lemma Semilinear.descConstSingle [Module K X] [B.Scalar L]
    {f : (AbSh.const S X).Hom (B.term n)}
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) (h : f.Semilinear σ) :
    (f.descConstSingle hf).Semilinear σ :=
  h.descSingle hf

end Hom

/-! ## Bounds and exactness -/

lemma single.isGE (A : AbSh S) (n : ℤ) : (A.single n).IsGE n :=
  fun _ => Cx.single.isGE

lemma single.boundedBelow (A : AbSh S) (n : ℤ) : (A.single n).BoundedBelow :=
  (single.isGE A n).boundedBelow

end AbSh

open Function

namespace Cx.single
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma map_f_injective (n i : ℤ) (u : A →+ B) (h : Injective u) :
    Injective ((map n u).f i) :=
  fun _ _ e => ext (h (congrArg val e))

lemma map_f_surjective (n i : ℤ) (u : A →+ B) (h : Surjective u) :
    Surjective ((map n u).f i) := by
  intro y
  by_cases hi : i = n
  · subst i
    obtain ⟨x,e⟩ := h (val y)
    exact ⟨mk n x, ext e⟩
  · exact ⟨0,(subsingleton hi).allEq ..⟩

lemma map_f_exact (n i : ℤ) (u : A →+ B) (v : B →+ C) (h : Exact u v) :
    Exact ((map n u).f i) ((map n v).f i) := by
  intro y
  constructor
  · intro e
    by_cases hi : i = n
    · subst i
      obtain ⟨x,hx⟩ := (h (val y)).mp (congrArg val e)
      exact ⟨mk n x, ext hx⟩
    · exact ⟨0,(subsingleton hi).allEq ..⟩
  · rintro ⟨x,rfl⟩
    exact ext ((h _).mpr ⟨val x,rfl⟩)

lemma shortExact_map (n : ℤ) (u : A →+ B) (v : B →+ C)
    (hi : Injective u) (he : Exact u v) (hs : Surjective v) :
    ShortExact (map n u) (map n v) where
  inj i := map_f_injective n i u hi
  exact i := map_f_exact n i u v he
  surj i := map_f_surjective n i v hs

end Cx.single

namespace AbSh

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

structure ShortExact (u : A.Hom B) (v : B.Hom C) : Prop where
  inj (p : S.pt) : Injective (u.app p)
  exact (p : S.pt) : Exact (u.app p) (v.app p)
  surj (p : S.pt) : Surjective (v.app p)

namespace ShortExact

variable {u : A.Hom B} {v : B.Hom C}

lemma comp_eq_zero (h : ShortExact u v) : v.comp u = 0 := by
  apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro x
  exact (h.exact p).apply_apply_eq_zero _

lemma single (h : ShortExact u v) (n : ℤ) :
    CxSh.ShortExact (u.single n) (v.single n) :=
  fun p => Cx.single.shortExact_map _ _ _ (h.inj p) (h.exact p) (h.surj p)

lemma sky (h : ShortExact u v) : ShortExact u.sky v.sky where
  inj := u.sky_injective h.inj
  exact := u.sky_exact v h.exact
  surj := v.sky_surjective h.surj

end ShortExact

lemma Hom.shortExact_kernelι (u : A.Hom B) (hs : ∀ p, Surjective (u.app p)) :
    ShortExact u.kernelι u := ⟨u.kernelι_injective, u.kernelι_exact, hs⟩

end AbSh

lemma CxSh.ShortExact.abSh_term {A : CxSh S} {B : CxSh S} {C : CxSh S}
    {f : A.Hom B} {g : B.Hom C} (h : CxSh.ShortExact f g) (i : ℤ) :
    AbSh.ShortExact (f.term i) (g.term i) where
  inj p := (h p).inj i
  exact p := (h p).exact i
  surj p := (h p).surj i

end OAI.NumberTheory.Transcendence

end
end
end
